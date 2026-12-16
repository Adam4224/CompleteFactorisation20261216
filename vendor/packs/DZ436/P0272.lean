-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0269
public import DZ436.P0270
public import DZ436.P0287
public import DZ436.P0254
public import DZ436.P0260

@[expose] public section

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.TameBruhatTestDuality
section








section
noncomputable section
open scoped Classical
namespace DedekindZetaZeroFree.KPTameJacquetBruhatTests

theorem basis_of_delta_tests
    {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (W : Submodule K (V →ₗ[K] K)) (L : ι → W) (test : ι → V)
    (v : K) (hv : v ≠ 0)
    (hpair : ∀ i j, (L i).val (test j) = v * if i = j then 1 else 0)
    [FiniteDimensional K W]
    (hdim : Module.finrank K W ≤ Fintype.card ι) :
    ∃ b : Module.Basis ι K W, ∀ i, b i = L i := by

  have hli : LinearIndependent K L := by
    refine (Fintype.linearIndependent_iff (v := L)).mpr ?_
    intro g hg j
    have h := congrArg (fun w : W => (LinearMap.applyₗ (test j)) w.val) hg
    simp only [map_sum, map_smul, map_zero, Submodule.coe_sum, Submodule.coe_smul,
      LinearMap.smul_apply, LinearMap.zero_apply, LinearMap.applyₗ_apply_apply] at h
    rw [Finset.sum_eq_single j] at h
    · rw [hpair, if_pos rfl, mul_one, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_right hv
    · intro b _ hbj
      simp [hpair, if_neg hbj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj

  have hcard : Fintype.card ι = Module.finrank K W :=
    le_antisymm (LinearIndependent.fintype_card_le_finrank hli) hdim
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' (K := K) L hli hcard, fun i => by simp⟩

end DedekindZetaZeroFree.KPTameJacquetBruhatTests

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.KPTameJacquetBruhatTests.BruhatRootRestriction

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open Raw

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)

theorem root_restriction_and_mass
    (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (m : ℕ) (K : OpenSubgroup (ActualCover F ζ hζ q))
    (hK : (K : Set (ActualCover F ζ hζ q)) = splitCongruenceSet F ζ hζ q m)
    (hweyl : ∀ k : ActualCover F ζ hζ q,
      k ∈ K ↔ KPPGLLocalCover.W F ζ hζ (Sum.inr q) * k *
        (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹ ∈ K)
    (hcompact : IsCompact (rootLevelSet F ζ hζ q m))
    (hopen : IsOpen (rootLevelSet F ζ hζ q m))
    (hzero : (0 : LocalField F q) ∈ rootLevelSet F ζ hζ q m)
    (hints : rootLevelSet F ζ hζ q m ⊆ (valuation (LocalField F q)).integer)
    (hcell : ∀ (i j : Fin 3) (x : LocalField F q),
      eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) x ∈
          bruhatSupport F ζ hζ q S P π j m ↔
        i = j ∧ x ∈ rootLevelSet F ζ hζ q m)
    (test : Fin 3 → scalarSections F ζ hζ q S P hP ε)
    (hsupport : ∀ j, Function.support (test j).val ⊆ bruhatSupport F ζ hζ q S P π j m)
    (hnormalized : ∀ (j : Fin 3) (k : ActualCover F ζ hζ q),
      k ∈ splitCongruenceSet F ζ hζ q m →
        (test j).val (eta F ζ hζ q π j * k *
          KPPGLLocalCover.W F ζ hζ (Sum.inr q)) = 1) :
    MeasurableSet (rootLevelSet F ζ hζ q m) ∧
    μ (rootLevelSet F ζ hζ q m) ≠ ⊤ ∧ 0 < rootMass F ζ hζ q μ m ∧
    (∃ r₀ : ℕ, ∀ r ≥ r₀, rootLevelSet F ζ hζ q m ⊆ expandingBall F q π r) ∧
    (∀ (i j : Fin 3) (x : LocalField F q),
      (test j).val (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) =
          (rootLevelSet F ζ hζ q m).indicator (fun _ => if i = j then 1 else 0) x) := by
  have hfinite : μ (rootLevelSet F ζ hζ q m) ≠ ⊤ := hcompact.measure_ne_top
  have hpositive : 0 < rootMass F ζ hζ q μ m := by
    exact ENNReal.toReal_pos (hopen.measure_pos μ ⟨0, hzero⟩).ne' hfinite
  have hπint : (π : LocalField F q) ∈ (valuation (LocalField F q)).integer := by
    rw [Valuation.mem_integer_iff]
    apply (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt
      (LocalField F q)).toOrderIso.le_iff_le.mp
    change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) ≤
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q) 1
    rw [hπ, map_one]
    norm_num
  refine ⟨hopen.measurableSet, hfinite, hpositive, ⟨0, ?_⟩, ?_⟩
  · intro r hr x hx
    refine ⟨⟨(π : LocalField F q) ^ r * x,
      (valuation (LocalField F q)).integer.mul_mem
        ((valuation (LocalField F q)).integer.pow_mem hπint r) (hints hx)⟩, ?_⟩
    change x = ((π : LocalField F q) ^ r)⁻¹ * ((π : LocalField F q) ^ r * x)
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ π.ne_zero), one_mul]
  · intro i j x
    by_cases hx : x ∈ rootLevelSet F ζ hζ q m
    · by_cases hij : i = j
      · subst i
        have hn : KPPGLLocalCover.N F ζ hζ (Sum.inr q) x ∈ K := by
          change KPPGLLocalCover.N F ζ hζ (Sum.inr q) x ∈
            (K : Set (ActualCover F ζ hζ q))
          rw [hK]
          exact hx
        have hk := (hweyl _).mp hn
        change KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
          KPPGLLocalCover.N F ζ hζ (Sum.inr q) x *
          (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹ ∈
          (K : Set (ActualCover F ζ hζ q)) at hk
        rw [hK] at hk
        have hv := hnormalized j
          (KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
            KPPGLLocalCover.N F ζ hζ (Sum.inr q) x *
            (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹) hk
        simpa only [mul_assoc, inv_mul_cancel, mul_one, Set.indicator_of_mem hx,
          if_true] using hv
      · have hnot : eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
            KPPGLLocalCover.N F ζ hζ (Sum.inr q) x ∉
            bruhatSupport F ζ hζ q S P π j m := by
          rw [hcell]
          exact fun h => hij h.1
        have hz := Function.notMem_support.mp (fun h => hnot (hsupport j h))
        simpa only [Set.indicator_of_mem hx, if_neg hij] using hz
    · have hnot : eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
          KPPGLLocalCover.N F ζ hζ (Sum.inr q) x ∉
          bruhatSupport F ζ hζ q S P π j m := by
        rw [hcell]
        exact fun h => hx h.2
      have hz := Function.notMem_support.mp (fun h => hnot (hsupport j h))
      simpa only [Set.indicator_of_notMem hx] using hz

end DedekindZetaZeroFree.KPTameJacquetBruhatTests.BruhatRootRestriction

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.KPTameJacquetBruhatTests.BruhatScalarTests

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open Raw

namespace ScalarConstruction

variable {G : Type*} [Group G] (B K : Subgroup G) (a : G) (χ : B →* ℂ)
 def chart (g : G) : Prop := ∃ (b : B) (k : K), g = b * a * k
 def f (g : G) : ℂ := if h : chart B K a g then χ h.choose else 0
private theorem unique (hd : ∀ b : B, a⁻¹ * (b : G) * a ∈ K → χ b = 1)
    (b c : B) (k l : K) (he : (b : G) * a * k = c * a * l) : χ b = χ c := by
  have hm : a⁻¹ * ((c⁻¹ * b : B) : G) * a ∈ K := by
    have h : a⁻¹ * ((c⁻¹ * b : B) : G) * a = (l : G) * (k : G)⁻¹ := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      calc
        a⁻¹ * ((c : G)⁻¹ * b) * a = a⁻¹ * (c : G)⁻¹ * ((b : G) * a * k) * (k : G)⁻¹ := by group
        _ = a⁻¹ * (c : G)⁻¹ * ((c : G) * a * l) * (k : G)⁻¹ := by rw [he]
        _ = (l : G) * (k : G)⁻¹ := by group
    rw [h]
    exact K.mul_mem l.property (K.inv_mem k.property)
  have hχ := hd (c⁻¹ * b) hm
  calc
    χ b = χ (c * (c⁻¹ * b)) := by simp
    _ = χ c := by rw [map_mul, hχ, mul_one]
private theorem f_chart (hd : ∀ b : B, a⁻¹ * (b : G) * a ∈ K → χ b = 1)
    (b : B) (k : K) : f B K a χ ((b : G) * a * k) = χ b := by
  have h : chart B K a ((b : G) * a * k) := ⟨b, k, rfl⟩
  rw [f, dif_pos h]
  obtain ⟨l, hl⟩ := h.choose_spec
  exact unique B K a χ hd _ b l k hl.symm
private theorem right (hd : ∀ b : B, a⁻¹ * (b : G) * a ∈ K → χ b = 1)
    (g : G) (k : K) : f B K a χ (g * k) = f B K a χ g := by
  by_cases h : chart B K a g
  · obtain ⟨b, l, rfl⟩ := h
    simpa only [Subgroup.coe_mul, mul_assoc] using
      (f_chart B K a χ hd b (l * k)).trans (f_chart B K a χ hd b l).symm
  · have hn : ¬ chart B K a (g * k) := by
      rintro ⟨b, l, hl⟩
      apply h
      refine ⟨b, l * k⁻¹, ?_⟩
      have he : g = (g * k) * (k : G)⁻¹ := by group
      rw [he, hl]
      simp [mul_assoc]
    simp [f, dif_neg h, dif_neg hn]
private theorem covariant (hd : ∀ b : B, a⁻¹ * (b : G) * a ∈ K → χ b = 1)
    (b : B) (g : G) : f B K a χ ((b : G) * g) = χ b * f B K a χ g := by
  by_cases h : chart B K a g
  · obtain ⟨c, l, rfl⟩ := h
    rw [← mul_assoc (b : G) ((c : G) * a) (l : G),
      ← mul_assoc (b : G) (c : G) a, ← Subgroup.coe_mul,
      f_chart B K a χ hd, f_chart B K a χ hd, map_mul]
  · have hn : ¬ chart B K a ((b : G) * g) := by
      rintro ⟨c, l, hl⟩
      apply h
      refine ⟨b⁻¹ * c, l, ?_⟩
      have he : g = (b : G)⁻¹ * ((b : G) * g) := by group
      rw [he, hl]
      simp [mul_assoc]
    simp [f, dif_neg h, dif_neg hn]

end ScalarConstruction

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
 def retractHom : BL F ζ hζ q S P →* HL F ζ hζ q S P where
  toFun := retractL F ζ hζ q S P
  map_one' := by
    apply Subtype.ext
    change S.borel.retract (1 : S.borel.B) = 1
    exact map_one _
  map_mul' b c := by
    apply Subtype.ext
    change S.borel.retract (inBorel F ζ hζ q S P (b * c)) = _
    have he : inBorel F ζ hζ q S P (b * c) =
        inBorel F ζ hζ q S P b * inBorel F ζ hζ q S P c := rfl
    rw [he, map_mul]
    rfl
 def chiHom (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign) :
    BL F ζ hζ q S P →* ℂ where
  toFun := chi F ζ hζ q S P hP ε
  map_one' := by
    have hr : retractL F ζ hζ q S P 1 = 1 := (retractHom F ζ hζ q S P).map_one
    cases ε <;> simp [chi, chiH, hr, normPower, localAbs_one]
  map_mul' b c := by
    have hr : retractL F ζ hζ q S P (b * c) =
        retractL F ζ hζ q S P b * retractL F ζ hζ q S P c :=
      (retractHom F ζ hζ q S P).map_mul _ _
    have hn : ∀ x y : (LocalField F q)ˣ,
        normPower (LocalField F q) (x * y) (1 / 2) =
          normPower (LocalField F q) x (1 / 2) * normPower (LocalField F q) y (1 / 2) := by
      intro x y
      simp [normPower, localAbs_mul, Real.log_mul (ne_of_gt (localAbs_pos _ _))
        (ne_of_gt (localAbs_pos _ _)), mul_add, Complex.exp_add]
    cases ε <;> simp only [chi, chiH, hr, map_mul, Subgroup.coe_mul, Units.val_mul] <;>
      rw [hn] <;> ring
theorem scalar_characteristic_sections
    (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (π : (LocalField F q)ˣ) (m : ℕ)
    (K : OpenSubgroup (ActualCover F ζ hζ q))
    (hK : (K : Set (ActualCover F ζ hζ q)) = splitCongruenceSet F ζ hζ q m)
    (hweyl : ∀ k : ActualCover F ζ hζ q,
      k ∈ K ↔ KPPGLLocalCover.W F ζ hζ (Sum.inr q) * k *
        (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹ ∈ K)
    (hdescent : ∀ (j : Fin 3) (b : BL F ζ hζ q S P),
      (eta F ζ hζ q π j)⁻¹ * (b : ActualCover F ζ hζ q) *
        eta F ζ hζ q π j ∈ K → chi F ζ hζ q S P hP ε b = 1) :
    ∃ test : Fin 3 → scalarSections F ζ hζ q S P hP ε,
      (∀ j, (∀ k ∈ splitCongruenceSet F ζ hζ q m,
        scalarAction F ζ hζ q S P hP ε k (test j) = test j) ∧
        Function.support (test j).val ⊆ bruhatSupport F ζ hζ q S P π j m) ∧
      (∀ (j : Fin 3) (b : BL F ζ hζ q S P) (k : ActualCover F ζ hζ q),
        k ∈ splitCongruenceSet F ζ hζ q m →
          (test j).val ((b : ActualCover F ζ hζ q) * eta F ζ hζ q π j * k *
            KPPGLLocalCover.W F ζ hζ (Sum.inr q)) = chi F ζ hζ q S P hP ε b) ∧
      (∀ (j : Fin 3) (k : ActualCover F ζ hζ q),
        k ∈ splitCongruenceSet F ζ hζ q m →
          (test j).val (eta F ζ hζ q π j * k *
            KPPGLLocalCover.W F ζ hζ (Sum.inr q)) = 1) := by
  let B := BL F ζ hζ q S P
  let W := KPPGLLocalCover.W F ζ hζ (Sum.inr q)
  let χ := chiHom F ζ hζ q S P hP ε
  have conjugate (k : ActualCover F ζ hζ q) (hk : k ∈ K) : W⁻¹ * k * W ∈ K := by
    apply (hweyl (W⁻¹ * k * W)).mpr
    simpa only [W, mul_assoc, mul_inv_cancel, inv_mul_cancel, mul_inv_cancel_left, inv_mul_cancel_left, one_mul, mul_one] using hk
  have hd (j : Fin 3) (b : B)
      (hb : (eta F ζ hζ q π j * W)⁻¹ * (b : ActualCover F ζ hζ q) *
        (eta F ζ hζ q π j * W) ∈ K) : χ b = 1 := by
    apply hdescent j b
    have ht := (hweyl _).mp hb
    simpa only [W, mul_inv_rev, mul_assoc, mul_inv_cancel, inv_mul_cancel,
      mul_inv_cancel_left, inv_mul_cancel_left, one_mul, mul_one] using ht
  let f : Fin 3 → ActualCover F ζ hζ q → ℂ := fun j =>
    ScalarConstruction.f B K.toSubgroup (eta F ζ hζ q π j * W) χ
  have hright (j : Fin 3) (g : ActualCover F ζ hζ q) (k : ActualCover F ζ hζ q)
      (hk : k ∈ K) : f j (g * k) = f j g :=
    ScalarConstruction.right B K.toSubgroup _ χ (hd j) g ⟨k, hk⟩
  have hcov (j : Fin 3) (b : B) (g : ActualCover F ζ hζ q) :
      f j ((b : ActualCover F ζ hζ q) * g) = chi F ζ hζ q S P hP ε b * f j g :=
    ScalarConstruction.covariant B K.toSubgroup _ χ (hd j) b g
  let test : Fin 3 → scalarSections F ζ hζ q S P hP ε := fun j =>
    ⟨f j, hcov j, ⟨K, fun k hk => by
      ext g
      exact hright j g k hk⟩⟩
  have heval (j : Fin 3) (b : B) (k : ActualCover F ζ hζ q)
      (hk : k ∈ splitCongruenceSet F ζ hζ q m) :
      (test j).val ((b : ActualCover F ζ hζ q) * eta F ζ hζ q π j * k * W) =
        chi F ζ hζ q S P hP ε b := by
    have hkK : k ∈ K := by change k ∈ (K : Set _); rw [hK]; exact hk
    have ht := ScalarConstruction.f_chart B K.toSubgroup (eta F ζ hζ q π j * W) χ
      (hd j) b ⟨W⁻¹ * k * W, conjugate k hkK⟩
    change f j _ = χ b
    have he : (b : ActualCover F ζ hζ q) * eta F ζ hζ q π j * k * W =
        (b : ActualCover F ζ hζ q) * (eta F ζ hζ q π j * W) * (W⁻¹ * k * W) := by group
    rw [he]
    exact ht
  refine ⟨test, ?_, heval, ?_⟩
  · intro j
    constructor
    · intro k hk
      apply Subtype.ext
      ext g
      exact hright j g k (by change k ∈ (K : Set _); rw [hK]; exact hk)
    · intro g hg
      change f j g ≠ 0 at hg
      have hc : ScalarConstruction.chart B K.toSubgroup (eta F ζ hζ q π j * W) g := by
        by_contra hn
        exact hg (by simp [f, ScalarConstruction.f, hn])
      obtain ⟨b, k, hk⟩ := hc
      refine ⟨b, W * (k : ActualCover F ζ hζ q) * W⁻¹, ?_, ?_⟩
      · rw [← hK]
        exact (hweyl _).mp k.property
      · change g = (b : ActualCover F ζ hζ q) * eta F ζ hζ q π j * (W * (k : ActualCover F ζ hζ q) * W⁻¹) * W
        rw [hk]
        group
  · intro j k hk
    have ht := heval j (1 : B) k hk
    have hone : chi F ζ hζ q S P hP ε (1 : B) = 1 := χ.map_one
    simpa only [Subgroup.coe_one, one_mul, hone] using ht

end DedekindZetaZeroFree.KPTameJacquetBruhatTests.BruhatScalarTests

end

end

section
noncomputable section
namespace DedekindZetaZeroFree.KPTameJacquetBruhatTests

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open Raw

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)

namespace TestConstruction

theorem eventually_matrixChartDepth :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, KPLocalChartTopology.MatrixChartDepth F q m := by
  obtain ⟨m₀, hm₀, _, _, hcharts⟩ :=
    KPLocalCube.deep_principal_units_and_matrix_charts F q
  refine ⟨m₀, fun m hm => ⟨hm₀.trans hm, ?_⟩⟩
  exact (hcharts m hm).2.2

 theorem stableValue_of_indicator
    (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (π : (LocalField F q)ˣ) (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (μ : Measure (LocalField F q)) (a : ActualCover F ζ hζ q)
    (f : scalarSections F ζ hζ q S P hP ε) (m : ℕ) (c : ℂ)
    (hs : MeasurableSet (rootLevelSet F ζ hζ q m))
    (hfinite : μ (rootLevelSet F ζ hζ q m) ≠ ⊤)
    (hball : ∃ r₀ : ℕ, ∀ r ≥ r₀, rootLevelSet F ζ hζ q m ⊆ expandingBall F q π r)
    (hvalue : jacquetIntegrand F ζ hζ q S P hP ε ψ a f =
      (rootLevelSet F ζ hζ q m).indicator (fun _ => c)) :
    HasStableValue F ζ hζ q S P hP ε π ψ μ a f
      ((rootMass F ζ hζ q μ m : ℂ) * c) := by
  obtain ⟨r₀, hr₀⟩ := hball
  refine ⟨r₀, ?_⟩
  intro r hr
  rw [hvalue]
  have hi : Integrable ((rootLevelSet F ζ hζ q m).indicator (fun _ => c)) μ :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hfinite)
  refine ⟨hi.integrableOn, ?_⟩
  rw [integral_indicator hs, Measure.restrict_restrict_of_subset (hr₀ r hr)]
  simp [rootMass, integral_const, smul_eq_mul, Measure.real]
theorem conductor_trivial_on_integers
    (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (hc : HasConductorIntegers F q ψ)
    {x : LocalField F q} (hx : x ∈ (valuation (LocalField F q)).integer) :
    ψ (Multiplicative.ofAdd (-x)) = 1 := by
  have hn := ((valuation (LocalField F q)).integer).neg_mem hx
  have hh := (hc (-x)).mpr hn (1 : 𝒪[LocalField F q])
  simpa using hh

theorem stable_delta_of_root_restriction
    (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (π : (LocalField F q)ˣ) (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (hc : HasConductorIntegers F q ψ)
    (μ : Measure (LocalField F q))
    (test : Fin 3 → scalarSections F ζ hζ q S P hP ε) (m : ℕ)
    (hs : MeasurableSet (rootLevelSet F ζ hζ q m))
    (hfinite : μ (rootLevelSet F ζ hζ q m) ≠ ⊤)
    (hints : rootLevelSet F ζ hζ q m ⊆ (valuation (LocalField F q)).integer)
    (hball : ∃ r₀ : ℕ, ∀ r ≥ r₀, rootLevelSet F ζ hζ q m ⊆ expandingBall F q π r)
    (hrestriction : ∀ i j x,
      (test j).val (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) =
          (rootLevelSet F ζ hζ q m).indicator (fun _ => if i = j then 1 else 0) x) :
    ∀ i j, HasStableValue F ζ hζ q S P hP ε π ψ μ
      (eta F ζ hζ q π i) (test j)
      ((rootMass F ζ hζ q μ m : ℂ) * if i = j then 1 else 0) := by
  intro i j
  apply stableValue_of_indicator F ζ hζ q S P hP ε π ψ μ
    (eta F ζ hζ q π i) (test j) m (if i = j then 1 else 0) hs hfinite hball
  funext x
  simp only [jacquetIntegrand.eq_1, hrestriction]
  by_cases hx : x ∈ rootLevelSet F ζ hζ q m
  · rw [Set.indicator_of_mem hx,
      conductor_trivial_on_integers F q ψ hc (hints hx)]
    simp
  · simp [Set.indicator_of_notMem hx]

end TestConstruction

theorem compact_bruhat_tests
    (hP : IsTamePolarization F ζ hζ q S P)
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (hψ : Continuous ψ) (hunitary : ∀ x, ‖(ψ x : ℂ)‖ = 1)
    (hconductor : HasConductorIntegers F q ψ)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (ε : Sign) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      KPLocalChartTopology.MatrixChartDepth F q m ∧
      μ (rootLevelSet F ζ hζ q m) ≠ ⊤ ∧ 0 < rootMass F ζ hζ q μ m ∧
      ∃ test : Fin 3 → scalarSections F ζ hζ q S P hP ε,
        (∀ j, (∀ k ∈ splitCongruenceSet F ζ hζ q m,
          scalarAction F ζ hζ q S P hP ε k (test j) = test j) ∧
          Function.support (test j).val ⊆ bruhatSupport F ζ hζ q S P π j m ∧
          (test j).val (eta F ζ hζ q π j *
            KPPGLLocalCover.W F ζ hζ (Sum.inr q)) = 1) ∧
        (∀ i j, HasStableValue F ζ hζ q S P hP ε π ψ μ
          (eta F ζ hζ q π i) (test j)
          ((rootMass F ζ hζ q μ m : ℂ) * if i = j then 1 else 0)) := by
  obtain ⟨mchart, hchart⟩ := TestConstruction.eventually_matrixChartDepth F q
  obtain ⟨mgeom, hgeom⟩ :=
    BruhatGeometry.eventually_actual_raw_bruhat_geometry F ζ hζ q S P
      hP htame π hπ ε
  refine ⟨max mchart mgeom, ?_⟩
  intro m hm
  obtain ⟨K, hK, _hcompactK, hweyl, hdescent, hcompact, hopen, hzero, hints, hcell⟩ :=
    hgeom m ((le_max_right _ _).trans hm)
  obtain ⟨test, htest, _hcharacteristic, hnormalized⟩ :=
    BruhatScalarTests.scalar_characteristic_sections F ζ hζ q S P
      hP ε π m K hK hweyl hdescent
  obtain ⟨hs, hfinite, hpositive, hball, hrestriction⟩ :=
    BruhatRootRestriction.root_restriction_and_mass F ζ hζ q S P
      hP ε π hπ μ m K hK hweyl hcompact hopen hzero hints hcell
      test (fun j => (htest j).2) hnormalized
  refine ⟨hchart m ((le_max_left _ _).trans hm), hfinite, hpositive,
    test, ?_, ?_⟩
  · intro j
    refine ⟨(htest j).1, (htest j).2, ?_⟩
    have hone : (1 : ActualCover F ζ hζ q) ∈ splitCongruenceSet F ζ hζ q m := by
      rw [← hK]
      exact K.one_mem
    simpa using hnormalized j 1 hone
  · exact TestConstruction.stable_delta_of_root_restriction F ζ hζ q S P
      hP ε π ψ hconductor μ test m hs hfinite hints hball hrestriction

end DedekindZetaZeroFree.KPTameJacquetBruhatTests

end

end

section

noncomputable section

namespace DedekindZetaZeroFree.KPTameJacquetTestDuality

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)

abbrev HL : Subgroup (actualTorus F ζ hζ q) := P.L.comap S.heisenberg.π

def IsTamePolarization : Prop :=
  P.L.map S.cubeClassEquiv.toMonoidHom =
    KPTameValuationCoordinates.unitCubeClasses (LocalField F q)

private theorem pgl_diagonal_injective (K : Type*) [Field K] (u v : Kˣ)
    (huv : Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d K u 1) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d K v 1)) : u = v := by
  obtain ⟨c, hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp huv
  have h11 := congrArg (fun g : GL (Fin 2) K => (g : Matrix (Fin 2) (Fin 2) K) 1 1) hc
  have h00 := congrArg (fun g : GL (Fin 2) K => (g : Matrix (Fin 2) (Fin 2) K) 0 0) hc
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar, Matrix.diagonal_apply] at h11 h00
  apply Units.ext
  calc
    (u : K) = (u : K) * (c : K) := by simp [h11]
    _ = (v : K) := h00

private theorem pgl_weyl_diagonal (K : Type*) [Field K] (u : Kˣ) :
    Matrix.ProjGenLinGroup.mk (KubotaRankTwo.w K) *
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d K u⁻¹ 1) =
    Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d K u 1) *
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.w K) := by
  rw [← map_mul, ← map_mul]
  apply Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr
  refine ⟨u, ?_⟩
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar, Matrix.diagonal_apply]

private theorem weyl_coordinate (h : actualTorus F ζ hζ q) :
    S.borel.coordinate (S.borel.weyl h) = (S.borel.coordinate h)⁻¹ := by
  apply pgl_diagonal_injective
  rw [← S.borel.torus_projection]
  rw [S.borel.weyl_from_lift, map_mul, map_mul, map_inv, S.borel.liftedW_projection,
    S.borel.torus_projection]
  apply mul_left_cancel (a := Matrix.ProjGenLinGroup.mk (KubotaRankTwo.w (LocalField F q)))
  simp only [← mul_assoc, mul_inv_cancel, one_mul]
  exact (pgl_weyl_diagonal (LocalField F q) (S.borel.coordinate h)).symm

theorem weyl_preserves_HL (hP : IsTamePolarization F ζ hζ q S P)
    (h : HL F ζ hζ q S P) :
    S.borel.weyl (h : actualTorus F ζ hζ q) ∈ HL F ζ hζ q S P := by
  have hm : S.cubeClassEquiv (S.heisenberg.π (h : actualTorus F ζ hζ q)) ∈
      KPTameValuationCoordinates.unitCubeClasses (LocalField F q) := by
    rw [← hP]
    exact ⟨S.heisenberg.π h, h.property, rfl⟩
  have hw : S.cubeClassEquiv (S.heisenberg.π (S.borel.weyl h)) =
      (S.cubeClassEquiv (S.heisenberg.π (h : actualTorus F ζ hζ q)))⁻¹ := by
    rw [S.cube_class, S.cube_class, weyl_coordinate F ζ hζ q S]
    exact map_inv (QuotientGroup.mk' _) _
  change S.heisenberg.π (S.borel.weyl h) ∈ P.L
  have hi := (KPTameValuationCoordinates.unitCubeClasses (LocalField F q)).inv_mem hm
  rw [← hw, ← hP] at hi
  obtain ⟨d, hd, he⟩ := hi
  exact S.cubeClassEquiv.injective he ▸ hd

def weylHL (hP : IsTamePolarization F ζ hζ q S P) :
    HL F ζ hζ q S P →* HL F ζ hζ q S P where
  toFun h := ⟨S.borel.weyl h, weyl_preserves_HL F ζ hζ q S P hP h⟩
  map_one' := Subtype.ext (map_one S.borel.weyl)
  map_mul' x y := Subtype.ext (map_mul S.borel.weyl
    (x : actualTorus F ζ hζ q) (y : actualTorus F ζ hζ q))

def BL : Subgroup (ActualCover F ζ hζ q) :=
  ((HL F ζ hζ q S P).comap S.borel.retract).map S.borel.B.subtype

def inBorel (b : BL F ζ hζ q S P) : S.borel.B :=
  ⟨b, by
    obtain ⟨a, _, ha⟩ := b.property
    exact ha ▸ a.property⟩

def retractL (b : BL F ζ hζ q S P) : HL F ζ hζ q S P :=
  ⟨S.borel.retract (inBorel F ζ hζ q S P b), by
    obtain ⟨a, ha, he⟩ := b.property
    have he' : inBorel F ζ hζ q S P b = a := Subtype.ext he.symm
    rw [he']
    exact ha⟩

def chiH (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (h : HL F ζ hζ q S P) : ℂ :=
  (match ε with
    | .plus => (P.ωL h : ℂ)
    | .minus => (P.ωL (weylHL F ζ hζ q S P hP h) : ℂ)) *
    normPower (LocalField F q) (S.borel.coordinate h) (1 / 2)

def chi (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (b : BL F ζ hζ q S P) : ℂ :=
  chiH F ζ hζ q S P hP ε (retractL F ζ hζ q S P b)

def scalarSections (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign) :
    Submodule ℂ (ActualCover F ζ hζ q → ℂ) where
  carrier := {f | (∀ (b : BL F ζ hζ q S P) (g : ActualCover F ζ hζ q),
    f ((b : ActualCover F ζ hζ q) * g) = chi F ζ hζ q S P hP ε b * f g) ∧
    SmoothVector rightTranslationRepresentation f}
  zero_mem' := ⟨by intros; simp, ⟨⊤, by intros; simp⟩⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨?_, (mem_smoothSubmodule _ _).mp ((smoothSubmodule _).add_mem
      ((mem_smoothSubmodule _ _).mpr hf.2) ((mem_smoothSubmodule _ _).mpr hg.2))⟩
    intro b x
    simp only [Pi.add_apply, hf.1, hg.1, mul_add]
  smul_mem' := by
    intro c f hf
    refine ⟨?_, (mem_smoothSubmodule _ _).mp ((smoothSubmodule _).smul_mem c
      ((mem_smoothSubmodule _ _).mpr hf.2))⟩
    intro b x
    simp only [Pi.smul_apply, smul_eq_mul, hf.1]
    ring

 theorem scalarSections_stable
    (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign) (g : ActualCover F ζ hζ q) :
    scalarSections F ζ hζ q S P hP ε ≤
      (scalarSections F ζ hζ q S P hP ε).comap (rightTranslationRepresentation g) := by
  intro f hf
  refine ⟨?_, (mem_smoothSubmodule _ _).mp (smoothSubmodule_stable _ g
    ((mem_smoothSubmodule _ _).mpr hf.2))⟩
  intro b x
  change f (((b : ActualCover F ζ hζ q) * x) * g) = _
  rw [mul_assoc, hf.1]
  rfl

def scalarAction (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign) :
    Representation ℂ (ActualCover F ζ hζ q) (scalarSections F ζ hζ q S P hP ε) :=
  rightTranslationRepresentation.subrepresentation _
    (scalarSections_stable F ζ hζ q S P hP ε)

def eta (π : (LocalField F q)ˣ) (j : Fin 3) : ActualCover F ζ hζ q :=
  KPPGLLocalCover.A F ζ hζ (Sum.inr q) (π ^ j.val)

def expandingBall (π : (LocalField F q)ˣ) (r : ℕ) : Set (LocalField F q) :=
  {x | ∃ o : 𝒪[LocalField F q], x = ((π ^ r : (LocalField F q)ˣ) : LocalField F q)⁻¹ * o}

def jacquetIntegrand (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (ψ : Multiplicative (LocalField F q) →* ℂˣ) (a : ActualCover F ζ hζ q)
    (f : scalarSections F ζ hζ q S P hP ε) (x : LocalField F q) : ℂ :=
  f.val (a * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
    KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) *
    (ψ (Multiplicative.ofAdd (-x)) : ℂ)

def HasStableValue (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (π : (LocalField F q)ˣ) (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (μ : Measure (LocalField F q)) (a : ActualCover F ζ hζ q)
    (f : scalarSections F ζ hζ q S P hP ε) (z : ℂ) : Prop :=
  ∃ r₀ : ℕ, ∀ r ≥ r₀,
    IntegrableOn (jacquetIntegrand F ζ hζ q S P hP ε ψ a f)
      (expandingBall F q π r) μ ∧
    (∫ x in expandingBall F q π r,
      jacquetIntegrand F ζ hζ q S P hP ε ψ a f x ∂μ) = z

theorem stable_value_unique
    (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (π : (LocalField F q)ˣ) (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (μ : Measure (LocalField F q)) (a : ActualCover F ζ hζ q)
    (f : scalarSections F ζ hζ q S P hP ε) {z z' : ℂ}
    (hz : HasStableValue F ζ hζ q S P hP ε π ψ μ a f z)
    (hz' : HasStableValue F ζ hζ q S P hP ε π ψ μ a f z') : z = z' := by
  obtain ⟨r, hr⟩ := hz
  obtain ⟨r', hr'⟩ := hz'
  exact (hr (max r r') (le_max_left _ _)).2.symm.trans
    (hr' (max r r') (le_max_right _ _)).2

def HasConductorIntegers (ψ : Multiplicative (LocalField F q) →* ℂˣ) : Prop :=
  ∀ y : LocalField F q,
    (∀ x : 𝒪[LocalField F q], ψ (Multiplicative.ofAdd ((x : LocalField F q) * y)) = 1) ↔
      y ∈ (valuation (LocalField F q)).integer

def splitCongruenceSet (m : ℕ) : Set (ActualCover F ζ hζ q) :=
  Set.range (fun k : KPLocalCube.Gamma F q m =>
    KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPLocalCover.sectionMap F ζ hζ (Sum.inr q) k.val))

def rootLevelSet (m : ℕ) : Set (LocalField F q) :=
  {x | KPPGLLocalCover.N F ζ hζ (Sum.inr q) x ∈ splitCongruenceSet F ζ hζ q m}

def rootMass (μ : Measure (LocalField F q)) (m : ℕ) : ℝ :=
  (μ (rootLevelSet F ζ hζ q m)).toReal

def bruhatSupport (π : (LocalField F q)ˣ) (j : Fin 3) (m : ℕ) :
    Set (ActualCover F ζ hζ q) :=
  {g | ∃ (b : BL F ζ hζ q S P) (k : ActualCover F ζ hζ q),
    k ∈ splitCongruenceSet F ζ hζ q m ∧
      g = b * eta F ζ hζ q π j * k * KPPGLLocalCover.W F ζ hζ (Sum.inr q)}

abbrev whittakerSpace (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (ψ : Multiplicative (LocalField F q) →* ℂˣ) :=
  algebraicWhittaker (scalarAction F ζ hζ q S P hP ε)
    (KPLocalSmoothRepresentation.upperRoot F ζ hζ q) ψ

abbrev Jacquet (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (ψ : Multiplicative (LocalField F q) →* ℂˣ) :=
  RootCoinvariants (scalarAction F ζ hζ q S P hP ε)
    (KPLocalSmoothRepresentation.upperRoot F ζ hζ q) ψ

def descend (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (L : whittakerSpace F ζ hζ q S P hP ε ψ) :
    Jacquet F ζ hζ q S P hP ε ψ →ₗ[ℂ] ℂ :=
  rootCoinvariantsLift (scalarAction F ζ hζ q S P hP ε)
    (KPLocalSmoothRepresentation.upperRoot F ζ hζ q) ψ
    ⟨L.val, by
      intro t f
      simpa only [smul_eq_mul] using L.property t f⟩

def jacquetDualEquiv (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (ψ : Multiplicative (LocalField F q) →* ℂˣ) :
    (Jacquet F ζ hζ q S P hP ε ψ →ₗ[ℂ] ℂ) ≃ₗ[ℂ]
      whittakerSpace F ζ hζ q S P hP ε ψ := by
  let e : RootEquivariantMaps (scalarAction F ζ hζ q S P hP ε)
      (KPLocalSmoothRepresentation.upperRoot F ζ hζ q) ψ ℂ ≃ₗ[ℂ]
      whittakerSpace F ζ hζ q S P hP ε ψ :=
    { toFun := fun L => ⟨L.val, by
        intro t f
        simpa only [smul_eq_mul] using L.property t f⟩
      invFun := fun L => ⟨L.val, by
        intro t f
        simpa only [smul_eq_mul] using L.property t f⟩
      left_inv := by intro L; rfl
      right_inv := by intro L; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact (rootCoinvariantsUniversalEquiv (scalarAction F ζ hζ q S P hP ε)
    (KPLocalSmoothRepresentation.upperRoot F ζ hζ q) ψ ℂ).trans e

@[simp] theorem descend_mk
    (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (L : whittakerSpace F ζ hζ q S P hP ε ψ)
    (f : scalarSections F ζ hζ q S P hP ε) :
    descend F ζ hζ q S P hP ε ψ L
      (rootCoinvariantsMk (scalarAction F ζ hζ q S P hP ε)
        (KPLocalSmoothRepresentation.upperRoot F ζ hζ q) ψ f) = L.val f := by
  exact rootCoinvariantsLift_mk _ _ _ _ _

theorem descend_basis_separates
    (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (Λ : Module.Basis (Fin 3) ℂ (whittakerSpace F ζ hζ q S P hP ε ψ))
    {x y : Jacquet F ζ hζ q S P hP ε ψ}
    (hxy : ∀ i, descend F ζ hζ q S P hP ε ψ (Λ i) x =
      descend F ζ hζ q S P hP ε ψ (Λ i) y) : x = y := by
  let b := Λ.map (jacquetDualEquiv F ζ hζ q S P hP ε ψ).symm
  have he : Module.Dual.eval ℂ _ x = Module.Dual.eval ℂ _ y := by
    apply b.ext
    exact hxy
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ (x - y)).mp
  intro φ
  have hφ := LinearMap.congr_fun he φ
  simpa using sub_eq_zero.mpr hφ

theorem normalized_test_dual_basis
    (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (Λ : Module.Basis (Fin 3) ℂ (whittakerSpace F ζ hζ q S P hP ε ψ))
    (v : ℂ) (hv : v ≠ 0)
    (test : Fin 3 → scalarSections F ζ hζ q S P hP ε)
    (hpair : ∀ i j, (Λ i).val (test j) = v * if i = j then 1 else 0) :
    ∃ dual : Module.Basis (Fin 3) ℂ (Jacquet F ζ hζ q S P hP ε ψ),
      (∀ j, dual j = rootCoinvariantsMk (scalarAction F ζ hζ q S P hP ε)
        (KPLocalSmoothRepresentation.upperRoot F ζ hζ q) ψ (v⁻¹ • test j)) ∧
      (∀ i j, descend F ζ hζ q S P hP ε ψ (Λ i) (dual j) =
        if i = j then 1 else 0) := by
  let e : Fin 3 → Jacquet F ζ hζ q S P hP ε ψ := fun j =>
    rootCoinvariantsMk (scalarAction F ζ hζ q S P hP ε)
      (KPLocalSmoothRepresentation.upperRoot F ζ hζ q) ψ (v⁻¹ • test j)
  let d : Fin 3 → Module.Dual ℂ (Jacquet F ζ hζ q S P hP ε ψ) :=
    fun i => descend F ζ hζ q S P hP ε ψ (Λ i)
  have hd : ∀ i j, d i (e j) = if i = j then 1 else 0 := by
    intro i j
    simp only [d, e, descend_mk, map_smul, smul_eq_mul, hpair]
    rw [← mul_assoc, inv_mul_cancel₀ hv, one_mul]
  have hdual : Module.DualBases e d :=
    { eval_same := fun i => by simpa using hd i i
      eval_of_ne := fun i j hij => by simpa [hij] using hd i j
      total := fun h => descend_basis_separates F ζ hζ q S P hP ε ψ Λ h }
  refine ⟨hdual.basis, ?_, ?_⟩
  · intro j
    exact congrFun hdual.coe_basis j
  · intro i j
    change d i (hdual.basis j) = _
    rw [show hdual.basis j = e j from congrFun hdual.coe_basis j]
    exact hd i j

theorem stable_value_torus_covariance
    (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (π : (LocalField F q)ˣ) (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (μ : Measure (LocalField F q)) (h : HL F ζ hζ q S P)
    (a : ActualCover F ζ hζ q) (f : scalarSections F ζ hζ q S P hP ε) (z : ℂ)
    (hz : HasStableValue F ζ hζ q S P hP ε π ψ μ a f z) :
    HasStableValue F ζ hζ q S P hP ε π ψ μ
      ((S.borel.torus h : ActualCover F ζ hζ q) * a) f
      (chiH F ζ hζ q S P hP ε h * z) := by
  let b : BL F ζ hζ q S P :=
    ⟨(S.borel.torus h : ActualCover F ζ hζ q),
      ⟨S.borel.torus h, by
        change S.borel.retract (S.borel.torus h) ∈ HL F ζ hζ q S P
        rw [S.borel.retract_torus]
        exact h.property, rfl⟩⟩
  have hb : retractL F ζ hζ q S P b = h := by
    apply Subtype.ext
    change S.borel.retract (inBorel F ζ hζ q S P b) = h
    have hi : inBorel F ζ hζ q S P b = S.borel.torus h := Subtype.ext rfl
    rw [hi, S.borel.retract_torus]
  have he : jacquetIntegrand F ζ hζ q S P hP ε ψ
      ((S.borel.torus h : ActualCover F ζ hζ q) * a) f =
      fun x => chiH F ζ hζ q S P hP ε h *
        jacquetIntegrand F ζ hζ q S P hP ε ψ a f x := by
    funext x
    dsimp only [jacquetIntegrand]
    rw [mul_assoc (S.borel.torus h : ActualCover F ζ hζ q),
      mul_assoc (S.borel.torus h : ActualCover F ζ hζ q)]
    rw [show f.val ((S.borel.torus h : ActualCover F ζ hζ q) *
        (a * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
          KPPGLLocalCover.N F ζ hζ (Sum.inr q) x)) =
        chi F ζ hζ q S P hP ε b * f.val
        (a * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
          KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) from f.property.1 b _]
    rw [chi, hb, mul_assoc]
  obtain ⟨r₀, hr⟩ := hz
  refine ⟨r₀, ?_⟩
  intro r hrr
  obtain ⟨hint, hval⟩ := hr r hrr
  rw [he]
  exact ⟨hint.const_mul _, by rw [integral_const_mul, hval]⟩

def TameJacquetTestDualityOutput
    (hP : IsTamePolarization F ζ hζ q S P) (π : (LocalField F q)ˣ)
    (ψ : Multiplicative (LocalField F q) →* ℂˣ) (μ : Measure (LocalField F q)) : Prop :=
  ∀ ε : Sign, ∃ Λ : Module.Basis (Fin 3) ℂ (whittakerSpace F ζ hζ q S P hP ε ψ),
    (∀ j f, HasStableValue F ζ hζ q S P hP ε π ψ μ
      (eta F ζ hζ q π j) f ((Λ j).val f)) ∧
    (∀ (h : HL F ζ hζ q S P) (a : ActualCover F ζ hζ q)
      (f : scalarSections F ζ hζ q S P hP ε) (z : ℂ),
      HasStableValue F ζ hζ q S P hP ε π ψ μ a f z →
      HasStableValue F ζ hζ q S P hP ε π ψ μ
        ((S.borel.torus h : ActualCover F ζ hζ q) * a) f
        (chiH F ζ hζ q S P hP ε h * z)) ∧
    (∃ m₀ : ℕ, ∀ m ≥ m₀,
      KPLocalChartTopology.MatrixChartDepth F q m ∧
      μ (rootLevelSet F ζ hζ q m) ≠ ⊤ ∧ 0 < rootMass F ζ hζ q μ m ∧
      ∃ test : Fin 3 → scalarSections F ζ hζ q S P hP ε,
        (∀ j, (∀ k ∈ splitCongruenceSet F ζ hζ q m,
          scalarAction F ζ hζ q S P hP ε k (test j) = test j) ∧
          Function.support (test j).val ⊆ bruhatSupport F ζ hζ q S P π j m ∧
          (test j).val (eta F ζ hζ q π j * KPPGLLocalCover.W F ζ hζ (Sum.inr q)) = 1) ∧
        (∀ i j, (Λ i).val (test j) =
          (rootMass F ζ hζ q μ m : ℂ) * if i = j then 1 else 0) ∧
        ∃ dual : Module.Basis (Fin 3) ℂ (Jacquet F ζ hζ q S P hP ε ψ),
          (∀ j, dual j = rootCoinvariantsMk (scalarAction F ζ hζ q S P hP ε)
            (KPLocalSmoothRepresentation.upperRoot F ζ hζ q) ψ
            ((rootMass F ζ hζ q μ m : ℂ)⁻¹ • test j)) ∧
          (∀ i j, descend F ζ hζ q S P hP ε ψ (Λ i) (dual j) =
            if i = j then 1 else 0))

theorem tame_jacquet_test_duality
    (hP : IsTamePolarization F ζ hζ q S P)
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (hψ : Continuous ψ) (hunitary : ∀ x, ‖(ψ x : ℂ)‖ = 1)
    (hconductor : HasConductorIntegers F q ψ)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1) :
    TameJacquetTestDualityOutput F ζ hζ q S P hP π ψ μ := by
  intro ε
  have hL := KPTameJacquetBruhatTests.stable_whittaker_family
    F ζ hζ q S P hP htame π hπ ψ hψ hunitary hconductor μ hμ ε
  change ∃ L : Fin 3 → whittakerSpace F ζ hζ q S P hP ε ψ,
    ∀ j f, HasStableValue F ζ hζ q S P hP ε π ψ μ
      (eta F ζ hζ q π j) f ((L j).val f) at hL
  obtain ⟨L, hstable⟩ := hL
  have htests := KPTameJacquetBruhatTests.compact_bruhat_tests
    F ζ hζ q S P hP htame π hπ ψ hψ hunitary hconductor μ hμ ε
  change ∃ m₀ : ℕ, ∀ m ≥ m₀,
    KPLocalChartTopology.MatrixChartDepth F q m ∧
    μ (rootLevelSet F ζ hζ q m) ≠ ⊤ ∧ 0 < rootMass F ζ hζ q μ m ∧
    ∃ test : Fin 3 → scalarSections F ζ hζ q S P hP ε,
      (∀ j, (∀ k ∈ splitCongruenceSet F ζ hζ q m,
        scalarAction F ζ hζ q S P hP ε k (test j) = test j) ∧
        Function.support (test j).val ⊆ bruhatSupport F ζ hζ q S P π j m ∧
        (test j).val (eta F ζ hζ q π j *
          KPPGLLocalCover.W F ζ hζ (Sum.inr q)) = 1) ∧
      (∀ i j, HasStableValue F ζ hζ q S P hP ε π ψ μ
        (eta F ζ hζ q π i) (test j)
        ((rootMass F ζ hζ q μ m : ℂ) * if i = j then 1 else 0)) at htests
  obtain ⟨m₀, htests⟩ := htests
  have hpair : ∀ m ≥ m₀, ∀ test : Fin 3 → scalarSections F ζ hζ q S P hP ε,
      (∀ i j, HasStableValue F ζ hζ q S P hP ε π ψ μ
        (eta F ζ hζ q π i) (test j)
        ((rootMass F ζ hζ q μ m : ℂ) * if i = j then 1 else 0)) →
      ∀ i j, (L i).val (test j) =
        (rootMass F ζ hζ q μ m : ℂ) * if i = j then 1 else 0 := by
    intro m hm test hv i j
    exact stable_value_unique F ζ hζ q S P hP ε π ψ μ _ _
      (hstable i (test j)) (hv i j)
  have hdim := KPTameJacquetBruhatTests.whittaker_dimension_bound
    F ζ hζ q S P hP htame ψ hψ hunitary hconductor ε
  change FiniteDimensional ℂ (whittakerSpace F ζ hζ q S P hP ε ψ) ∧
    Module.finrank ℂ (whittakerSpace F ζ hζ q S P hP ε ψ) ≤ 3 at hdim
  letI := hdim.1
  obtain ⟨_, _, hpos, test, _, hv⟩ := htests m₀ le_rfl
  have hnonzero : (rootMass F ζ hζ q μ m₀ : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt hpos
  obtain ⟨Λ, hΛ⟩ := KPTameJacquetBruhatTests.basis_of_delta_tests
    (algebraicWhittaker (scalarAction F ζ hζ q S P hP ε)
      (KPLocalSmoothRepresentation.upperRoot F ζ hζ q) ψ)
    L test (rootMass F ζ hζ q μ m₀ : ℂ) hnonzero
    (by intro i j; simpa using hpair m₀ le_rfl test hv i j)
    (by simpa using hdim.2)
  refine ⟨Λ, ?_, ?_, m₀, ?_⟩
  · intro j f
    rw [hΛ]
    exact hstable j f
  · intro h a f z hz
    exact stable_value_torus_covariance F ζ hζ q S P hP ε π ψ μ h a f z hz
  · intro m hm
    obtain ⟨hdepth, hfinite, hpositive, test, hsupport, hvalues⟩ := htests m hm
    have hp : ∀ i j, (Λ i).val (test j) =
        (rootMass F ζ hζ q μ m : ℂ) * if i = j then 1 else 0 := by
      intro i j
      rw [hΛ]
      exact hpair m hm test hvalues i j
    refine ⟨hdepth, hfinite, hpositive, test, hsupport, hp, ?_⟩
    apply normalized_test_dual_basis F ζ hζ q S P hP ε ψ Λ
      (rootMass F ζ hζ q μ m : ℂ) _ test hp
    exact_mod_cast ne_of_gt hpositive

end DedekindZetaZeroFree.KPTameJacquetTestDuality

end

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.TorusValuedSectionReconstruction
section








noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeSectionReconstruction

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneOppositeZero KPRankOneForwardTestVector
open KPTameJacquetTestDuality
open KPTameValuationCoordinates

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (hP : IsTamePolarization F ζ hζ q S P)

private theorem scalar_retract_reduction
    (ε : Sign) (f : scalarSections F ζ hζ q S P hP ε)
    (b : S.borel.B) (g : ActualCover F ζ hζ q) :
    f.val ((b : ActualCover F ζ hζ q) * g) =
      f.val ((S.borel.torus (S.borel.retract b) : ActualCover F ζ hζ q) * g) := by
  let a : S.borel.B := b * (S.borel.torus (S.borel.retract b))⁻¹
  have ha : S.borel.retract a = 1 := by
    simp [a, S.borel.retract_torus]
  let aL : BL F ζ hζ q S P := ⟨a, ⟨a, by
    change S.borel.retract a ∈ HL F ζ hζ q S P
    rw [ha]
    exact Subgroup.one_mem _, rfl⟩⟩
  have hr : (retractL F ζ hζ q S P aL : actualTorus F ζ hζ q) = 1 := by
    change S.borel.retract (inBorel F ζ hζ q S P aL) = 1
    have : inBorel F ζ hζ q S P aL = a := Subtype.ext rfl
    rw [this, ha]
  have hc : chi F ζ hζ q S P hP ε aL = 1 := by
    have hr' : retractL F ζ hζ q S P aL = 1 := Subtype.ext hr
    cases ε <;> simp [chi, chiH, hr', normPower, localAbs_one]
  have hf := f.property.1 aL
    ((S.borel.torus (S.borel.retract b) : ActualCover F ζ hζ q) * g)
  rw [hc, one_mul] at hf
  simpa [aL, a, mul_assoc] using hf

private theorem normPower_product (x y : (LocalField F q)ˣ) :
    normPower (LocalField F q) (x * y) (1 / 2) =
      normPower (LocalField F q) x (1 / 2) *
        normPower (LocalField F q) y (1 / 2) := by
  simp [normPower, localAbs_mul, Real.log_mul (ne_of_gt (localAbs_pos _ x))
    (ne_of_gt (localAbs_pos _ y)), mul_add, Complex.exp_add]

theorem reconstruction_section_membership
    (ε : Sign) (f : scalarSections F ζ hζ q S P hP ε)
    (v : ActualCover F ζ hζ q → InducedModule P)
    (hv : ∀ g t, (v g).val t =
      let t' := match ε with
        | .plus => t
        | .minus => S.borel.weyl.symm t
      (normPower (LocalField F q) (S.borel.coordinate t') (1 / 2))⁻¹ *
        f.val ((S.borel.torus t' : ActualCover F ζ hζ q) * g)) :
    v ∈ sectionSpace S.borel P ε 0 := by
  refine ⟨?_, ?_⟩
  · intro b g
    apply Subtype.ext
    funext t
    cases ε <;> simp only [inducingAction, inducingScalar,
      normPower, zero_mul, Complex.exp_zero, mul_one,
      LinearMap.smul_apply, deltaHalf]
    · change (v ((b : ActualCover F ζ hζ q) * g)).val t =
        normPower (LocalField F q) (S.borel.coordinate (S.borel.retract b)) (1 / 2) *
          (v g).val (t * S.borel.retract b)
      rw [hv, hv]
      simp only [map_mul]
      have hf := scalar_retract_reduction F ζ hζ q S P hP Sign.plus f
        (S.borel.torus t * b) g
      simp only [map_mul, S.borel.retract_torus, Subgroup.coe_mul,
        mul_assoc] at hf
      rw [hf, normPower_product]
      have hn : normPower (LocalField F q)
          (S.borel.coordinate (S.borel.retract b)) (1 / 2) ≠ 0 :=
        Complex.exp_ne_zero _
      have ht : normPower (LocalField F q) (S.borel.coordinate t) (1 / 2) ≠ 0 :=
        Complex.exp_ne_zero _
      field_simp
      simp only [Subgroup.coe_mul, mul_assoc]
    · change (v ((b : ActualCover F ζ hζ q) * g)).val t =
        normPower (LocalField F q) (S.borel.coordinate (S.borel.retract b)) (1 / 2) *
          (v g).val (t * S.borel.weyl (S.borel.retract b))
      rw [hv, hv]
      simp only [map_mul, S.borel.weyl.symm_apply_apply]
      have hf := scalar_retract_reduction F ζ hζ q S P hP Sign.minus f
        (S.borel.torus (S.borel.weyl.symm t) * b) g
      simp only [map_mul, S.borel.retract_torus, Subgroup.coe_mul,
        mul_assoc] at hf
      rw [hf, normPower_product]
      have hn : normPower (LocalField F q)
          (S.borel.coordinate (S.borel.retract b)) (1 / 2) ≠ 0 :=
        Complex.exp_ne_zero _
      have ht : normPower (LocalField F q)
          (S.borel.coordinate (S.borel.weyl.symm t)) (1 / 2) ≠ 0 :=
        Complex.exp_ne_zero _
      field_simp
      simp only [Subgroup.coe_mul, mul_assoc]
  · obtain ⟨J, hJ⟩ := f.property.2
    refine ⟨J, ?_⟩
    intro j hj
    funext g
    apply Subtype.ext
    funext t
    change (v (g * j)).val t = (v g).val t
    rw [hv, hv]
    have hf : ∀ x, f.val (x * j) = f.val x := congrFun (hJ j hj)
    cases ε <;> simp only [← mul_assoc, hf]

end DedekindZetaZeroFree.KPTameTransposeSectionReconstruction

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Tame.TransposeKernelTestCoefficients
section








noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeKernelUnfoldingRaw

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneOppositeZero KPRankOneForwardTestVector
open KPTameJacquetTestDuality
open KPTameValuationCoordinates

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (hP : IsTamePolarization F ζ hζ q S P)

variable (coordinates : ∀ ε : Sign,
  sectionSpace S.borel P ε 0 ≃ₗ[ℂ] scalarSections F ζ hζ q S P hP ε)

variable (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
  (ξ : (valuation (LocalField F q)).integer) (hξ : IsPrimitiveRoot ξ 3)

def deformedTest (f : scalarSections F ζ hζ q S P hP .minus) (s : ℂ) :
    sectionSpace S.borel P .minus (sourceParameter .minus s) :=
  compactTrivialization S.borel P S.iwasawa .minus (sourceParameter .minus s)
    ((compactTrivialization S.borel P S.iwasawa .minus 0).symm
      ((coordinates .minus).symm f))

def HasStableIntegral (π : (LocalField F q)ˣ) (g : LocalField F q → ℂ) (z : ℂ) : Prop :=
  ∃ r₀ : ℕ, ∀ r ≥ r₀,
    IntegrableOn g (expandingBall F q π r) μ ∧
      (∫ x in expandingBall F q π r, g x ∂μ) = z

def diagonalLift (π : (LocalField F q)ˣ) (f : DiagonalValuations) :
    ActualCover F ζ hζ q :=
  KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
    (KPLocalCover.sectionMap F ζ hζ (Sum.inr q)
      (KubotaRankTwo.d (LocalField F q) (π ^ f.1) (π ^ f.2)))

def testSupport (a : ActualCover F ζ hζ q) (m : ℕ) : Set (ActualCover F ζ hζ q) :=
  {g | ∃ (b : BL F ζ hζ q S P) (k : ActualCover F ζ hζ q),
    k ∈ splitCongruenceSet F ζ hζ q m ∧
      g = b * a * k * KPPGLLocalCover.W F ζ hζ (Sum.inr q)}

def IsMinusTest (a : ActualCover F ζ hζ q) (m : ℕ)
    (f : scalarSections F ζ hζ q S P hP .minus) : Prop :=
  (∀ k ∈ splitCongruenceSet F ζ hζ q m,
    scalarAction F ζ hζ q S P hP .minus k f = f) ∧
  Function.support f.val ⊆ testSupport F ζ hζ q S P a m ∧
  f.val (a * KPPGLLocalCover.W F ζ hζ (Sum.inr q)) = 1

def lowShell : Set (LocalField F q) := (valuation (LocalField F q)).integer

def conductorOneShell (π : (LocalField F q)ˣ) : Set (LocalField F q) :=
  expandingBall F q π 1 \ lowShell F q

end DedekindZetaZeroFree.KPTameTransposeKernelUnfoldingRaw

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.CubicBorel.LowShellUnitCharts
section






noncomputable section
namespace DedekindZetaZeroFree.ActualFiniteBorel.LowShellUnitCharts
open scoped NumberField Classical commutatorElement
open NumberField IsDedekindDomain ValuativeRel
open KPLocalExceptionalConstruction KPTameJacquetTestDuality
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))

theorem torus_conjugate (a : actualTorus F ζ hζ q) (v : (LocalField F q)ˣ) :
    (a : ActualCover F ζ hζ q) * KPPGLLocalCover.A F ζ hζ (Sum.inr q) v *
        (a : ActualCover F ζ hζ q)⁻¹ =
    KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q)
      (KPHilbert.B3 F ζ hζ (Sum.inr q) (ActualFiniteTorus.coordinate F ζ hζ q a) v) *
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) v := by
  let u : actualTorus F ζ hζ q := ActualFiniteTorus.torusLift F ζ hζ q v
  have hu : ActualFiniteTorus.coordinate F ζ hζ q u = v :=
    ((ActualFiniteTorus.actual_torus_normal_form F ζ hζ q).2.2.2.2.2.2 1 v u (by
      simp [u, ActualFiniteTorus.torusLift, ActualFiniteTorus.normalWord])).1
  have hc := (ActualFiniteTorus.actual_cube_quotient_pairing F ζ hζ q).2.2.2.2.2.1 a u
  have hcv := congrArg (fun z : actualTorus F ζ hζ q => (z : ActualCover F ζ hζ q)) hc
  simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, hu] at hcv
  have he := congrArg (fun z : ActualCover F ζ hζ q => z * (u : ActualCover F ζ hζ q)) hcv
  simpa only [mul_assoc, inv_mul_cancel, mul_one, u, ActualFiniteTorus.torusLift,
    ActualFiniteTorus.normalWord, map_one, one_mul, ActualFiniteTorus.central,
    MonoidHom.codRestrict_apply] using he

theorem outer_chart (e : actualTorus F ζ hζ q) (v : (LocalField F q)ˣ)
    (x : LocalField F q) :
    ((e : ActualCover F ζ hζ q) * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) (x / (v : LocalField F q))) *
      KPPGLLocalCover.A F ζ hζ (Sum.inr q) v⁻¹ =
    ((e : ActualCover F ζ hζ q) * KPPGLLocalCover.A F ζ hζ (Sum.inr q) v *
        (e : ActualCover F ζ hζ q)⁻¹) *
      ((e : ActualCover F ζ hζ q) * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) := by
  rw [mul_assoc, KPCorrectedBruhatLifts.quotient_upper_diagonal,
    mul_assoc (e : ActualCover F ζ hζ q),
    ← mul_assoc (KPPGLLocalCover.W F ζ hζ (Sum.inr q)),
    KPCorrectedBruhatLifts.quotient_weyl_diagonal]
  simp only [inv_inv, Units.val_inv_eq_inv_val, div_inv_eq_mul, div_mul_cancel₀ x v.ne_zero]
  group
variable (S : CanonicalFiniteInducingData F ζ hζ q)

theorem actual_weyl_word (h : actualTorus F ζ hζ q) :
    ((S.borel.weyl h : actualTorus F ζ hζ q) : ActualCover F ζ hζ q) =
      (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹ * (h : ActualCover F ζ hζ q) *
        KPPGLLocalCover.W F ζ hζ (Sum.inr q) := by
  have hn : ((S.borel.cubeLift (-1) : actualTorus F ζ hζ q) : ActualCover F ζ hζ q) =
      KPPGLLocalCover.A F ζ hζ (Sum.inr q) (-1) := by
    rw [S.cube_actual]
    congr 1
    apply Units.ext
    change (-1 : LocalField F q) ^ 3 = -1
    ring
  have hc : Commute (h : ActualCover F ζ hζ q)
      (KPPGLLocalCover.A F ζ hζ (Sum.inr q) (-1)) := by
    have ht := Subgroup.mem_center_iff.mp (S.heisenberg.central
      (S.borel.cubeLift (-1)).property) h
    have ht' := congrArg (fun z : actualTorus F ζ hζ q => (z : ActualCover F ζ hζ q)) ht
    change _ * _ = _ * _ at ht'
    rw [hn] at ht'
    exact ht'
  rw [← S.torus_full, S.borel.weyl_from_lift, S.torus_full,
    (S.openCell S.polarization).weyl_eq]
  simp only [KPRankOneOpenCellKernel.signedWeyl,
    KPRankOneOpenCellKernel.signedWeylRaw, map_mul]
  change (KPPGLLocalCover.A F ζ hζ (Sum.inr q) (-1) *
      KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹ * (h : ActualCover F ζ hζ q) *
      (KPPGLLocalCover.A F ζ hζ (Sum.inr q) (-1) *
        KPPGLLocalCover.W F ζ hζ (Sum.inr q)) = _
  rw [mul_inv_rev]
  calc
    _ = (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹ *
        ((KPPGLLocalCover.A F ζ hζ (Sum.inr q) (-1))⁻¹ *
          ((h : ActualCover F ζ hζ q) * KPPGLLocalCover.A F ζ hζ (Sum.inr q) (-1))) *
        KPPGLLocalCover.W F ζ hζ (Sum.inr q) := by group
    _ = _ := by rw [hc.eq, inv_mul_cancel_left]

theorem coordinate_normal_word (h : actualTorus F ζ hζ q)
    (e : rootsOfUnity 3 F) (v : (LocalField F q)ˣ)
    (hh : (h : ActualCover F ζ hζ q) =
      KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e *
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) v) : S.borel.coordinate h = v := by
  let a : actualTorus F ζ hζ q := ActualFiniteTorus.torusLift F ζ hζ q v
  have ha : (a : ActualCover F ζ hζ q) = KPPGLLocalCover.A F ζ hζ (Sum.inr q) v := by
    simp [a, ActualFiniteTorus.torusLift, ActualFiniteTorus.normalWord]
  have he : h = (S.central e : actualTorus F ζ hζ q) * a := by
    apply Subtype.ext
    simpa only [Subgroup.coe_mul, S.central_actual, ha] using hh
  have hce : (S.central e : actualTorus F ζ hζ q) =
      (S.openCell S.polarization).centralTorus e := by
    apply Subtype.ext
    rw [S.central_actual, ← S.torus_full,
      (S.openCell S.polarization).central_eq]
  rw [he, map_mul, hce, (S.openCell S.polarization).central_coordinate,
    S.coordinate_lift a v ha, one_mul]

theorem normalized_chiH_word (P : KPLocalStoneVonNeumann.Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P)
    (hnorm : ∀ (h : HL F ζ hζ q S P) (e : rootsOfUnity 3 F)
      (u : (KPTameCompact.O F q)ˣ) (y : (LocalField F q)ˣ),
      (h.val : ActualCover F ζ hζ q) =
        KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e *
          KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u) *
          KPPGLLocalCover.A F ζ hζ (Sum.inr q) (y ^ 3) →
      (P.ωL h : ℂ) = (ordinaryIota F ζ hζ e : ℂ) *
        KPLocalPrincipalSeries.normPower (LocalField F q) (y ^ 3) (1 / 6))
    (h : HL F ζ hζ q S P) (e : rootsOfUnity 3 F) (u : (KPTameCompact.O F q)ˣ)
    (hh : (h.val : ActualCover F ζ hζ q) =
      KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e *
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u))
    (ε : KPLocalPrincipalSeries.Sign) :
    chiH F ζ hζ q S P hP ε h = (ordinaryIota F ζ hζ e : ℂ) := by
  have hA1 : KPPGLLocalCover.A F ζ hζ (Sum.inr q) 1 = 1 := by
    change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) 1) = 1
    rw [KPStandardLocalRootLifts.A_one, map_one]
  have hv : KPLocalPrincipalSeries.localAbs (LocalField F q)
      (KPTameCompact.unitInclusion F q u) = 1 := by
    have hu : valuation (LocalField F q) (KPTameCompact.unitInclusion F q u : LocalField F q) = 1 :=
      (Valuation.integer.integers (valuation (LocalField F q))).valuation_unit u
    simp [KPLocalPrincipalSeries.localAbs, hu]
  have hn : KPLocalPrincipalSeries.normPower (LocalField F q)
      (S.borel.coordinate h.val) (1 / 2) = 1 := by
    rw [coordinate_normal_word F ζ hζ q S h.val e _ hh]
    simp [KPLocalPrincipalSeries.normPower, hv]
  have homega : (P.ωL h : ℂ) = (ordinaryIota F ζ hζ e : ℂ) := by
    have ho := hnorm h e u 1 (by simpa [hA1] using hh)
    simpa [KPLocalPrincipalSeries.normPower, KPLocalPrincipalSeries.localAbs_one] using ho
  have hw : ((weylHL F ζ hζ q S P hP h).val : ActualCover F ζ hζ q) =
      KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e *
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u⁻¹) := by
    change ((S.borel.weyl h.val : actualTorus F ζ hζ q) : ActualCover F ζ hζ q) = _
    rw [actual_weyl_word F ζ hζ q S, hh]
    have hz := Subgroup.mem_center_iff.mp
      (KPPGLLocalCover.centralInjection_range_le_center F ζ hζ (Sum.inr q) ⟨e, rfl⟩)
      (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹
    rw [← mul_assoc, hz, mul_assoc, ← mul_assoc]
    have hW : (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹ =
        KPPGLLocalCover.W F ζ hζ (Sum.inr q) :=
      inv_eq_of_mul_eq_one_right (by simpa [pow_two] using KPPGLLocalCover.W_sq F ζ hζ (Sum.inr q))
    rw [hW, mul_assoc (KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e),
      KPCorrectedBruhatLifts.quotient_weyl_diagonal, mul_assoc]
    rw [mul_assoc (KPPGLLocalCover.A F ζ hζ (Sum.inr q) _),
      show KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.W F ζ hζ (Sum.inr q) = 1 from
        (by simpa [pow_two] using KPPGLLocalCover.W_sq F ζ hζ (Sum.inr q)), mul_one]
    congr 2
  have hminus : (P.ωL (weylHL F ζ hζ q S P hP h) : ℂ) =
      (ordinaryIota F ζ hζ e : ℂ) := by
    have ho := hnorm (weylHL F ζ hζ q S P hP h) e u⁻¹ 1 (by simpa [hA1] using hw)
    simpa [KPLocalPrincipalSeries.normPower, KPLocalPrincipalSeries.localAbs_one] using ho
  cases ε <;> simp only [chiH, hn, homega, hminus, mul_one]

local instance : (KPPGLLocalCover.scalarSubgroup F (Sum.inr q)).Normal :=
  KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr q)

theorem diagonal_coordinate (x y : (LocalField F q)ˣ)
    (a : actualTorus F ζ hζ q)
    (ha : (a : ActualCover F ζ hζ q) =
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
        (KPLocalCover.sectionMap F ζ hζ (Sum.inr q) (KubotaRankTwo.d (LocalField F q) x y))) :
    ActualFiniteTorus.coordinate F ζ hζ q a = x / y := by
  obtain ⟨⟨e, v⟩, he, _⟩ := (ActualFiniteTorus.actual_torus_normal_form F ζ hζ q).2.1 a
  have hp := congrArg (KPLocalSmoothRepresentation.projection F ζ hζ q) (he.symm.trans ha)
  have hz : KPLocalSmoothRepresentation.projection F ζ hζ q
      (KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e) = 1 := by
    change KPLocalSmoothRepresentation.ordinaryPGLMap F q
      (KPPGLLocalCover.projection F ζ hζ (Sum.inr q)
        (KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e)) = 1
    have hk : KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e ∈
        (KPPGLLocalCover.projection F ζ hζ (Sum.inr q)).ker := by
      rw [← KPPGLLocalCover.range_centralInjection_eq_ker_projection]
      exact ⟨e, rfl⟩
    rw [show KPPGLLocalCover.projection F ζ hζ (Sum.inr q)
      (KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e) = 1 from hk, map_one]
  simp only [ActualFiniteTorus.normalWord, map_mul, hz, one_mul] at hp
  change Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d (LocalField F q) v 1) =
    Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d (LocalField F q) x y) at hp
  obtain ⟨c, hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hp
  have h00 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) (LocalField F q) =>
    g.val 0 0) hc
  have h11 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) (LocalField F q) =>
    g.val 1 1) hc
  simp [Matrix.mul_apply, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar, Matrix.diagonal_apply, KubotaRankTwo.coe_d] at h00 h11
  have hv : v = x / y := by
    apply Units.ext
    simp only [Units.val_div_eq_div_val]
    apply (eq_div_iff y.ne_zero).mpr
    rw [← h11]
    exact h00
  rw [((ActualFiniteTorus.actual_torus_normal_form F ζ hζ q).2.2.2.2.2.2 e v a he).1, hv]

theorem unit_word_mem_HL
    (P : KPLocalStoneVonNeumann.Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P) (e : rootsOfUnity 3 F)
    (u : (KPTameCompact.O F q)ˣ) :
    (⟨ActualFiniteTorus.normalWord F ζ hζ q e (KPTameCompact.unitInclusion F q u),
      (ActualFiniteTorus.actual_torus_normal_form F ζ hζ q).1 e _⟩ : actualTorus F ζ hζ q)
      ∈ HL F ζ hζ q S P := by
  let h : actualTorus F ζ hζ q := ⟨ActualFiniteTorus.normalWord F ζ hζ q e
    (KPTameCompact.unitInclusion F q u),
      (ActualFiniteTorus.actual_torus_normal_form F ζ hζ q).1 e _⟩
  have hc : S.borel.coordinate h = KPTameCompact.unitInclusion F q u :=
    coordinate_normal_word F ζ hζ q S h e _ rfl
  change S.heisenberg.π h ∈ P.L
  have hu : S.cubeClassEquiv (S.heisenberg.π h) ∈
      KPTameValuationCoordinates.unitCubeClasses (LocalField F q) := by
    rw [S.cube_class, hc]
    exact ⟨KPTameCompact.unitInclusion F q u,
      (Subgroup.mem_sup_left ⟨u, rfl⟩), rfl⟩
  rw [← hP] at hu
  obtain ⟨d, hd, he⟩ := hu
  exact S.cubeClassEquiv.injective he ▸ hd

theorem literal_chi_ratio
    (P : KPLocalStoneVonNeumann.Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P)
    (hnorm : ∀ (h : HL F ζ hζ q S P) (e : rootsOfUnity 3 F)
      (u : (KPTameCompact.O F q)ˣ) (y : (LocalField F q)ˣ),
      (h.val : ActualCover F ζ hζ q) =
        KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e *
          KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u) *
          KPPGLLocalCover.A F ζ hζ (Sum.inr q) (y ^ 3) →
      (P.ωL h : ℂ) = (ordinaryIota F ζ hζ e : ℂ) *
        KPLocalPrincipalSeries.normPower (LocalField F q) (y ^ 3) (1 / 6))
    (bm bp : BL F ζ hζ q S P) (em ep : rootsOfUnity 3 F)
    (u : (KPTameCompact.O F q)ˣ)
    (hm : ((retractL F ζ hζ q S P bm).val : ActualCover F ζ hζ q) =
      KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) em *
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u))
    (hp : ((retractL F ζ hζ q S P bp).val : ActualCover F ζ hζ q) =
      KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) ep *
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u)) :
    chi F ζ hζ q S P hP .minus bm / chi F ζ hζ q S P hP .plus bp =
      (ordinaryIota F ζ hζ (em / ep) : ℂ) := by
  rw [chi, chi, normalized_chiH_word F ζ hζ q S P hP hnorm _ em u hm,
    normalized_chiH_word F ζ hζ q S P hP hnorm _ ep u hp, map_div,
    Units.val_div_eq_div_val]

end DedekindZetaZeroFree.ActualFiniteBorel.LowShellUnitCharts

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Tame.ConjugatedBorelChartsAndCharacterRatios
section







noncomputable section
namespace DedekindZetaZeroFree.KPTameLowShellConcreteCharts
open scoped NumberField Classical
open NumberField IsDedekindDomain ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPTameJacquetTestDuality KPTameTransposeKernelUnfoldingRaw KPTameValuationCoordinates
open ActualFiniteBorel.LowShellUnitCharts
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (hP : IsTamePolarization F ζ hζ q S P)

def diagonalTorus (π : (LocalField F q)ˣ) (f' : DiagonalValuations) :
    actualTorus F ζ hζ q :=
  ⟨diagonalLift F ζ hζ q π f', by
    refine ⟨KubotaRankTwo.d (LocalField F q) (π ^ f'.1) (π ^ f'.2), rfl, ?_, ?_⟩
    all_goals simp [KubotaRankTwo.d]⟩

theorem diagonalTorus_coordinate (π : (LocalField F q)ˣ) (f' : DiagonalValuations) :
    ActualFiniteTorus.coordinate F ζ hζ q (diagonalTorus F ζ hζ q π f') =
      π ^ (f'.1 - f'.2) := by
  rw [diagonal_coordinate F ζ hζ q (π ^ f'.1) (π ^ f'.2)
    (diagonalTorus F ζ hζ q π f') rfl, zpow_sub, div_eq_mul_inv]

def conjugateUnitHL (a : actualTorus F ζ hζ q) (u : (KPTameCompact.O F q)ˣ) :
    HL F ζ hζ q S P :=
  ⟨⟨ActualFiniteTorus.normalWord F ζ hζ q
      (KPHilbert.B3 F ζ hζ (Sum.inr q) (ActualFiniteTorus.coordinate F ζ hζ q a)
        (KPTameCompact.unitInclusion F q u)) (KPTameCompact.unitInclusion F q u),
      (ActualFiniteTorus.actual_torus_normal_form F ζ hζ q).1 _ _⟩,
    unit_word_mem_HL F ζ hζ q S P hP _ u⟩

def conjugateUnitBorel (a : actualTorus F ζ hζ q) (u : (KPTameCompact.O F q)ˣ) :
    BL F ζ hζ q S P :=
  ⟨S.borel.torus (conjugateUnitHL F ζ hζ q S P hP a u).val,
    ⟨S.borel.torus (conjugateUnitHL F ζ hζ q S P hP a u).val,
      by
        change S.borel.retract (S.borel.torus _) ∈ HL F ζ hζ q S P
        rw [S.borel.retract_torus]
        exact (conjugateUnitHL F ζ hζ q S P hP a u).property,
      rfl⟩⟩

theorem conjugateUnitBorel_word (a : actualTorus F ζ hζ q) (u : (KPTameCompact.O F q)ˣ) :
    (conjugateUnitBorel F ζ hζ q S P hP a u : ActualCover F ζ hζ q) =
      (a : ActualCover F ζ hζ q) * KPPGLLocalCover.A F ζ hζ (Sum.inr q)
        (KPTameCompact.unitInclusion F q u) * (a : ActualCover F ζ hζ q)⁻¹ := by
  rw [torus_conjugate F ζ hζ q]
  exact S.torus_full _

theorem conjugateUnitBorel_retract (a : actualTorus F ζ hζ q) (u : (KPTameCompact.O F q)ˣ) :
    ((retractL F ζ hζ q S P (conjugateUnitBorel F ζ hζ q S P hP a u)).val :
      ActualCover F ζ hζ q) =
      KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q)
        (KPHilbert.B3 F ζ hζ (Sum.inr q) (ActualFiniteTorus.coordinate F ζ hζ q a)
          (KPTameCompact.unitInclusion F q u)) *
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u) := by
  have hb : inBorel F ζ hζ q S P (conjugateUnitBorel F ζ hζ q S P hP a u) =
      S.borel.torus (conjugateUnitHL F ζ hζ q S P hP a u).val := Subtype.ext rfl
  simp only [retractL, hb, S.borel.retract_torus]
  rfl

theorem inner_chart (a : actualTorus F ζ hζ q) (u : (KPTameCompact.O F q)ˣ) :
    (a : ActualCover F ζ hζ q) * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
      KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u)⁻¹ =
    (conjugateUnitBorel F ζ hζ q S P hP a u : ActualCover F ζ hζ q) *
      ((a : ActualCover F ζ hζ q) * KPPGLLocalCover.W F ζ hζ (Sum.inr q)) := by
  rw [mul_assoc, KPCorrectedBruhatLifts.quotient_weyl_diagonal, inv_inv,
    conjugateUnitBorel_word]
  group

theorem concrete_outer_chart (e : actualTorus F ζ hζ q) (u : (KPTameCompact.O F q)ˣ)
    (x : LocalField F q) :
    ((e : ActualCover F ζ hζ q) * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
      KPPGLLocalCover.N F ζ hζ (Sum.inr q) (x / (KPTameCompact.unitInclusion F q u : LocalField F q))) *
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u)⁻¹ =
      (conjugateUnitBorel F ζ hζ q S P hP e u : ActualCover F ζ hζ q) *
        ((e : ActualCover F ζ hζ q) * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
          KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) := by
  rw [conjugateUnitBorel_word]
  exact outer_chart F ζ hζ q e _ x

theorem concrete_chi_ratio
    (hnorm : ∀ (h : HL F ζ hζ q S P) (e : rootsOfUnity 3 F)
      (u : (KPTameCompact.O F q)ˣ) (y : (LocalField F q)ˣ),
      (h.val : ActualCover F ζ hζ q) =
        KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e *
          KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u) *
          KPPGLLocalCover.A F ζ hζ (Sum.inr q) (y ^ 3) →
      (P.ωL h : ℂ) = (ordinaryIota F ζ hζ e : ℂ) * normPower (LocalField F q) (y ^ 3) (1 / 6))
    (π : (LocalField F q)ˣ) (f' : DiagonalValuations) (i : Fin 3)
    (u : (KPTameCompact.O F q)ˣ) :
    chi F ζ hζ q S P hP .minus
        (conjugateUnitBorel F ζ hζ q S P hP (diagonalTorus F ζ hζ q π f') u) /
      chi F ζ hζ q S P hP .plus
        (conjugateUnitBorel F ζ hζ q S P hP
          (ActualFiniteTorus.torusLift F ζ hζ q (π ^ i.val)) u) =
      (ordinaryIota F ζ hζ
        (KPHilbert.B3 F ζ hζ (Sum.inr q) π (KPTameCompact.unitInclusion F q u)) : ℂ) ^
          (f'.1 - f'.2 - (i.val : ℤ)) := by
  rw [literal_chi_ratio F ζ hζ q S P hP hnorm _ _ _ _ u
    (conjugateUnitBorel_retract F ζ hζ q S P hP _ u)
    (conjugateUnitBorel_retract F ζ hζ q S P hP _ u), diagonalTorus_coordinate]
  have he : ActualFiniteTorus.coordinate F ζ hζ q
      (ActualFiniteTorus.torusLift F ζ hζ q (π ^ i.val)) = π ^ i.val :=
    ((ActualFiniteTorus.actual_torus_normal_form F ζ hζ q).2.2.2.2.2.2 1 _ _
      (by simp [ActualFiniteTorus.torusLift, ActualFiniteTorus.normalWord])).1
  rw [he]
  let B : (LocalField F q)ˣ →* rootsOfUnity 3 F :=
    { toFun := fun v => KPHilbert.B3 F ζ hζ (Sum.inr q) v (KPTameCompact.unitInclusion F q u)
      map_one' := KubotaDefectSymbolAlgebra.one_left _ _ _ (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1 _
      map_mul' := fun x y => (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1 x y _ }
  change (ordinaryIota F ζ hζ (B (π ^ (f'.1 - f'.2)) / B (π ^ i.val)) : ℂ) = _
  rw [map_zpow, map_pow, ← zpow_natCast, div_eq_mul_inv, ← zpow_sub, map_zpow,
    Units.val_zpow_eq_zpow_val]
  rfl

end DedekindZetaZeroFree.KPTameLowShellConcreteCharts

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Tame.ConductorOneSupportLabels
section






section
noncomputable section
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.KPTameConductorOneBruhat.StandardIntegral
open scoped NumberField Classical Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel

theorem conductor_matrix_constraints {K : Type*} [Field K]
    (b a p₁ p₂ : Kˣ) (k : GL (Fin 2) K) (z v x : K)
    (hk11 : k 1 1 ≠ 0)
    (h : Matrix.ProjGenLinGroup.mk
      (KubotaRankTwo.w K * KubotaRankTwo.n K v * KubotaRankTwo.d K a 1 *
        KPStandardLocalRootLifts.weylSwap K * KubotaRankTwo.n K x) =
      Matrix.ProjGenLinGroup.mk
        (KubotaRankTwo.d K b 1 * KubotaRankTwo.n K z *
          KubotaRankTwo.d K p₁ p₂ * k * KPStandardLocalRootLifts.weylSwap K)) :
    ∃ c : Kˣ, v ≠ 0 ∧
      v * (c : K) = (p₂ : K) * k 1 1 ∧
      (v * x + (a : K)) * (c : K) = (p₂ : K) * k 1 0 ∧
      a * c ^ 2 = b * p₁ * p₂ * Matrix.GeneralLinearGroup.det k := by
  obtain ⟨c, hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
  have h10 := congrArg (fun g : GL (Fin 2) K => g 1 0) hc
  have h11 := congrArg (fun g : GL (Fin 2) K => g 1 1) hc
  simp [Matrix.mul_apply, Fin.sum_univ_two, KubotaRankTwo.w,
    KubotaRankTwo.n, KubotaRankTwo.d, KPStandardLocalRootLifts.weylSwap,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, Matrix.diagonal_apply,
    Matrix.vecMul, dotProduct] at h10 h11
  have hv : v ≠ 0 := by
    intro hv
    rw [hv, zero_mul] at h10
    exact mul_ne_zero p₂.ne_zero hk11 h10.symm
  refine ⟨c, hv, h10, h11, ?_⟩
  have hd := congrArg Matrix.GeneralLinearGroup.det hc
  have detd (r s : Kˣ) : Matrix.GeneralLinearGroup.det (KubotaRankTwo.d K r s) = r * s := by
    apply Units.ext
    simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have detn (t : K) : Matrix.GeneralLinearGroup.det (KubotaRankTwo.n K t) = 1 := by
    apply Units.ext
    simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have detw : Matrix.GeneralLinearGroup.det (KubotaRankTwo.w K) = 1 := by
    apply Units.ext
    simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, KubotaRankTwo.w]
  have dets : Matrix.GeneralLinearGroup.det (KPStandardLocalRootLifts.weylSwap K) = -1 := by
    apply Units.ext
    simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, KPStandardLocalRootLifts.weylSwap]
  simp only [map_mul, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin,
    detw, detn, detd, dets, one_mul, mul_one] at hd
  have he : -(a * c ^ 2) = -(b * p₁ * p₂ * Matrix.GeneralLinearGroup.det k) := by
    simpa [mul_assoc] using hd
  exact neg_injective he

private theorem conductor_matrix_valuation_label {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (b a p₁ p₂ : Kˣ) (k : GL (Fin 2) K) (z v x : K)
    (hk11 : valuation K (k 1 1) = 1) (hk10 : valuation K (k 1 0) ≤ 1)
    (hdet : valuation K (Matrix.GeneralLinearGroup.det k : K) = 1)
    (hx : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K x) =
      WithZero.exp (1 : ℤ))
    (hb : (KPCubicExpansion.valuationExponent K b : ZMod 3) = 0)
    (h : Matrix.ProjGenLinGroup.mk
      (KubotaRankTwo.w K * KubotaRankTwo.n K v * KubotaRankTwo.d K a 1 *
        KPStandardLocalRootLifts.weylSwap K * KubotaRankTwo.n K x) =
      Matrix.ProjGenLinGroup.mk
        (KubotaRankTwo.d K b 1 * KubotaRankTwo.n K z *
          KubotaRankTwo.d K p₁ p₂ * k * KPStandardLocalRootLifts.weylSwap K)) :
    ((KPCubicExpansion.valuationExponent K p₁ - KPCubicExpansion.valuationExponent K p₂ +
      KPCubicExpansion.valuationExponent K a + 2 : ℤ) : ZMod 3) = 0 := by
  have hk0 : k 1 1 ≠ 0 := by
    intro hh
    simp [hh] at hk11
  obtain ⟨c, hv, h10, h11, hd⟩ := conductor_matrix_constraints b a p₁ p₂ k z v x hk0 h
  let V : Kˣ := Units.mk0 v hv
  let R : K := k 1 0 / k 1 1
  have hr : valuation K R ≤ 1 := by
    simpa [R, map_div₀, hk11] using hk10
  have hxlt : 1 < valuation K x := by
    apply (map_lt_map_iff (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)).mp
    rw [map_one, hx, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have he : (a : K) / v = R - x := by
    apply (div_eq_iff hv).mpr
    apply mul_right_cancel₀ c.ne_zero
    calc
      (a : K) * (c : K) = (p₂ : K) * k 1 0 - v * x * (c : K) := by linear_combination h11
      _ = (R - x) * v * (c : K) := by
        rw [sub_mul, sub_mul, mul_assoc R v (c : K), h10]
        dsimp [R]
        field_simp
  have hev : valuation K (a / V : Kˣ) = valuation K x := by
    rw [Units.val_div_eq_div_val]
    change valuation K ((a : K) / v) = _
    rw [he, (valuation K).map_sub_eq_of_lt_right (hr.trans_lt hxlt)]
  have hVa : KPCubicExpansion.valuationExponent K (a / V) = -1 := by
    simp only [KPCubicExpansion.valuationExponent, hev, hx, WithZero.log_exp]
  have hVi : KPCubicExpansion.valuationExponent K V = KPCubicExpansion.valuationExponent K a + 1 := by
    have hh := hVa
    rw [div_eq_mul_inv, KPCubicExpansion.valuationExponent_mul,
      ← zpow_neg_one, KPCubicExpansion.valuationExponent_zpow] at hh
    omega
  have hVc : KPCubicExpansion.valuationExponent K V + KPCubicExpansion.valuationExponent K c =
      KPCubicExpansion.valuationExponent K p₂ := by
    let U : Kˣ := Units.mk0 (k 1 1) hk0
    have hU : KPCubicExpansion.valuationExponent K U = 0 := by
      simp [KPCubicExpansion.valuationExponent, U, hk11]
    have hh : V * c = p₂ * U := Units.ext h10
    have hh' := congrArg (KPCubicExpansion.valuationExponent K) hh
    simpa only [KPCubicExpansion.valuationExponent_mul, hU, add_zero] using hh'
  have hD : KPCubicExpansion.valuationExponent K (Matrix.GeneralLinearGroup.det k) = 0 := by
    unfold KPCubicExpansion.valuationExponent
    rw [hdet, map_one, WithZero.log_one, neg_zero]
  have hd' := congrArg (KPCubicExpansion.valuationExponent K) hd
  simp only [KPCubicExpansion.valuationExponent_mul, ← zpow_natCast c 2,
    KPCubicExpansion.valuationExponent_zpow, hD, add_zero] at hd'
  have hi : KPCubicExpansion.valuationExponent K p₁ - KPCubicExpansion.valuationExponent K p₂ +
      KPCubicExpansion.valuationExponent K a + 2 = -KPCubicExpansion.valuationExponent K b := by
    omega
  rw [hi, Int.cast_neg, hb]
  exact neg_zero
local instance (F : Type) [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F)) :
    ValuativeRel (KPLocalCube.LocalField F q) := ClassFieldTheory.finitePlaceCompletionValuativeRel F q
local instance (F : Type) [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F)) :
    IsNonarchimedeanLocalField (KPLocalCube.LocalField F q) :=
  ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F q

theorem conductor_congruence_matrix_label
    (F : Type) [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F))
    (π b : (KPLocalCube.LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (KPLocalCube.LocalField F q)
      (valuation (KPLocalCube.LocalField F q) (π : KPLocalCube.LocalField F q)) =
        WithZero.exp (-1 : ℤ))
    (m : ℕ) (hm : 0 < m) (k : KPLocalCube.Gamma F q m)
    (i : ℕ) (r s : ℤ) (z v x : KPLocalCube.LocalField F q)
    (hx : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (KPLocalCube.LocalField F q)
      (valuation (KPLocalCube.LocalField F q) x) = WithZero.exp (1 : ℤ))
    (hb : (KPCubicExpansion.valuationExponent (KPLocalCube.LocalField F q) b : ZMod 3) = 0)
    (h : Matrix.ProjGenLinGroup.mk
      (KubotaRankTwo.w (KPLocalCube.LocalField F q) * KubotaRankTwo.n (KPLocalCube.LocalField F q) v *
        KubotaRankTwo.d (KPLocalCube.LocalField F q) (π ^ i) 1 *
          KPStandardLocalRootLifts.weylSwap (KPLocalCube.LocalField F q) *
            KubotaRankTwo.n (KPLocalCube.LocalField F q) x) =
      Matrix.ProjGenLinGroup.mk
        (KubotaRankTwo.d (KPLocalCube.LocalField F q) b 1 *
          KubotaRankTwo.n (KPLocalCube.LocalField F q) z *
          KubotaRankTwo.d (KPLocalCube.LocalField F q) (π ^ r) (π ^ s) * k.val *
            KPStandardLocalRootLifts.weylSwap (KPLocalCube.LocalField F q))) :
    ((r - s + i + 2 : ℤ) : ZMod 3) = 0 := by
  have hdet : valuation (KPLocalCube.LocalField F q)
      (Matrix.GeneralLinearGroup.det k.val : KPLocalCube.LocalField F q) = 1 := by
    obtain ⟨k₀, hk₀, he₀⟩ := k.property
    have hd := (Valuation.integer.integers (valuation (KPLocalCube.LocalField F q))).valuation_unit
      (Matrix.GeneralLinearGroup.det k₀)
    rw [← he₀]
    change valuation (KPLocalCube.LocalField F q)
      ((Matrix.GeneralLinearGroup.det ((Matrix.GeneralLinearGroup.map
        (KPLocalCube.LocalIntegers F q).subtype) k₀) : (KPLocalCube.LocalField F q)ˣ) :
          KPLocalCube.LocalField F q) = 1
    rw [Matrix.GeneralLinearGroup.map_det]
    exact hd
  have hk11 : valuation (KPLocalCube.LocalField F q) (k.val 1 1) = 1 := by
    obtain ⟨k₀, hk₀, he₀⟩ := k.property
    have hent := (KPLocalCube.mem_integerCongruence_iff F q m k₀).mp hk₀
    have hdiag : k₀ 1 1 - 1 ∈ KPLocalCube.maximalIdeal F q ^ m := by simpa using hent 1 1
    have hu : IsUnit (k₀ 1 1) := by
      apply IsLocalRing.isUnit_of_mem_nonunits_one_sub_self
      have hmem := Ideal.pow_le_self (Nat.ne_of_gt hm) hdiag
      change 1 - k₀ 1 1 ∈ KPLocalCube.maximalIdeal F q
      simpa only [neg_sub] using (KPLocalCube.maximalIdeal F q).neg_mem hmem
    have hv := (Valuation.integer.integers (valuation (KPLocalCube.LocalField F q))).isUnit_iff_valuation_eq_one.mp hu
    rw [← he₀]
    exact hv
  have hk10 : valuation (KPLocalCube.LocalField F q) (k.val 1 0) ≤ 1 := by
    obtain ⟨k₀, hk₀, he₀⟩ := k.property
    rw [← he₀]
    exact (k₀ 1 0).property
  have hl := conductor_matrix_valuation_label b (π ^ i) (π ^ r) (π ^ s) k.val
    z v x hk11 hk10 hdet hx hb h
  have hp : KPCubicExpansion.valuationExponent (KPLocalCube.LocalField F q) π = 1 := by
    simp [KPCubicExpansion.valuationExponent, hπ, WithZero.log_exp]
  simpa only [KPCubicExpansion.valuationExponent_zpow, ← zpow_natCast π i, hp, mul_one] using hl

open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPTameJacquetBruhatTests.Raw

 def conductorModVal (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Kˣ →* Multiplicative (ZMod 3) where
  toFun y := Multiplicative.ofAdd (KPCubicExpansion.valuationExponent K y : ZMod 3)
  map_one' := by simp [KPCubicExpansion.valuationExponent]
  map_mul' y z := by
    change (KPCubicExpansion.valuationExponent K (y*z) : ZMod 3) =
      (KPCubicExpansion.valuationExponent K y : ZMod 3) + (KPCubicExpansion.valuationExponent K z : ZMod 3)
    rw [KPCubicExpansion.valuationExponent_mul, Int.cast_add]

private theorem conductor_borel_label
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P) (b : BL F ζ hζ q S P) :
    (KPCubicExpansion.valuationExponent (LocalField F q)
      (S.borel.coordinate (retractL F ζ hζ q S P b)) : ZMod 3) = 0 := by
  let K := LocalField F q
  have hc : CubicCharacters.cubes Kˣ ≤ (conductorModVal K).ker := by
    rintro y ⟨z, rfl⟩
    change (KPCubicExpansion.valuationExponent K (z ^ 3) : ZMod 3) = 0
    rw [← zpow_natCast z 3, KPCubicExpansion.valuationExponent_zpow, Int.cast_mul]
    change (3 : ZMod 3) * _ = 0
    rw [show (3 : ZMod 3) = 0 from rfl, zero_mul]
  let φ := QuotientGroup.lift (CubicCharacters.cubes Kˣ) (conductorModVal K) hc
  have hL : KPTameValuationCoordinates.unitCubeClasses K ≤ φ.ker := by
    apply Subgroup.map_le_iff_le_comap.mpr
    apply sup_le
    · rintro y ⟨u, rfl⟩
      change (KPCubicExpansion.valuationExponent K (KPRamifiedBeta.unitsInclusion K u) : ZMod 3) = 0
      rw [show KPRamifiedBeta.unitsInclusion K u = Units.map (valuation K).integer.subtype.toMonoidHom u from rfl,
        KPCubicExpansion.valuationExponent_unit]
      rfl
    · intro y hy
      change φ (QuotientGroup.mk' (CubicCharacters.cubes Kˣ) y) = 1
      exact hc hy
  have hmem : QuotientGroup.mk' (CubicCharacters.cubes Kˣ)
      (S.borel.coordinate (retractL F ζ hζ q S P b)) ∈ KPTameValuationCoordinates.unitCubeClasses K := by
    change QuotientGroup.mk (S.borel.coordinate (retractL F ζ hζ q S P b)) ∈ _
    rw [← S.cube_class, ← hP]
    exact ⟨S.heisenberg.π (retractL F ζ hζ q S P b),
      (retractL F ζ hζ q S P b).property, rfl⟩
  exact hL hmem

private theorem conductor_one_valuation
    (F : Type) [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F))
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (x : LocalField F q)
    (hx : x ∈ expandingBall F q π 1 ∧ x ∉ (valuation (LocalField F q)).integer) :
    IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) x) = WithZero.exp (1 : ℤ) := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
  have hxl : 1 < valuation (LocalField F q) x := lt_of_not_ge hx.2
  have hx0 : valuation (LocalField F q) x ≠ 0 := ne_of_gt (zero_lt_one.trans hxl)
  have hn : e (valuation (LocalField F q) x) ≠ 0 := by simpa [e] using hx0
  obtain ⟨o, ho⟩ := hx.1
  have hxu : e (valuation (LocalField F q) x) ≤ WithZero.exp (1 : ℤ) := by
    rw [ho]
    simp only [pow_one, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
    have hep : e (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ) := hπ
    rw [hep]
    rw [← WithZero.exp_neg]
    have ho : e (valuation (LocalField F q) o) ≤ 1 := by
      have hh := e.toOrderIso.monotone (show valuation (LocalField F q) (o : LocalField F q) ≤ 1 from o.property)
      change e (valuation (LocalField F q) o) ≤ e 1 at hh
      simpa only [map_one] using hh
    simpa using mul_le_mul_left ho (WithZero.exp (1 : ℤ))
  have hlogu : WithZero.log (e (valuation (LocalField F q) x)) ≤ 1 :=
    (WithZero.log_le_iff_le_exp hn).mpr hxu
  have hlogl : 0 < WithZero.log (e (valuation (LocalField F q) x)) := by
    apply (WithZero.lt_log_iff_exp_lt hn).mpr
    simpa only [WithZero.exp_zero, map_one] using e.strictMono hxl
  have hl : WithZero.log (e (valuation (LocalField F q) x)) = 1 := by omega
  rw [← WithZero.exp_log hn, hl]

theorem conductor_actual_factorization_label
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (m : ℕ) (hm : 0 < m) (i : Fin 3) (r s : ℤ)
    (b : BL F ζ hζ q S P) (k : KPLocalCube.Gamma F q m) (v x : LocalField F q)
    (hx : x ∈ expandingBall F q π 1 ∧ x ∉ (valuation (LocalField F q)).integer)
    (hg : S.borel.liftedW * KPPGLLocalCover.N F ζ hζ (Sum.inr q) v *
      (KPPGLLocalCover.A F ζ hζ (Sum.inr q) (π ^ i.val) *
        KPPGLLocalCover.W F ζ hζ (Sum.inr q) * KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) =
      b.val * KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
        (KPLocalCover.sectionMap F ζ hζ (Sum.inr q) (KubotaRankTwo.d (LocalField F q) (π ^ r) (π ^ s))) *
        KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
          (KPLocalCover.sectionMap F ζ hζ (Sum.inr q) k.val) * KPPGLLocalCover.W F ζ hζ (Sum.inr q)) :
    ((r - s + (i.val : ℤ) + 2 : ℤ) : ZMod 3) = 0 := by
  obtain ⟨t, ht⟩ := S.borel.borel_decomposition (inBorel F ζ hζ q S P b)
  have pb : S.borel.projection b.val = Matrix.ProjGenLinGroup.mk
      (KubotaRankTwo.d (LocalField F q) (S.borel.coordinate (retractL F ζ hζ q S P b)) 1 *
        KubotaRankTwo.n (LocalField F q) t.toAdd) := by
    have he : (inBorel F ζ hζ q S P b).val =
        (S.borel.torus (S.borel.retract (inBorel F ζ hζ q S P b)) : ActualCover F ζ hζ q) *
          (S.borel.upperRoot t : ActualCover F ζ hζ q) := congrArg Subtype.val ht
    change S.borel.projection ((inBorel F ζ hζ q S P b).val) = _
    rw [he, map_mul, S.borel.torus_projection, S.borel.upperRoot_projection, map_mul]
    rfl
  have pw : S.borel.projection (KPPGLLocalCover.W F ζ hζ (Sum.inr q)) =
      Matrix.ProjGenLinGroup.mk (KPStandardLocalRootLifts.weylSwap (LocalField F q)) :=
    (S.openCell P).projection_eq _
  have pn (z : LocalField F q) : S.borel.projection (KPPGLLocalCover.N F ζ hζ (Sum.inr q) z) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n (LocalField F q) z) := (S.openCell P).projection_eq _
  have pe : S.borel.projection (KPPGLLocalCover.A F ζ hζ (Sum.inr q) (π ^ i.val)) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d (LocalField F q) (π ^ i.val) 1) :=
    (S.openCell P).projection_eq _
  have pk (g : GL (Fin 2) (LocalField F q)) : S.borel.projection
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (KPLocalCover.sectionMap F ζ hζ (Sum.inr q) g)) =
      Matrix.ProjGenLinGroup.mk g := (S.openCell P).projection_eq _
  have pkw : S.borel.projection S.borel.liftedW = Matrix.ProjGenLinGroup.mk (KubotaRankTwo.w (LocalField F q)) := by
    rw [(S.openCell P).weyl_eq, KPRankOneOpenCellKernel.signedWeyl,
      (S.openCell P).projection_eq, KPRankOneOpenCellKernel.signedWeyl_matrix]
  have hp := congrArg S.borel.projection hg
  simp only [map_mul, pb, pw, pn, pe, pk, pkw] at hp
  apply conductor_congruence_matrix_label F q π (S.borel.coordinate (retractL F ζ hζ q S P b))
    hπ m hm k i.val r s t.toAdd v x (conductor_one_valuation F q π hπ x hx)
      (conductor_borel_label F ζ hζ q S P hP b)
  simpa only [map_mul, mul_assoc] using hp

end DedekindZetaZeroFree.KPTameConductorOneBruhat.StandardIntegral

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.KPTameConductorOneBruhat.StandardIntegral

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneOppositeZero KPRankOneForwardTestVector
open KPTameJacquetTestDuality KPTameValuationCoordinates KPTameTransposeKernelUnfoldingRaw

private theorem deform_coordinate {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
    {T : LocalHeisenbergData H D}
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (ε : Sign) (s : ℂ) (f : sectionSpace A P ε 0) (g : G) :
    (((compactTrivialization A P I ε s)
      ((compactTrivialization A P I ε 0).symm f)).val g).val 1 =
    normPower K (A.coordinate (A.retract (I.borelPart g))) s * (f.val g).val 1 := by
  have hf := congrArg (fun v : sectionSpace A P ε 0 => (v.val g).val 1)
    ((compactTrivialization A P I ε 0).apply_symm_apply f)
  change (inducingAction A P ε s (I.borelPart g)
    (f.val (I.compactPart g))).val 1 = _
  change (inducingAction A P ε 0 (I.borelPart g)
    (f.val (I.compactPart g))).val 1 = (f.val g).val 1 at hf
  rw [← hf]
  simp [inducingAction, inducingScalar, normPower]
  ring

theorem offlabel_standard_zero
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P)
    (coordinates : ∀ ε : Sign,
      sectionSpace S.borel P ε 0 ≃ₗ[ℂ] scalarSections F ζ hζ q S P hP ε)
    (hcoordinates : ∀ ε f g, (coordinates ε f).val g = (f.val g).val 1)
    (μ : Measure (LocalField F q))
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (i : Fin 3) (f' : DiagonalValuations)
    (hl : ((f'.1 - f'.2 + (i.val : ℤ) + 2 : ℤ) : ZMod 3) ≠ 0)
    (m : ℕ) (hm : 0 < m) (f : scalarSections F ζ hζ q S P hP .minus)
    (hf : IsMinusTest F ζ hζ q S P hP (diagonalLift F ζ hζ q π f') m f)
    (s : ℂ) (x : LocalField F q) (hx : x ∈ conductorOneShell F q π) :
    standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ .minus s
      ((compactTrivialization S.borel P S.iwasawa .minus 0).symm
        ((coordinates .minus).symm f))
      (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) 1 = 0 := by
  apply integral_eq_zero_of_ae
  apply Filter.Eventually.of_forall
  intro v
  change (((compactTrivialization S.borel P S.iwasawa .minus (sourceParameter .minus s))
    ((compactTrivialization S.borel P S.iwasawa .minus 0).symm
      ((coordinates .minus).symm f))).val
    (S.borel.liftedW * (S.borel.upperRoot (Multiplicative.ofAdd v) : ActualCover F ζ hζ q) *
      (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) x))).val 1 = 0
  rw [deform_coordinate, ← hcoordinates, LinearEquiv.apply_symm_apply]
  suffices hz : f.val (S.borel.liftedW *
      (S.borel.upperRoot (Multiplicative.ofAdd v) : ActualCover F ζ hζ q) *
      (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) x)) = 0 by rw [hz, mul_zero]
  by_contra hn
  have hsup := hf.2.1 (show _ ∈ Function.support f.val from hn)
  obtain ⟨b, k, hk, hg⟩ := hsup
  obtain ⟨k₀, rfl⟩ := hk
  apply hl
  apply conductor_actual_factorization_label F ζ hζ q S P hP π hπ m hm i f'.1 f'.2 b k₀ v x hx
  simpa only [(S.openCell P).upper_eq, KPRankOneOpenCellKernel.nLift,
    eta, diagonalLift] using hg

end DedekindZetaZeroFree.KPTameConductorOneBruhat.StandardIntegral

end

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.Cubic.TameNormalizedCharacterExtension
section






noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeLiteral

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPTameJacquetTestDuality

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)

def RawNormalizedExtension : Prop :=
  ∀ (h : HL F ζ hζ q S P) (e : rootsOfUnity 3 F)
    (u : (KPTameCompact.O F q)ˣ) (y : (LocalField F q)ˣ),
    (h.val : ActualCover F ζ hζ q) =
      KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e *
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u) *
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) (y ^ 3) →
    (P.ωL h : ℂ) = (ordinaryIota F ζ hζ e : ℂ) *
      normPower (LocalField F q) (y ^ 3) (1 / 6)

end DedekindZetaZeroFree.KPTameTransposeLiteral

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Tame.LowShellCubicUnitEigencharacters
section









noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeLowShellSupport

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneOppositeZero KPRankOneForwardTestVector
open KPTameJacquetTestDuality KPTameValuationCoordinates KPTameTransposeKernelUnfoldingRaw

set_option backward.isDefEq.respectTransparency false in

theorem minusTest_unit_eigen_of_chart_normalization
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P)
    (a t : ActualCover F ζ hζ q) (m : ℕ)
    (hnormalW : ∀ k ∈ splitCongruenceSet F ζ hζ q m,
      (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹ * k *
        KPPGLLocalCover.W F ζ hζ (Sum.inr q) ∈ splitCongruenceSet F ζ hζ q m)
    (hnormalT : ∀ k, k ∈ splitCongruenceSet F ζ hζ q m ↔
      t⁻¹ * k * t ∈ splitCongruenceSet F ζ hζ q m)
    (b : BL F ζ hζ q S P)
    (hb : a * KPPGLLocalCover.W F ζ hζ (Sum.inr q) * t =
      b * (a * KPPGLLocalCover.W F ζ hζ (Sum.inr q)))
    (f : scalarSections F ζ hζ q S P hP .minus)
    (hf : IsMinusTest F ζ hζ q S P hP a m f) :
    ∀ x, f.val (x * t) = chi F ζ hζ q S P hP .minus b * f.val x := by
  let w := KPPGLLocalCover.W F ζ hζ (Sum.inr q)
  have hfixed (k) (hk : k ∈ splitCongruenceSet F ζ hζ q m) (x) :
      f.val (x * k) = f.val x :=
    congrArg (fun v : scalarSections F ζ hζ q S P hP .minus => v.val x) (hf.1 k hk)
  have hinSupport (x) (hx : x ∈ testSupport F ζ hζ q S P a m) :
      f.val (x * t) = chi F ζ hζ q S P hP .minus b * f.val x := by
    obtain ⟨c, k, hk, rfl⟩ := hx
    let k' := w⁻¹ * k * w
    have hk' : k' ∈ splitCongruenceSet F ζ hζ q m := hnormalW k hk
    have he : (c : ActualCover F ζ hζ q) * a * k * w = c * (a * w) * k' := by dsimp [k']; group
    change f.val ((c : ActualCover F ζ hζ q) * a * k * w * t) = _
    rw [he]
    have he' : (c : ActualCover F ζ hζ q) * (a * w) * k' * t =
        c * ((a * w) * t) * (t⁻¹ * k' * t) := by group
    rw [he', hfixed _ ((hnormalT k').mp hk'), hb, f.property.1,
      f.property.1, hfixed k' hk', f.property.1]
    ring
  intro x
  by_cases hx : x ∈ testSupport F ζ hζ q S P a m
  · exact hinSupport x hx
  · have hx0 : f.val x = 0 := by by_contra h; exact hx (hf.2.1 h)
    rw [hx0, mul_zero]
    by_contra hxt
    obtain ⟨c, k, hk, he⟩ := hf.2.1 hxt
    let k' := w⁻¹ * k * w
    have hk' : k' ∈ splitCongruenceSet F ζ hζ q m := hnormalW k hk
    have he' : x * t = c * (a * w) * k' := by rw [he]; dsimp [k', w]; group
    have hb' : (a * w) * t⁻¹ = (b⁻¹ : BL F ζ hζ q S P) * (a * w) := by
      change (a * w) * t⁻¹ = (b : ActualCover F ζ hζ q)⁻¹ * (a * w)
      apply (mul_left_cancel (a := (b : ActualCover F ζ hζ q)))
      calc
        _ = ((b : ActualCover F ζ hζ q) * (a * w)) * t⁻¹ := by group
        _ = a * w := by rw [← hb]; dsimp [w]; group
        _ = _ := by group
    let k'' := t * k' * t⁻¹
    have hk'' : k'' ∈ splitCongruenceSet F ζ hζ q m := by
      apply (hnormalT k'').mpr
      convert hk' using 1 <;> dsimp [k''] <;> group
    have hWeq : w⁻¹ = w := inv_eq_of_mul_eq_one_right (by
      simpa only [pow_two] using KPPGLLocalCover.W_sq F ζ hζ (Sum.inr q))
    have hWk : w * k'' * w⁻¹ ∈ splitCongruenceSet F ζ hζ q m := by
      have h := hnormalW k'' hk''
      change w⁻¹ * k'' * w ∈ _ at h
      simpa only [hWeq] using h
    apply hx
    refine ⟨c * b⁻¹, w * k'' * w⁻¹, hWk, ?_⟩
    calc
      x = (x * t) * t⁻¹ := by group
      _ = ((c : ActualCover F ζ hζ q) * (a * w) * k') * t⁻¹ := by rw [he']
      _ = (c : ActualCover F ζ hζ q) * ((a * w) * t⁻¹) * k'' := by dsimp [k'']; group
      _ = _ := by rw [hb']; simp only [Subgroup.coe_mul, Subgroup.coe_inv]; dsimp [w]; group

set_option backward.isDefEq.respectTransparency false in
theorem compact_normalizes_splitCongruenceSet
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F q m)
    (g : KPTameCompact.K0 F q) :
    ∀ k, k ∈ splitCongruenceSet F ζ hζ q m ↔
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
        (KPGoodCompactSplitting.kStar F ζ hζ q ht g))⁻¹ * k *
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
        (KPGoodCompactSplitting.kStar F ζ hζ q ht g) ∈ splitCongruenceSet F ζ hζ q m := by
  let C := (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)).comp
    (KPGoodCompactSplitting.kStar F ζ hζ q ht)
  have hf (g : KPTameCompact.K0 F q) (k)
      (hk : k ∈ splitCongruenceSet F ζ hζ q m) :
      (C g)⁻¹ * k * C g ∈ splitCongruenceSet F ζ hζ q m := by
    obtain ⟨⟨kg, hkg⟩, rfl⟩ := hk
    obtain ⟨kg0, hkg0, he⟩ := hkg
    have hkg : kg ∈ KPLocalCube.Gamma F q m := ⟨_, hkg0, he⟩
    letI : (KPLocalCube.integerCongruence F q m).Normal := by
      unfold KPLocalCube.integerCongruence; infer_instance
    have hc : g⁻¹ * kg0 * g ∈ KPLocalCube.integerCongruence F q m := by
      simpa only [inv_inv] using
        (inferInstance : (KPLocalCube.integerCongruence F q m).Normal).conj_mem kg0 hkg0 g⁻¹
    have hc' : KPTameCompact.inclusion F q (g⁻¹ * kg0 * g) ∈ KPLocalCube.Gamma F q m :=
      ⟨_, hc, rfl⟩
    refine ⟨⟨_, hc'⟩, ?_⟩
    change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPLocalCover.sectionMap F ζ hζ (Sum.inr q) _) = _
    rw [← KPGoodCompactSplitting.kStar_eq_section_on_Gamma F ζ hζ q ht m hm _ hc']
    have he' : KPLocalCover.sectionMap F ζ hζ (Sum.inr q) kg =
        KPGoodCompactSplitting.kStar F ζ hζ q ht kg0 := by
      rw [← he]
      exact (KPGoodCompactSplitting.kStar_eq_section_on_Gamma F ζ hζ q ht m hm kg0
        (he.symm ▸ hkg)).symm
    change C (g⁻¹ * kg0 * g) = (C g)⁻¹ *
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
        (KPLocalCover.sectionMap F ζ hζ (Sum.inr q) kg) * C g
    rw [he']
    exact C.map_mul _ _ |>.trans (by rw [map_mul, map_inv]; rfl)
  intro k
  change k ∈ _ ↔ (C g)⁻¹ * k * C g ∈ _
  constructor
  · exact hf g k
  · intro hk
    have h := hf g⁻¹ _ hk
    simpa only [map_inv, inv_inv, mul_assoc, mul_inv_cancel, mul_one,
      inv_mul_cancel, one_mul, mul_inv_cancel_left] using h

def unitDilation (F : Type) [Field F] [NumberField F]
    (q : HeightOneSpectrum (𝓞 F)) (u : (KPTameCompact.O F q)ˣ) :
    LocalField F q ≃ₜ+ LocalField F q :=
  { (LinearEquiv.smulOfUnit (R := LocalField F q) (M := LocalField F q)
      (KPTameCompact.unitInclusion F q u)).toAddEquiv with
    continuous_toFun := continuous_const.mul continuous_id
    continuous_invFun := continuous_const.mul continuous_id }

private theorem unitDilation_preimage_lowShell
    (F : Type) [Field F] [NumberField F]
    (q : HeightOneSpectrum (𝓞 F)) (u : (KPTameCompact.O F q)ˣ) :
    unitDilation F q u ⁻¹' lowShell F q = lowShell F q := by
  ext x
  change valuation (LocalField F q)
      ((KPTameCompact.unitInclusion F q u : LocalField F q) * x) ≤ 1 ↔
    valuation (LocalField F q) x ≤ 1
  have hu : valuation (LocalField F q)
      (KPTameCompact.unitInclusion F q u : LocalField F q) = 1 :=
    (Valuation.integer.integers (valuation (LocalField F q))).valuation_unit u
  rw [map_mul, hu, one_mul]

private theorem unitDilation_preservesHaar
    (F : Type) [Field F] [NumberField F]
    (q : HeightOneSpectrum (𝓞 F))
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (u : (KPTameCompact.O F q)ˣ) :
    MeasurePreserving (unitDilation F q u) μ μ := by
  let e := unitDilation F q u
  let : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  have hscalar := Measure.isAddLeftInvariant_eq_smul (μ.map e) μ
  have hmass : (μ.map e) (lowShell F q) = 1 := by
    have hm : Measurable (e : LocalField F q → LocalField F q) := e.continuous.measurable
    rw [Measure.map_apply hm (show MeasurableSet (lowShell F q) from
      (valuation (LocalField F q)).isOpen_integer.measurableSet)]
    change μ (unitDilation F q u ⁻¹' lowShell F q) = 1
    rw [unitDilation_preimage_lowShell]
    exact hμ
  have hone : (μ.map e).addHaarScalarFactor μ = 1 := by
    apply ENNReal.coe_injective
    have heval := hmass
    rw [hscalar, Measure.smul_apply, show μ (lowShell F q) = 1 from hμ] at heval
    simpa only [ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.coe_one] using heval
  refine ⟨e.continuous.measurable, ?_⟩
  rw [hscalar, hone, one_smul]

theorem unitDilation_preservesLowShellHaar
    (F : Type) [Field F] [NumberField F]
    (q : HeightOneSpectrum (𝓞 F))
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (u : (KPTameCompact.O F q)ˣ) :
    MeasurePreserving (unitDilation F q u)
      (μ.restrict (lowShell F q)) (μ.restrict (lowShell F q)) := by
  have h := (unitDilation_preservesHaar F q μ hμ u).restrict_preimage
    (show MeasurableSet (lowShell F q) from
      (valuation (LocalField F q)).isOpen_integer.measurableSet)
  rwa [unitDilation_preimage_lowShell] at h

set_option backward.isDefEq.respectTransparency false in
private theorem actual_compact_normalizers
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F q m) :
    (∀ k ∈ splitCongruenceSet F ζ hζ q m,
      (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹ * k *
        KPPGLLocalCover.W F ζ hζ (Sum.inr q) ∈ splitCongruenceSet F ζ hζ q m) ∧
    ∀ u : (KPTameCompact.O F q)ˣ, ∀ k,
      k ∈ splitCongruenceSet F ζ hζ q m ↔
        (KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u))⁻¹ * k *
          KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u) ∈
            splitCongruenceSet F ζ hζ q m := by
  have hW : KPPGLLocalCover.W F ζ hζ (Sum.inr q) =
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
        (KPGoodCompactSplitting.kStar F ζ hζ q ht
          (KPStandardLocalRootLifts.integralW F q)) := by
    rw [KPPGLLocalCover.W, KPStandardLocalRootLifts.W_eq_compact F ζ hζ q ht]
    rfl
  constructor
  · intro k hk
    rw [hW]
    exact (compact_normalizes_splitCongruenceSet F ζ hζ q ht m hm
      (KPStandardLocalRootLifts.integralW F q) k).mp hk
  · intro u k
    have hA : KPPGLLocalCover.A F ζ hζ (Sum.inr q)
        (KPTameCompact.unitInclusion F q u) =
        KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
          (KPGoodCompactSplitting.kStar F ζ hζ q ht
            (KPStandardLocalRootLifts.integralA F q u)) := by
      rw [KPPGLLocalCover.A, KPStandardLocalRootLifts.A_eq_compact F ζ hζ q ht u]
      rfl
    rw [hA]
    exact compact_normalizes_splitCongruenceSet F ζ hζ q ht m hm
      (KPStandardLocalRootLifts.integralA F q u) k

theorem eventual_actual_compact_normalizers
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3) :
    ∃ M : ℕ, ∀ m ≥ M,
    (∀ k ∈ splitCongruenceSet F ζ hζ q m,
      (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹ * k *
        KPPGLLocalCover.W F ζ hζ (Sum.inr q) ∈ splitCongruenceSet F ζ hζ q m) ∧
    ∀ u : (KPTameCompact.O F q)ˣ, ∀ k,
      k ∈ splitCongruenceSet F ζ hζ q m ↔
        (KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u))⁻¹ * k *
          KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u) ∈
            splitCongruenceSet F ζ hζ q m := by
  obtain ⟨M, hM⟩ := KPTameJacquetBruhatTests.TestConstruction.eventually_matrixChartDepth F q
  exact ⟨M, fun m hm => actual_compact_normalizers F ζ hζ q ht m (hM m hm)⟩

end DedekindZetaZeroFree.KPTameTransposeLowShellSupport

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Tame.CubicUnitConjugationOfBruhatTests
section






noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeKernelUnfoldingRaw.HigherShellCubicUnitConjugation

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneOppositeZero KPRankOneForwardTestVector
open KPTameJacquetTestDuality KPTameValuationCoordinates

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (hP : IsTamePolarization F ζ hζ q S P)
  (coordinates : ∀ ε : Sign,
    sectionSpace S.borel P ε 0 ≃ₗ[ℂ] scalarSections F ζ hζ q S P hP ε)
  (hcoordinates : ∀ ε f g, (coordinates ε f).val g = (f.val g).val 1)

theorem eventually_split_subset_open (U : Set (ActualCover F ζ hζ q))
    (hU : IsOpen U) (h1 : 1 ∈ U) :
    ∃ r : ℕ, ∀ m ≥ r, splitCongruenceSet F ζ hζ q m ⊆ U := by
  obtain ⟨d, hd, hcubes, hbasis, hcharts⟩ := KPLocalCube.deep_principal_units_and_matrix_charts F q
  letI := KPLocalChartTopology.translatedTopology F ζ hζ q d
  have htop : KPRankOneOpenCellKernel.coverTopology F ζ hζ q = KPPGLLocalCover.finiteTopology F ζ hζ q d :=
    KPPGLLocalCover.finiteTopology_independent F ζ hζ q _ d
      (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q) ⟨hd, (hcharts d le_rfl).2.2⟩
  have hUc : @IsOpen _ (KPPGLLocalCover.finiteTopology F ζ hζ q d) U := by rwa [← htop]
  letI : TopologicalSpace (ActualCover F ζ hζ q) := KPPGLLocalCover.finiteTopology F ζ hζ q d
  have hq : Continuous (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)) := by
    exact continuous_quotient_mk'
  have hc := (KPLocalChartTopology.translatedChart_isOpenEmbedding F ζ hζ q d
    ⟨hd, (hcharts d le_rfl).2.2⟩ 1).continuous
  have ho : IsOpen ((KPLocalChartTopology.translatedChart F ζ hζ q d 1) ⁻¹'
      ((KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)) ⁻¹' U)) :=
    (hUc.preimage hq).preimage hc
  obtain ⟨V, hV, he⟩ := isOpen_induced_iff.mp ho
  have hV1 : (1 : KPLocalCube.LocalGL2 F q) ∈ V := by
    have hone : (1 : KPLocalCube.Gamma F q d) ∈
        (KPLocalChartTopology.translatedChart F ζ hζ q d 1) ⁻¹'
          ((KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)) ⁻¹' U) := by
      simpa [KPLocalChartTopology.translatedChart, show KPLocalCover.sectionMap F ζ hζ (Sum.inr q) 1 = 1 from rfl] using h1
    rw [← he] at hone
    exact hone
  obtain ⟨r, hr, hrV⟩ := hbasis.mem_iff.mp (hV.mem_nhds hV1)
  refine ⟨r, ?_⟩
  intro m hm k hk
  obtain ⟨g, rfl⟩ := hk
  have hgd : g.val ∈ KPLocalCube.Gamma F q d := by
    apply Subgroup.map_mono (show KPLocalCube.integerCongruence F q m ≤ KPLocalCube.integerCongruence F q d from ?_) g.property
    intro g hg
    rw [KPLocalCube.mem_integerCongruence_iff] at hg ⊢
    exact fun i j => Ideal.pow_le_pow_right (hr.trans hm) (hg i j)
  have hgr : g.val ∈ KPLocalCube.Gamma F q r := by
    apply Subgroup.map_mono (show KPLocalCube.integerCongruence F q m ≤ KPLocalCube.integerCongruence F q r from ?_) g.property
    intro g hg
    rw [KPLocalCube.mem_integerCongruence_iff] at hg ⊢
    exact fun i j => Ideal.pow_le_pow_right hm (hg i j)
  have hv : (⟨g.val, hgd⟩ : KPLocalCube.Gamma F q d) ∈ Subtype.val ⁻¹' V := hrV hgr
  rw [he] at hv
  simpa [KPLocalChartTopology.translatedChart] using hv
private theorem support_norm_right
    (g : ActualCover F ζ hζ q)
    (k : S.iwasawa.compact.toOpenSubgroup) :
    localAbs (LocalField F q)
      (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart (g * k)))) =
    localAbs (LocalField F q)
      (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart g))) := by
  let b : S.borel.B :=
    (S.iwasawa.borelPart (g * k))⁻¹ * S.iwasawa.borelPart g
  have he : (b : ActualCover F ζ hζ q) =
      (S.iwasawa.compactPart (g * k) : ActualCover F ζ hζ q) *
        (k : ActualCover F ζ hζ q)⁻¹ *
        (S.iwasawa.compactPart g : ActualCover F ζ hζ q)⁻¹ := by
    have h₁ := S.iwasawa.decomposition g
    have h₂ := S.iwasawa.decomposition (g * k)
    dsimp [b]
    conv at h₂ => lhs; lhs; rw [h₁]
    have hh := congrArg (fun z : ActualCover F ζ hζ q =>
      (S.iwasawa.borelPart (g * k) : ActualCover F ζ hζ q)⁻¹ * z *
        (k : ActualCover F ζ hζ q)⁻¹ *
        (S.iwasawa.compactPart g : ActualCover F ζ hζ q)⁻¹) h₂
    simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_right,
      mul_inv_cancel, mul_one] using hh
  have hb : (b : ActualCover F ζ hζ q) ∈ S.iwasawa.compact.toOpenSubgroup := by
    rw [he]
    exact S.iwasawa.compact.toOpenSubgroup.mul_mem
      (S.iwasawa.compact.toOpenSubgroup.mul_mem
        (S.iwasawa.compactPart _).property
        (S.iwasawa.compact.toOpenSubgroup.inv_mem k.property))
      (S.iwasawa.compact.toOpenSubgroup.inv_mem (S.iwasawa.compactPart _).property)
  have hn := S.iwasawa.intersection_norm b hb
  have hprod : S.iwasawa.borelPart (g * k) * b = S.iwasawa.borelPart g := by
    dsimp [b]
    group
  have ha := congrArg (fun c : S.borel.B =>
    localAbs (LocalField F q) (S.borel.coordinate (S.borel.retract c))) hprod
  simpa only [map_mul, localAbs_mul, hn, mul_one] using ha

private theorem support_norm_left
    (c : S.borel.B) (g : ActualCover F ζ hζ q) :
    localAbs (LocalField F q)
      (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart (c * g)))) =
    localAbs (LocalField F q) (S.borel.coordinate (S.borel.retract c)) *
      localAbs (LocalField F q)
        (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart g))) := by
  let b : S.borel.B :=
    (S.iwasawa.borelPart (c * g))⁻¹ * c * S.iwasawa.borelPart g
  have he : (b : ActualCover F ζ hζ q) =
      (S.iwasawa.compactPart (c * g) : ActualCover F ζ hζ q) *
        (S.iwasawa.compactPart g : ActualCover F ζ hζ q)⁻¹ := by
    have h₁ := S.iwasawa.decomposition g
    have h₂ := S.iwasawa.decomposition (c * g)
    dsimp [b]
    conv at h₂ => lhs; rhs; rw [h₁]
    have hh := congrArg (fun z : ActualCover F ζ hζ q =>
      (S.iwasawa.borelPart (c * g) : ActualCover F ζ hζ q)⁻¹ * z *
        (S.iwasawa.compactPart g : ActualCover F ζ hζ q)⁻¹) h₂
    simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_right,
      mul_inv_cancel, mul_one] using hh
  have hb : (b : ActualCover F ζ hζ q) ∈ S.iwasawa.compact.toOpenSubgroup := by
    rw [he]
    exact S.iwasawa.compact.toOpenSubgroup.mul_mem
      (S.iwasawa.compactPart _).property
      (S.iwasawa.compact.toOpenSubgroup.inv_mem (S.iwasawa.compactPart _).property)
  have hn := S.iwasawa.intersection_norm b hb
  have hprod : S.iwasawa.borelPart (c * g) * b = c * S.iwasawa.borelPart g := by
    dsimp [b]
    group
  have ha := congrArg (fun d : S.borel.B =>
    localAbs (LocalField F q) (S.borel.coordinate (S.borel.retract d))) hprod
  simpa only [map_mul, localAbs_mul, hn, mul_one] using ha

private theorem support_vector_value
    (f : scalarSections F ζ hζ q S P hP .minus) (s : ℂ)
    (g : ActualCover F ζ hζ q) :
    (deformedTest F ζ hζ q S P hP coordinates f s).val g =
      normPower (LocalField F q)
        (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart g)))
        (sourceParameter .minus s) •
        ((coordinates .minus).symm f).val g := by
  let f₀ := (coordinates .minus).symm f
  have hc := f₀.property.1 (S.iwasawa.borelPart g)
    (S.iwasawa.compactPart g : ActualCover F ζ hζ q)
  rw [← S.iwasawa.decomposition g] at hc
  change inducingAction S.borel P .minus (sourceParameter .minus s)
    (S.iwasawa.borelPart g)
    (f₀.val (S.iwasawa.compactPart g : ActualCover F ζ hζ q)) = _
  rw [hc]
  change (deltaHalf S.borel (S.iwasawa.borelPart g) *
    normPower (LocalField F q) _ (sourceParameter .minus s)) •
    ((borelAction S.borel P .minus (S.iwasawa.borelPart g)) _) =
    _ • ((deltaHalf S.borel (S.iwasawa.borelPart g) *
      normPower (LocalField F q) _ 0) • _)
  simp only [normPower, zero_mul, Complex.exp_zero, mul_one, smul_smul]
  congr 1
  ring

include hcoordinates in

private theorem support_scalar_value
    (f : scalarSections F ζ hζ q S P hP .minus) (s : ℂ)
    (g : ActualCover F ζ hζ q) :
    ((deformedTest F ζ hζ q S P hP coordinates f s).val g).val 1 =
      normPower (LocalField F q)
        (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart g)))
        (sourceParameter .minus s) * f.val g := by
  rw [support_vector_value]
  change _ * (((coordinates .minus).symm f).val g).val 1 = _
  have hc := hcoordinates .minus ((coordinates .minus).symm f) g
  rw [LinearEquiv.apply_symm_apply] at hc
  rw [← hc]

theorem bruhat_support_norm_right_unit
    (a t : ActualCover F ζ hζ q) (m : ℕ)
    (hnormalW : ∀ k ∈ splitCongruenceSet F ζ hζ q m,
      (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹ * k *
        KPPGLLocalCover.W F ζ hζ (Sum.inr q) ∈ splitCongruenceSet F ζ hζ q m)
    (hnormalT : ∀ k, k ∈ splitCongruenceSet F ζ hζ q m ↔
      t⁻¹ * k * t ∈ splitCongruenceSet F ζ hζ q m)
    (hcompact : splitCongruenceSet F ζ hζ q m ⊆ S.iwasawa.compact.toOpenSubgroup)
    (b : S.borel.B)
    (hb : a * KPPGLLocalCover.W F ζ hζ (Sum.inr q) * t =
      b * (a * KPPGLLocalCover.W F ζ hζ (Sum.inr q)))
    (hbunit : localAbs (LocalField F q) (S.borel.coordinate (S.borel.retract b)) = 1)
    (x : ActualCover F ζ hζ q) (hx : x ∈ testSupport F ζ hζ q S P a m) :
    localAbs (LocalField F q)
      (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart (x * t)))) =
    localAbs (LocalField F q)
      (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart x))) := by
  obtain ⟨d, k, hk, rfl⟩ := hx
  let w := KPPGLLocalCover.W F ζ hζ (Sum.inr q)
  let k' := w⁻¹ * k * w
  have hk' : k' ∈ splitCongruenceSet F ζ hζ q m := hnormalW k hk
  let k'' := t⁻¹ * k' * t
  have hk'' : k'' ∈ splitCongruenceSet F ζ hζ q m := (hnormalT k').mp hk'
  let dk : S.iwasawa.compact.toOpenSubgroup := ⟨k', hcompact hk'⟩
  let dkt : S.iwasawa.compact.toOpenSubgroup := ⟨k'', hcompact hk''⟩
  have he : (d : ActualCover F ζ hζ q) * a * k * w = d * (a * w) * dk := by
    dsimp [dk, k']; group
  have het : ((d : ActualCover F ζ hζ q) * a * k * w) * t =
      (inBorel F ζ hζ q S P d * b : S.borel.B) * (a * w) * dkt := by
    calc
      _ = d * ((a * w) * t) * k'' := by dsimp [k'', k']; group
      _ = _ := by rw [hb]; change (d : ActualCover F ζ hζ q) * ((b : ActualCover F ζ hζ q) * (a * w)) * k'' = ((d : ActualCover F ζ hζ q) * (b : ActualCover F ζ hζ q)) * (a * w) * k''; group
  change localAbs (LocalField F q)
      (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart ((d * a * k * w) * t)))) = _
  rw [het, he, support_norm_right F ζ hζ q S _ dkt,
    support_norm_right F ζ hζ q S _ dk,
    support_norm_left F ζ hζ q S (inBorel F ζ hζ q S P d * b)]
  have hd := support_norm_left F ζ hζ q S (inBorel F ζ hζ q S P d) (a * w)
  change localAbs (LocalField F q) (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart (d * (a * w))))) = _ at hd
  rw [hd]
  simp only [map_mul, localAbs_mul, hbunit, mul_one]

include hcoordinates in

theorem deformedTest_unit_chart_conjugation
    (a t : ActualCover F ζ hζ q) (m : ℕ)
    (hnormalW : ∀ k ∈ splitCongruenceSet F ζ hζ q m,
      (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹ * k *
        KPPGLLocalCover.W F ζ hζ (Sum.inr q) ∈ splitCongruenceSet F ζ hζ q m)
    (hnormalT : ∀ k, k ∈ splitCongruenceSet F ζ hζ q m ↔
      t⁻¹ * k * t ∈ splitCongruenceSet F ζ hζ q m)
    (hcompact : splitCongruenceSet F ζ hζ q m ⊆ S.iwasawa.compact.toOpenSubgroup)
    (b : BL F ζ hζ q S P)
    (hb : a * KPPGLLocalCover.W F ζ hζ (Sum.inr q) * t =
      b * (a * KPPGLLocalCover.W F ζ hζ (Sum.inr q)))
    (hbunit : localAbs (LocalField F q)
      (S.borel.coordinate (S.borel.retract (inBorel F ζ hζ q S P b))) = 1)
    (hbchi : chi F ζ hζ q S P hP .minus b = 1)
    (f : scalarSections F ζ hζ q S P hP .minus)
    (hf : IsMinusTest F ζ hζ q S P hP a m f) (s : ℂ) (x : ActualCover F ζ hζ q) :
    ((deformedTest F ζ hζ q S P hP coordinates f s).val (b * x * t)).val 1 =
      ((deformedTest F ζ hζ q S P hP coordinates f s).val x).val 1 := by
  have hscalar : ∀ x, f.val (x * t) = f.val x := by
    intro x
    simpa only [hbchi, one_mul] using
      KPTameTransposeLowShellSupport.minusTest_unit_eigen_of_chart_normalization
        F ζ hζ q S P hP a t m hnormalW hnormalT b hb f hf x
  have hright : ∀ x,
      ((deformedTest F ζ hζ q S P hP coordinates f s).val (x * t)).val 1 =
        ((deformedTest F ζ hζ q S P hP coordinates f s).val x).val 1 := by
    intro y
    rw [support_scalar_value F ζ hζ q S P hP coordinates hcoordinates,
      support_scalar_value F ζ hζ q S P hP coordinates hcoordinates, hscalar]
    by_cases hy : y ∈ testSupport F ζ hζ q S P a m
    · unfold normPower
      rw [bruhat_support_norm_right_unit F ζ hζ q S P a t m hnormalW hnormalT
        hcompact (inBorel F ζ hζ q S P b) hb hbunit y hy]
    · have hf0 : f.val y = 0 := by by_contra h; exact hy (hf.2.1 h)
      rw [hf0, mul_zero, mul_zero]
  rw [show (b : ActualCover F ζ hζ q) * x * t = b * (x * t) by group]
  rw [support_scalar_value F ζ hζ q S P hP coordinates hcoordinates,
    f.property.1, hbchi, one_mul]
  have hn := support_norm_left F ζ hζ q S (inBorel F ζ hζ q S P b) (x * t)
  change localAbs (LocalField F q)
    (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart (b * (x * t))))) = _ at hn
  unfold normPower
  rw [hn, hbunit, one_mul]
  have hr := hright x
  rw [support_scalar_value F ζ hζ q S P hP coordinates hcoordinates] at hr
  exact hr
namespace CubicUnitConjugationAtoms

theorem cubeLift_mem_HL (c : (LocalField F q)ˣ) :
    (S.borel.cubeLift c : actualTorus F ζ hζ q) ∈ HL F ζ hζ q S P := by
  change S.heisenberg.π (S.borel.cubeLift c) ∈ P.L
  have hc : S.heisenberg.π (S.borel.cubeLift c) = 1 := by
    exact (show (S.borel.cubeLift c : actualTorus F ζ hζ q) ∈
      S.heisenberg.π.ker by
      rw [S.heisenberg.quotient_kernel]
      exact (S.borel.cubeLift c).property)
  rw [hc]
  exact P.L.one_mem

theorem cubeLift_minus_chiH (c : (LocalField F q)ˣ)
    (hc : localAbs (LocalField F q) c = 1) :
    chiH F ζ hζ q S P hP .minus
      ⟨S.borel.cubeLift c, cubeLift_mem_HL F ζ hζ q S P c⟩ = 1 := by
  let h : HL F ζ hζ q S P :=
    ⟨S.borel.cubeLift c, cubeLift_mem_HL F ζ hζ q S P c⟩
  have hw : (weylHL F ζ hζ q S P hP h : actualTorus F ζ hζ q) =
      S.borel.cubeLift c⁻¹ := by
    change S.borel.weyl (S.borel.cubeLift c) = _
    rw [← S.borel.weylCenter_coe]
    exact congrArg Subtype.val (S.borel.weyl_cube c)
  have hh := P.extends_center (weylHL F ζ hζ q S P hP h)
    (hw ▸ (S.borel.cubeLift c⁻¹).property)
  change chiH F ζ hζ q S P hP .minus h = 1
  rw [chiH, hh]
  have he : (⟨(weylHL F ζ hζ q S P hP h : actualTorus F ζ hζ q),
    hw ▸ (S.borel.cubeLift c⁻¹).property⟩ : S.heisenberg.C) =
      S.borel.cubeLift c⁻¹ := Subtype.ext hw
  rw [he, S.borel.exceptional_cube]
  change normPower (LocalField F q) (c⁻¹ ^ 3) (1 / 6) *
    normPower (LocalField F q) (S.borel.coordinate (S.borel.cubeLift c)) (1 / 2) = 1
  rw [S.borel.cube_coordinate]
  let absHom : (LocalField F q)ˣ →* ℝ :=
    { toFun := localAbs (LocalField F q)
      map_one' := localAbs_one _
      map_mul' := localAbs_mul _ }
  have hpow : localAbs (LocalField F q) (c ^ 3) = 1 := by
    change absHom (c ^ 3) = 1
    rw [map_pow]
    change localAbs (LocalField F q) c ^ 3 = 1
    rw [hc, one_pow]
  have hinv : localAbs (LocalField F q) (c⁻¹ ^ 3) = 1 := by
    have hmul := localAbs_mul (LocalField F q) c c⁻¹
    rw [mul_inv_cancel, localAbs_one, hc, one_mul] at hmul
    change absHom (c⁻¹ ^ 3) = 1
    rw [map_pow]
    change localAbs (LocalField F q) c⁻¹ ^ 3 = 1
    rw [← hmul, one_pow]
  have hinv' : localAbs (LocalField F q) (c ^ 3)⁻¹ = 1 := by
    simpa only [inv_pow] using hinv
  simp [normPower, hpow, hinv']

theorem cubic_diagonal_mem_BL (c : (LocalField F q)ˣ) :
    KPPGLLocalCover.A F ζ hζ (Sum.inr q) (c ^ 3) ∈ BL F ζ hζ q S P := by
  refine ⟨S.borel.torus (S.borel.cubeLift c), ?_, ?_⟩
  · change S.borel.retract (S.borel.torus (S.borel.cubeLift c)) ∈ HL F ζ hζ q S P
    rw [S.borel.retract_torus]
    exact cubeLift_mem_HL F ζ hζ q S P c
  · exact (S.torus_full _).trans (S.cube_actual c)

theorem cubic_diagonal_retractL (c : (LocalField F q)ˣ) :
    retractL F ζ hζ q S P
      ⟨KPPGLLocalCover.A F ζ hζ (Sum.inr q) (c ^ 3),
        cubic_diagonal_mem_BL F ζ hζ q S P c⟩ =
      ⟨S.borel.cubeLift c, cubeLift_mem_HL F ζ hζ q S P c⟩ := by
  apply Subtype.ext
  change S.borel.retract (inBorel F ζ hζ q S P _) = _
  rw [show inBorel F ζ hζ q S P
    ⟨KPPGLLocalCover.A F ζ hζ (Sum.inr q) (c ^ 3),
      cubic_diagonal_mem_BL F ζ hζ q S P c⟩ =
      S.borel.torus (S.borel.cubeLift c) from
        Subtype.ext ((S.torus_full _).trans (S.cube_actual c)).symm]
  exact S.borel.retract_torus _

end CubicUnitConjugationAtoms

namespace CubicUnitConjugationAtoms
set_option maxHeartbeats 1000000
theorem diagonalLift_mem_actualTorus (π : (LocalField F q)ˣ) (f' : KPTameValuationCoordinates.DiagonalValuations) :
    diagonalLift F ζ hζ q π f' ∈ actualTorus F ζ hζ q := by
  change ∃ A, Matrix.ProjGenLinGroup.mk A = KPLocalSmoothRepresentation.projection F ζ hζ q (diagonalLift F ζ hζ q π f') ∧ A 1 0 = 0 ∧ A 0 1 = 0
  refine ⟨KubotaRankTwo.d (LocalField F q) (π ^ f'.1) (π ^ f'.2), ?_, ?_, ?_⟩
  · rfl
  all_goals simp [KubotaRankTwo.d]

theorem valuation_eq_one_of_localAbs_one (c : (LocalField F q)ˣ) (hc : localAbs (LocalField F q) c = 1) :
    valuation (LocalField F q) (c : LocalField F q) = 1 := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
  have hcard : (residueCardinality (LocalField F q) : ℝ) ≠ 1 := by
    have h : 1 < Nat.card 𝓀[LocalField F q] := by
      letI := Fintype.ofFinite 𝓀[LocalField F q]
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    exact ne_of_gt (by exact_mod_cast h)
  have he : WithZero.log (e (valuation (LocalField F q) (c : LocalField F q))) = 0 := by
    have hp : 0 < (residueCardinality (LocalField F q) : ℝ) := by exact_mod_cast Nat.card_pos (α := 𝓀[LocalField F q])
    have hh := (Real.rpow_right_inj hp hcard).mp (hc.trans (Real.rpow_zero _).symm)
    exact_mod_cast hh
  apply e.injective
  rw [map_one]
  have hn : e (valuation (LocalField F q) (c : LocalField F q)) ≠ 0 := by
    simp [e, c.ne_zero]
  change e (valuation (LocalField F q) (c : LocalField F q)) = 1
  rw [← WithZero.exp_log hn, he, WithZero.exp_zero]

theorem compact_diagonal_lift (u : (KPTameCompact.O F q)ˣ) (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3) :
    ∃ g : KPTameCompact.K0 F q,
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (KPGoodCompactSplitting.kStar F ζ hζ q ht g) =
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u) := by
  let g := Matrix.GeneralLinearGroup.mk'' !![(u : KPTameCompact.O F q), 0; 0, 1]
    (by simpa [Matrix.det_fin_two] using u.isUnit)
  have hg : (g : Matrix (Fin 2) (Fin 2) (KPTameCompact.O F q)) = !![(u : KPTameCompact.O F q), 0; 0, 1] := rfl
  refine ⟨g, ?_⟩
  rw [KPGoodCompactSplitting.kStar_unit_diagonal F ζ hζ q ht u 1 g (by simpa using hg)]
  congr 1
  apply congrArg (KPLocalCover.sectionMap F ζ hζ (Sum.inr q))
  ext i j
  fin_cases i <;> fin_cases j <;> simp [KPTameCompact.inclusion, KPLocalCube.integerInclusion, Matrix.GeneralLinearGroup.map_apply, hg, KubotaRankTwo.d, KPTameCompact.unitInclusion, KPHilbert.integerUnitInclusion]

theorem compact_cubic_unit_lift (c : (LocalField F q)ˣ) (hc : localAbs (LocalField F q) c = 1)
    (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3) :
    ∃ g : KPTameCompact.K0 F q,
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (KPGoodCompactSplitting.kStar F ζ hζ q ht g) =
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) (c ^ 3) := by
  have hv := valuation_eq_one_of_localAbs_one F q c hc
  let o : KPTameCompact.O F q := ⟨c, hv.le⟩
  have hu : IsUnit o := (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation (LocalField F q)))).mpr hv
  obtain ⟨u, hu⟩ := hu
  have he : KPTameCompact.unitInclusion F q u = c := by
    apply Units.ext
    exact congrArg Subtype.val hu
  obtain ⟨g, hg⟩ := compact_diagonal_lift F ζ hζ q (u ^ 3) ht
  refine ⟨g, hg.trans ?_⟩
  congr 1
  change (KPHilbert.integerUnitInclusion F q) (u ^ 3) = c ^ 3
  rw [map_pow]
  exact congrArg (fun z => z ^ 3) he

theorem compact_weyl_lift (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3) :
    ∃ g : KPTameCompact.K0 F q,
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (KPGoodCompactSplitting.kStar F ζ hζ q ht g) =
        KPPGLLocalCover.W F ζ hζ (Sum.inr q) := by
  let g := Matrix.GeneralLinearGroup.mk'' (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (KPTameCompact.O F q))
    (by simp [Matrix.det_fin_two])
  have hg : (g : Matrix (Fin 2) (Fin 2) (KPTameCompact.O F q)) = !![0, 1; 1, 0] := rfl
  refine ⟨g, ?_⟩
  rw [KPGoodCompactSplitting.kStar_swap_matrix F ζ hζ q ht g hg]
  congr 1
  apply congrArg (KPLocalCover.sectionMap F ζ hζ (Sum.inr q))
  ext i j
  fin_cases i <;> fin_cases j <;> simp [KPTameCompact.inclusion, KPLocalCube.integerInclusion, Matrix.GeneralLinearGroup.map_apply, hg, KPStandardLocalRootLifts.W, KPStandardLocalRootLifts.weylSwap, KubotaRankTwo.w]

include S in
theorem actual_cube_inverse (c : (LocalField F q)ˣ) :
    (KPPGLLocalCover.A F ζ hζ (Sum.inr q) (c ^ 3))⁻¹ =
      KPPGLLocalCover.A F ζ hζ (Sum.inr q) (c⁻¹ ^ 3) := by
  rw [← S.cube_actual, ← S.cube_actual]
  exact ((actualTorus F ζ hζ q).subtype.comp (S.heisenberg.C.subtype.comp S.borel.cubeLift)).map_inv c |>.symm

include S in
theorem diagonal_test_base_cube_relation (π : (LocalField F q)ˣ) (f' : KPTameValuationCoordinates.DiagonalValuations)
    (c : (LocalField F q)ˣ) :
    diagonalLift F ζ hζ q π f' * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
      (KPPGLLocalCover.A F ζ hζ (Sum.inr q) (c ^ 3))⁻¹ =
    KPPGLLocalCover.A F ζ hζ (Sum.inr q) (c ^ 3) *
      (diagonalLift F ζ hζ q π f' * KPPGLLocalCover.W F ζ hζ (Sum.inr q)) := by
  have hcomm := Subgroup.mem_center_iff.mp
    (S.heisenberg.central (S.borel.cubeLift c).property)
    (⟨diagonalLift F ζ hζ q π f', diagonalLift_mem_actualTorus F ζ hζ q π f'⟩ : actualTorus F ζ hζ q)
  have hh := congrArg (fun z : actualTorus F ζ hζ q => (z : ActualCover F ζ hζ q)) hcomm
  change diagonalLift F ζ hζ q π f' * ((S.borel.cubeLift c : actualTorus F ζ hζ q) : ActualCover F ζ hζ q) =
    ((S.borel.cubeLift c : actualTorus F ζ hζ q) : ActualCover F ζ hζ q) * diagonalLift F ζ hζ q π f' at hh
  rw [S.cube_actual] at hh
  rw [actual_cube_inverse F ζ hζ q S c, mul_assoc,
    KPCorrectedBruhatLifts.quotient_weyl_diagonal F ζ hζ (Sum.inr q)]
  simp only [inv_pow, inv_inv] at *
  rw [← mul_assoc, hh, mul_assoc]

end CubicUnitConjugationAtoms

include hcoordinates in

theorem deep_diagonal_test_cubic_unit_conjugation
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (π : (LocalField F q)ˣ) (f' : DiagonalValuations) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ f : scalarSections F ζ hζ q S P hP .minus,
      IsMinusTest F ζ hζ q S P hP (diagonalLift F ζ hζ q π f') m f →
      ∀ c : (LocalField F q)ˣ, localAbs (LocalField F q) c = 1 →
      ∀ s : ℂ, ∀ g : ActualCover F ζ hζ q,
        ((deformedTest F ζ hζ q S P hP coordinates f s).val
          (KPPGLLocalCover.A F ζ hζ (Sum.inr q) (c ^ 3) * g *
            (KPPGLLocalCover.A F ζ hζ (Sum.inr q) (c ^ 3))⁻¹)).val 1 =
        ((deformedTest F ζ hζ q S P hP coordinates f s).val g).val 1 := by
  obtain ⟨D, hD, _, _, hcharts⟩ := KPLocalCube.deep_principal_units_and_matrix_charts F q
  obtain ⟨R, hR⟩ := eventually_split_subset_open F ζ hζ q
    (S.iwasawa.compact.toOpenSubgroup : Set (ActualCover F ζ hζ q))
    S.iwasawa.compact.toOpenSubgroup.isOpen S.iwasawa.compact.toOpenSubgroup.one_mem
  refine ⟨max D R, ?_⟩
  intro m hm f hf c hc s g
  have hmd : D ≤ m := (le_max_left _ _).trans hm
  have hmr : R ≤ m := (le_max_right _ _).trans hm
  have hdepth : KPLocalChartTopology.MatrixChartDepth F q m := ⟨hD.trans hmd, (hcharts m hmd).2.2⟩
  obtain ⟨gw, hgw⟩ := CubicUnitConjugationAtoms.compact_weyl_lift F ζ hζ q htame
  have hnormalW : ∀ k ∈ splitCongruenceSet F ζ hζ q m,
      (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹ * k *
        KPPGLLocalCover.W F ζ hζ (Sum.inr q) ∈ splitCongruenceSet F ζ hζ q m := by
    intro k hk
    simpa only [hgw] using
      (KPTameTransposeLowShellSupport.compact_normalizes_splitCongruenceSet
        F ζ hζ q htame m hdepth gw k).mp hk
  obtain ⟨gt, hgt⟩ := CubicUnitConjugationAtoms.compact_cubic_unit_lift F ζ hζ q c hc htame
  let t := (KPPGLLocalCover.A F ζ hζ (Sum.inr q) (c ^ 3))⁻¹
  have hnormalT : ∀ k, k ∈ splitCongruenceSet F ζ hζ q m ↔
      t⁻¹ * k * t ∈ splitCongruenceSet F ζ hζ q m := by
    intro k
    have he := KPTameTransposeLowShellSupport.compact_normalizes_splitCongruenceSet
      F ζ hζ q htame m hdepth gt⁻¹ k
    rw [map_inv, map_inv, hgt] at he
    exact he
  let b : BL F ζ hζ q S P := ⟨KPPGLLocalCover.A F ζ hζ (Sum.inr q) (c ^ 3),
    CubicUnitConjugationAtoms.cubic_diagonal_mem_BL F ζ hζ q S P c⟩
  have hbchi : chi F ζ hζ q S P hP .minus b = 1 := by
    rw [chi, CubicUnitConjugationAtoms.cubic_diagonal_retractL]
    exact CubicUnitConjugationAtoms.cubeLift_minus_chiH F ζ hζ q S P hP c hc
  have hbunit : localAbs (LocalField F q)
      (S.borel.coordinate (S.borel.retract (inBorel F ζ hζ q S P b))) = 1 := by
    change localAbs (LocalField F q) (S.borel.coordinate (retractL F ζ hζ q S P b)) = 1
    rw [CubicUnitConjugationAtoms.cubic_diagonal_retractL, S.borel.cube_coordinate]
    have h := localAbs_mul (LocalField F q)
    simp only [pow_succ, pow_zero, h, hc, localAbs_one, one_mul]
  exact deformedTest_unit_chart_conjugation F ζ hζ q S P hP coordinates hcoordinates
    (diagonalLift F ζ hζ q π f') t m hnormalW hnormalT (hR m hmr) b
    (CubicUnitConjugationAtoms.diagonal_test_base_cube_relation F ζ hζ q S π f' c)
    hbunit hbchi f hf s g

end DedekindZetaZeroFree.KPTameTransposeKernelUnfoldingRaw.HigherShellCubicUnitConjugation

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Tame.DeformedTestSupportAndReverseIntegralSymmetry
section






section
noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeKernelUnfoldingRaw.HigherShellCubicUnitConjugation
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneOppositeZero KPRankOneForwardTestVector
open KPTameJacquetTestDuality KPTameValuationCoordinates
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (q : HeightOneSpectrum (𝓞 F))
local notation "K" => LocalField F q
local notation "v" => Sum.inr q
private lemma B1 (y : Kˣ) : KPHilbert.B3 F ζ hζ v 1 y = 1 :=
    KubotaDefectSymbolAlgebra.one_left _ _ _ (KPHilbert.B3_laws F ζ hζ v).1 y
private lemma B2 (y : Kˣ) : KPHilbert.B3 F ζ hζ v y 1 = 1 :=
    KubotaDefectSymbolAlgebra.one_right _ _ _ (KPHilbert.B3_laws F ζ hζ v).2.1 y
private lemma A_N (y : Kˣ) (x : K) :
    KPPGLLocalCover.A F ζ hζ v y * KPPGLLocalCover.N F ζ hζ v x =
      KPPGLLocalCover.N F ζ hζ v ((y : K) * x) * KPPGLLocalCover.A F ζ hζ v y := by
  have hm : KubotaRankTwo.d K y 1 * KubotaRankTwo.n K x =
      KubotaRankTwo.n K ((y : K) * x) * KubotaRankTwo.d K y 1 := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KubotaRankTwo.d, KubotaRankTwo.n, Matrix.GeneralLinearGroup.mkOfDetNeZero,
        Matrix.mul_apply, Fin.sum_univ_two]
  have hs1 : KPLocalCover.sigmaTwo F ζ hζ v (KubotaRankTwo.d K y 1) (KubotaRankTwo.n K x) = 1 := by
    simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, B1, B2]
  have hs2 : KPLocalCover.sigmaTwo F ζ hζ v (KubotaRankTwo.n K ((y : K) * x)) (KubotaRankTwo.d K y 1) = 1 := by
    simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, B1, B2]
  change KPPGLLocalCover.coverQuotient F ζ hζ v (KPLocalCover.sectionMap F ζ hζ v _) *
    KPPGLLocalCover.coverQuotient F ζ hζ v (KPLocalCover.sectionMap F ζ hζ v _) = _
  rw [← map_mul, KPLocalCover.sectionMap_mul, hs1, map_one, one_mul, hm]
  symm
  change KPPGLLocalCover.coverQuotient F ζ hζ v (KPLocalCover.sectionMap F ζ hζ v _) *
    KPPGLLocalCover.coverQuotient F ζ hζ v (KPLocalCover.sectionMap F ζ hζ v _) = _
  rw [← map_mul, KPLocalCover.sectionMap_mul, hs2, map_one, one_mul]
private lemma w_d (y : Kˣ) : KPStandardLocalRootLifts.weylSwap K * KubotaRankTwo.d K y 1 =
      KPScalarSplitCentral.scalarMatrix F v y *
        (KubotaRankTwo.d K y⁻¹ 1 * KPStandardLocalRootLifts.weylSwap K) := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KPStandardLocalRootLifts.weylSwap, KubotaRankTwo.d, Matrix.GeneralLinearGroup.mkOfDetNeZero,
        KPScalarSplitCentral.scalarMatrix, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, Matrix.diagonal_apply]
private lemma X_wd (y : Kˣ) :
      KubotaRankTwo.X K (KPStandardLocalRootLifts.weylSwap K * KubotaRankTwo.d K y 1) = y := by
    apply Units.ext
    simp [KubotaRankTwo.X, KubotaRankTwo.x, KPStandardLocalRootLifts.weylSwap, KubotaRankTwo.d,
      Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two, y.ne_zero]
private lemma X_dw (y : Kˣ) :
      KubotaRankTwo.X K (KubotaRankTwo.d K y 1 * KPStandardLocalRootLifts.weylSwap K) = 1 := by
    apply Units.ext
    simp [KubotaRankTwo.X, KubotaRankTwo.x, KPStandardLocalRootLifts.weylSwap, KubotaRankTwo.d,
      Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two]
private lemma swap_det : KubotaRankTwo.det K (KPStandardLocalRootLifts.weylSwap K) = -1 := by
  apply Units.ext
  simp [KubotaRankTwo.det, KPStandardLocalRootLifts.weylSwap, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
private lemma swap_X : KubotaRankTwo.X K (KPStandardLocalRootLifts.weylSwap K) = 1 := by
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, KPStandardLocalRootLifts.weylSwap]
private lemma Bminus (y : Kˣ) : KPHilbert.B3 F ζ hζ v (-1) y = 1 := by
  rw [(KPHilbert.B3_laws F ζ hζ v).2.2.1]
  simp [(KPHilbert.B3_laws F ζ hζ v).2.2.2.2.2]
private lemma sigma_wd (y : Kˣ) :
      KPLocalCover.sigmaTwo F ζ hζ v (KPStandardLocalRootLifts.weylSwap K) (KubotaRankTwo.d K y 1) = 1 := by
    simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, X_wd,
      B1, B2, swap_X, swap_det]
    have hn : y / (-1 : Kˣ) = -y := by
      apply Units.ext
      simp only [Units.val_div_eq_div_val, Units.val_neg, Units.val_one, div_neg, div_one]
    rw [Bminus F ζ hζ q y, hn, ((KPHilbert.B3_laws F ζ hζ v).2.2.2.2.2 y).2.2]
    simp
private lemma sigma_dw (y : Kˣ) :
      KPLocalCover.sigmaTwo F ζ hζ v (KubotaRankTwo.d K y 1) (KPStandardLocalRootLifts.weylSwap K) = 1 := by
    simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, X_dw,
      B1, B2, swap_det, (KPHilbert.B3_laws F ζ hζ v).2.2.2.2.2]
private lemma sigma_scalar_dw (y : Kˣ) :
      KPLocalCover.sigmaTwo F ζ hζ v (KPScalarSplitCentral.scalarMatrix F v y)
        (KubotaRankTwo.d K y⁻¹ 1 * KPStandardLocalRootLifts.weylSwap K) = 1 := by
    have hx : KubotaRankTwo.X K (KPScalarSplitCentral.scalarMatrix F v y) = y := by
      apply Units.ext
      simp [KubotaRankTwo.X, KubotaRankTwo.x, KPScalarSplitCentral.scalarMatrix,
        Matrix.scalar, Matrix.diagonal_apply]
    have hd : KubotaRankTwo.det K (KPScalarSplitCentral.scalarMatrix F v y) = y^2 := by
      apply Units.ext
      simp [KubotaRankTwo.det, KPScalarSplitCentral.scalarMatrix,
        Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, pow_two]
    have hb : KPHilbert.B3 F ζ hζ v (y ^ 2) y⁻¹ = 1 := by
      rw [KubotaDefectSymbolAlgebra.inv_right _ _ _ (KPHilbert.B3_laws F ζ hζ v).2.1]
      simp only [pow_two, (KPHilbert.B3_laws F ζ hζ v).1,
        ((KPHilbert.B3_laws F ζ hζ v).2.2.2.2.2 y).1, one_mul, inv_one]
    have hb' : KPHilbert.B3 F ζ hζ v (y ^ 2) (y⁻¹ * -1) = 1 := by
      rw [(KPHilbert.B3_laws F ζ hζ v).2.1, hb,
        ((KPHilbert.B3_laws F ζ hζ v).2.2.2.2.2 (y ^ 2)).2.1, one_mul]
    have hn : y⁻¹ * (-1 : Kˣ) = -y⁻¹ := by
      apply Units.ext
      simp only [Units.val_mul, Units.val_neg, Units.val_one, mul_neg, mul_one]
    rw [hn] at hb'
    simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, X_dw,
      ← w_d F q y, X_wd, hx, hd, B1, B2, hb, hb', swap_det]
private lemma W_A (y : Kˣ) :
      KPPGLLocalCover.W F ζ hζ v * KPPGLLocalCover.A F ζ hζ v y =
        KPPGLLocalCover.A F ζ hζ v y⁻¹ * KPPGLLocalCover.W F ζ hζ v := by
    have hr : KPStandardLocalRootLifts.W F ζ hζ v * KPStandardLocalRootLifts.A F ζ hζ v y =
        KPScalarSplitCentral.scalarHom F ζ hζ v y *
          (KPStandardLocalRootLifts.A F ζ hζ v y⁻¹ * KPStandardLocalRootLifts.W F ζ hζ v) := by
      rw [KPStandardLocalRootLifts.W, KPStandardLocalRootLifts.A,
        KPStandardLocalRootLifts.A, KPLocalCover.sectionMap_mul, sigma_wd,
        map_one, one_mul, KPLocalCover.sectionMap_mul, sigma_dw, map_one, one_mul]
      change _ = KPLocalCover.sectionMap F ζ hζ v
        (KPScalarSplitCentral.scalarMatrix F v y) * _
      rw [KPLocalCover.sectionMap_mul, sigma_scalar_dw, map_one, one_mul, w_d F q y]
    have he := congrArg (KPPGLLocalCover.coverQuotient F ζ hζ v) hr
    have hs : KPPGLLocalCover.coverQuotient F ζ hζ v
        (KPScalarSplitCentral.scalarHom F ζ hζ v y) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨y, rfl⟩
    simpa only [map_mul, hs, one_mul, KPPGLLocalCover.W, KPPGLLocalCover.A] using he
private lemma cube_A_comm (c a : Kˣ) :
    KPPGLLocalCover.A F ζ hζ v (c^3) * KPPGLLocalCover.A F ζ hζ v a =
      KPPGLLocalCover.A F ζ hζ v a * KPPGLLocalCover.A F ζ hζ v (c^3) := by
  rw [KPPGLLocalCover.A_mul, KPPGLLocalCover.A_mul,
    ((KPHilbert.B3_laws F ζ hζ v).2.2.2.2.1 c a).1,
    ((KPHilbert.B3_laws F ζ hζ v).2.2.2.2.1 a c).2]
  simp [mul_comm]
private lemma cube_A_inv (S : CanonicalFiniteInducingData F ζ hζ q) (c : Kˣ) :
    (KPPGLLocalCover.A F ζ hζ v (c^3))⁻¹ = KPPGLLocalCover.A F ζ hζ v (c⁻¹^3) := by
  rw [← S.cube_actual c, ← S.cube_actual c⁻¹, map_inv]
  rfl
private lemma cube_A_kernelW (S : CanonicalFiniteInducingData F ζ hζ q) (c : Kˣ) :
    KPPGLLocalCover.A F ζ hζ v (c^3) * kernelW K S.borel .minus =
      kernelW K S.borel .minus * KPPGLLocalCover.A F ζ hζ v (c⁻¹^3) := by
  have he := congrArg (fun h : actualTorus F ζ hζ q => (S.borel.torus h : ActualCover F ζ hζ q))
    (congrArg (fun z : S.heisenberg.C => (z : actualTorus F ζ hζ q)) (S.borel.weyl_cube c))
  rw [S.borel.weylCenter_coe, S.borel.weyl_from_lift,
    S.torus_full, S.torus_full, S.cube_actual, S.cube_actual] at he
  change KPPGLLocalCover.A F ζ hζ v (c^3) * S.borel.liftedW =
    S.borel.liftedW * KPPGLLocalCover.A F ζ hζ v (c⁻¹^3)
  rw [← he]
  group
set_option maxHeartbeats 1200000 in
private lemma word_identity (S : CanonicalFiniteInducingData F ζ hζ q)
    (a c : Kˣ) (u x : K) :
    KPPGLLocalCover.A F ζ hζ v (c^3) *
      (kernelW K S.borel .minus * KPPGLLocalCover.N F ζ hζ v u *
        (KPPGLLocalCover.A F ζ hζ v a * KPPGLLocalCover.W F ζ hζ v *
          KPPGLLocalCover.N F ζ hζ v x)) *
      (KPPGLLocalCover.A F ζ hζ v (c^3))⁻¹ =
    kernelW K S.borel .minus * KPPGLLocalCover.N F ζ hζ v ((c⁻¹^3 : Kˣ) * u) *
      (KPPGLLocalCover.A F ζ hζ v a * KPPGLLocalCover.W F ζ hζ v *
        KPPGLLocalCover.N F ζ hζ v ((c^3 : Kˣ) * x)) := by
  let T := KPPGLLocalCover.A F ζ hζ v (c^3)
  let w := kernelW K S.borel .minus
  let N := KPPGLLocalCover.N F ζ hζ v
  let b := KPPGLLocalCover.A F ζ hζ v a
  let W := KPPGLLocalCover.W F ζ hζ v
  have hkw : T * w = w * T⁻¹ := by
    dsimp only [T, w]
    rw [cube_A_inv F ζ hζ q S c]
    exact cube_A_kernelW F ζ hζ q S c
  have hn : T⁻¹ * N u = N ((c⁻¹^3 : Kˣ) * u) * T⁻¹ := by
    dsimp only [T, N]
    rw [cube_A_inv F ζ hζ q S c]
    exact A_N F ζ hζ q (c⁻¹^3) u
  have hb : T⁻¹ * b = b * T⁻¹ := by
    dsimp only [T, b]
    rw [cube_A_inv F ζ hζ q S c]
    exact cube_A_comm F ζ hζ q c⁻¹ a
  have hw : T⁻¹ * W = W * T := by
    have h := W_A F ζ hζ q (c^3)
    change W * T = KPPGLLocalCover.A F ζ hζ v ((c^3)⁻¹) * W at h
    rw [← inv_pow, ← cube_A_inv F ζ hζ q S c] at h
    exact h.symm
  have hn' : T * N x = N ((c^3 : Kˣ) * x) * T := A_N F ζ hζ q (c^3) x
  change T * (w * N u * (b * W * N x)) * T⁻¹ = w * N _ * (b * W * N _)
  calc
    T * (w * N u * (b * W * N x)) * T⁻¹ = (T * w) * N u * b * W * N x * T⁻¹ := by group
    _ = w * (T⁻¹ * N u) * b * W * N x * T⁻¹ := by rw [hkw]; group
    _ = w * N ((c⁻¹^3 : Kˣ) * u) * (T⁻¹ * b) * W * N x * T⁻¹ := by rw [hn]; group
    _ = w * N ((c⁻¹^3 : Kˣ) * u) * b * (T⁻¹ * W) * N x * T⁻¹ := by rw [hb]; group
    _ = w * N ((c⁻¹^3 : Kˣ) * u) * b * W * (T * N x) * T⁻¹ := by rw [hw]; group
    _ = w * N ((c⁻¹^3 : Kˣ) * u) * (b * W * N ((c^3 : Kˣ) * x)) := by rw [hn']; group

variable (S : CanonicalFiniteInducingData F ζ hζ q)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]

set_option maxHeartbeats 1200000 in

theorem reverse_integral_cubic_unit_change_variable
    (a : (LocalField F q)ˣ) (c : (LocalField F q)ˣ)
    (hc : localAbs (LocalField F q) c = 1)
    (φ : ActualCover F ζ hζ q → ℂ)
    (hφ : ∀ g : ActualCover F ζ hζ q,
      φ (KPPGLLocalCover.A F ζ hζ (Sum.inr q) (c ^ 3) * g *
        (KPPGLLocalCover.A F ζ hζ (Sum.inr q) (c ^ 3))⁻¹) = φ g)
    (x : LocalField F q) :
    (∫ u : LocalField F q,
      φ (kernelW (LocalField F q) S.borel .minus *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) u *
        (KPPGLLocalCover.A F ζ hζ (Sum.inr q) a *
          KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
          KPPGLLocalCover.N F ζ hζ (Sum.inr q) ((c ^ 3 : (LocalField F q)ˣ) * x))) ∂μ) =
    (∫ u : LocalField F q,
      φ (kernelW (LocalField F q) S.borel .minus *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) u *
        (KPPGLLocalCover.A F ζ hζ (Sum.inr q) a *
          KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
          KPPGLLocalCover.N F ζ hζ (Sum.inr q) x)) ∂μ) := by
  let d : Kˣ := c⁻¹ ^ 3
  have hci : localAbs K c⁻¹ = 1 := by
    have h := localAbs_mul K c c⁻¹
    simpa only [mul_inv_cancel, localAbs_one, hc, one_mul] using h.symm
  have hd : localAbs K d = 1 := by
    dsimp only [d]
    simp only [pow_succ, pow_zero, localAbs_mul, localAbs_one, hci, one_mul]
  have habs : KPCubicHaar.abs K (d : K) = 1 := by
    have he : localAbs K d = KPCubicHaar.abs K (d : K) := by
      simp only [localAbs, KPCubicHaar.abs, if_neg d.ne_zero, Real.rpow_intCast]
      rfl
    rw [← he, hd]
  let e : K ≃ᵐ K :=
    { toEquiv :=
        { toFun := fun u => (d : K) * u
          invFun := fun u => (d⁻¹ : Kˣ) * u
          left_inv := by intro u; simp [mul_assoc]
          right_inv := by intro u; simp [mul_assoc] }
      measurable_toFun := (continuous_const.mul continuous_id).measurable
      measurable_invFun := (continuous_const.mul continuous_id).measurable }
  have hmap : Measure.map e μ = μ := by
    change Measure.map (fun u : K => (d : K) * u) μ = μ
    rw [NonarchimedeanHaarScaling.map_mul K μ (d : K) d.ne_zero, habs]
    simp
  let H : K → ℂ := fun u =>
    φ (kernelW K S.borel .minus * KPPGLLocalCover.N F ζ hζ v u *
      (KPPGLLocalCover.A F ζ hζ v a * KPPGLLocalCover.W F ζ hζ v *
        KPPGLLocalCover.N F ζ hζ v ((c^3 : Kˣ) * x)))
  have hp (u : K) : H (e u) =
    φ (kernelW K S.borel .minus * KPPGLLocalCover.N F ζ hζ v u *
      (KPPGLLocalCover.A F ζ hζ v a * KPPGLLocalCover.W F ζ hζ v *
        KPPGLLocalCover.N F ζ hζ v x)) := by
    dsimp only [H]
    change φ (kernelW K S.borel .minus * KPPGLLocalCover.N F ζ hζ v ((c⁻¹^3 : Kˣ) * u) *
      (KPPGLLocalCover.A F ζ hζ v a * KPPGLLocalCover.W F ζ hζ v *
        KPPGLLocalCover.N F ζ hζ v ((c^3 : Kˣ) * x))) = _
    rw [← word_identity F ζ hζ q S a c u x]
    exact hφ _
  change (∫ u : K, H u ∂μ) = _
  calc
    (∫ u : K, H u ∂μ) = ∫ u : K, H (e u) ∂μ := by
      conv_lhs => rw [← hmap]
      exact integral_map_equiv e H
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall hp)

end DedekindZetaZeroFree.KPTameTransposeKernelUnfoldingRaw.HigherShellCubicUnitConjugation

end

end

section
noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeKernelUnfoldingRaw.HigherShellCubicUnitConjugation

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneOppositeZero KPRankOneForwardTestVector
open KPTameJacquetTestDuality KPTameValuationCoordinates

variable (F : Type) [Field F] [NumberField F]
  (q : HeightOneSpectrum (𝓞 F))

private theorem valuation_norm_le (x y : LocalField F q) :
    valuation (LocalField F q) x ≤ valuation (LocalField F q) y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [← Valuation.Compatible.vle_iff_le]
  change Valued.v x ≤ Valued.v y ↔ _
  exact (Valued.toNormedField.norm_le_iff).symm
private theorem ball_norm (π : (LocalField F q)ˣ) (r : ℕ) (x : LocalField F q) :
    x ∈ expandingBall F q π r ↔ ‖x‖ ≤ ‖(π : LocalField F q)‖⁻¹ ^ r := by
  let a : LocalField F q := ((π ^ r : (LocalField F q)ˣ) : LocalField F q)⁻¹
  have ha : a ≠ 0 := inv_ne_zero (π ^ r).ne_zero
  have hn : ‖a‖ = ‖(π : LocalField F q)‖⁻¹ ^ r := by
    simp [a, norm_inv, norm_pow, inv_pow]
  have hm : ∀ y : LocalField F q, y ∈ (valuation (LocalField F q)).integer ↔ ‖y‖ ≤ 1 := by
    intro y
    rw [Valuation.mem_integer_iff, ← map_one (valuation (LocalField F q)), valuation_norm_le]
    simp
  change (∃ u : (valuation (LocalField F q)).integer, x = a * (u : LocalField F q)) ↔ _
  rw [← hn]
  constructor
  · rintro ⟨u, rfl⟩
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((hm _).mp u.property)
  · intro hx
    refine ⟨⟨x / a, (hm _).mpr ?_⟩, (mul_div_cancel₀ x ha).symm⟩
    rw [norm_div, div_le_one (norm_pos_iff.mpr ha)]
    exact hx

theorem high_shell_translation_is_cubic_unit_multiple
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (r : ℕ) (hr : 2 ≤ r)
    (x : LocalField F q)
    (hx : x ∈ expandingBall F q π r \ expandingBall F q π (r - 1))
    (t : LocalField F q) (ht : t ∈ expandingBall F q π 1) :
    ∃ c : (LocalField F q)ˣ, localAbs (LocalField F q) c = 1 ∧
      x + t = (c ^ 3 : (LocalField F q)ˣ) * x := by
  have hv : valuation (LocalField F q) (π : LocalField F q) < 1 := by
    apply (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)).toOrderIso.lt_iff_lt.mp
    change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) <
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q) 1
    rw [hπ, map_one]
    norm_num
  have hp : 0 < ‖(π : LocalField F q)‖ := norm_pos_iff.mpr π.ne_zero
  have hp1 : ‖(π : LocalField F q)‖ < 1 := by
    have h := not_le.mpr hv
    rw [← map_one (valuation (LocalField F q)), valuation_norm_le] at h
    simpa using not_le.mp h
  have hb : 1 ≤ ‖(π : LocalField F q)‖⁻¹ := le_of_lt ((one_lt_inv₀ hp).mpr hp1)
  have hxt : ‖t‖ < ‖x‖ := by
    have hxn : ‖(π : LocalField F q)‖⁻¹ ^ (r - 1) < ‖x‖ :=
      lt_of_not_ge (fun h => hx.2 ((ball_norm F q π (r-1) x).mpr h))
    have htn : ‖t‖ ≤ ‖(π : LocalField F q)‖⁻¹ := by
      simpa using (ball_norm F q π 1 t).mp ht
    exact lt_of_le_of_lt (htn.trans (by
      simpa using pow_le_pow_right₀ hb (show 1 ≤ r - 1 by omega))) hxn
  have hx0 : x ≠ 0 := by
    intro h
    exact (not_lt_of_ge (norm_nonneg t)) (by simpa [h] using hxt)
  have hy : valuation (LocalField F q) (t / x) < 1 := by
    have hn : ‖t / x‖ < ‖(1 : LocalField F q)‖ := by
      rw [norm_div, norm_one, div_lt_one (norm_pos_iff.mpr hx0)]
      exact hxt
    have h := not_le.mpr hn
    rw [← valuation_norm_le] at h
    simpa using not_le.mp h
  let z : KPTameCompact.O F q := ⟨1 + t / x, by
    rw [Valuation.mem_integer_iff]
    exact le_of_eq ((valuation (LocalField F q)).map_one_add_of_lt hy)⟩
  have hz : valuation (LocalField F q) (z : LocalField F q) = 1 :=
    (valuation (LocalField F q)).map_one_add_of_lt hy
  letI : HenselianRing (KPTameCompact.O F q) (KPTameCompact.p F q) :=
    (LocalFieldTheory.localCompleteDVF (LocalField F q)).henselianRing
  let Q := Ideal.Quotient.mk (KPTameCompact.p F q)
  have heq : Q z = 1 := by
    have hm : z - 1 ∈ KPTameCompact.p F q := by
      change z - 1 ∈ IsLocalRing.maximalIdeal (KPTameCompact.O F q)
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Valuation.Integer.not_isUnit_iff_valuation_lt_one]
      simpa [z] using hy
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hm
    exact sub_eq_zero.mp (by simpa [map_sub, Q] using h)
  let P : Polynomial (KPTameCompact.O F q) := Polynomial.X ^ 3 - Polynomial.C z
  have hm : P.Monic := by
    exact Polynomial.monic_X_pow_sub_C z (by decide)
  have he : P.eval 1 ∈ KPTameCompact.p F q := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Q (P.eval 1) = 0
    simp [P, heq]
  have hthree : IsUnit (3 : KPTameCompact.O F q) := by
    letI : Nontrivial (KPTameCompact.O F q ⧸ KPTameCompact.p F q) :=
      Ideal.Quotient.nontrivial_iff.mpr (IsLocalRing.maximalIdeal.isMaximal (KPTameCompact.O F q)).ne_top
    letI : (KPTameCompact.p F q).IsMaximal := IsLocalRing.maximalIdeal.isMaximal (KPTameCompact.O F q)
    letI : IsLocalHom Q := IsLocalHom.of_surjective Q Ideal.Quotient.mk_surjective
    apply isUnit_of_map_unit Q
    letI : Field (KPTameCompact.O F q ⧸ KPTameCompact.p F q) := Ideal.Quotient.field (KPTameCompact.p F q)
    apply isUnit_iff_ne_zero.mpr
    simpa only [Q, map_ofNat, Nat.cast_ofNat] using
      CharP.cast_ne_zero_of_ne_of_prime (KPTameCompact.O F q ⧸ KPTameCompact.p F q) Nat.prime_three htame
  have hd : IsUnit (Q (P.derivative.eval 1)) := by
    have h : P.derivative.eval 1 = (3 : KPTameCompact.O F q) := by
      simp [P, Polynomial.derivative_sub, Polynomial.derivative_pow]
    rw [h]
    exact hthree.map Q
  obtain ⟨w, hw, hwp⟩ := HenselianRing.is_henselian P hm 1 he hd
  have hw3 : w ^ 3 = z := by
    simpa only [Polynomial.IsRoot, P, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] using hw
  have hwf : (w : LocalField F q) ^ 3 = (z : LocalField F q) :=
    congrArg (fun a : KPTameCompact.O F q => (a : LocalField F q)) hw3
  have hwv : valuation (LocalField F q) (w : LocalField F q) = 1 := by
    have h : valuation (LocalField F q) (w : LocalField F q) ^ 3 = 1 := by
      rw [← map_pow, hwf, hz]
    exact (pow_eq_one_iff_of_nonneg (zero_le : 0 ≤ valuation (LocalField F q) (w : LocalField F q)) (by decide : (3 : ℕ) ≠ 0)).mp h
  have hw0 : (w : LocalField F q) ≠ 0 := by
    intro h
    simpa [h] using hwv
  refine ⟨Units.mk0 (w : LocalField F q) hw0, ?_, ?_⟩
  · simp [localAbs, hwv]
  · change x + t = (w : LocalField F q) ^ 3 * x
    rw [hwf]
    change x + t = (1 + t / x) * x
    field_simp

end DedekindZetaZeroFree.KPTameTransposeKernelUnfoldingRaw.HigherShellCubicUnitConjugation

end

end

section
noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeKernelUnfoldingRaw.HigherShellCubicUnitConjugation

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneOppositeZero KPRankOneForwardTestVector
open KPTameJacquetTestDuality KPTameValuationCoordinates

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (hP : IsTamePolarization F ζ hζ q S P)
  (coordinates : ∀ ε : Sign,
    sectionSpace S.borel P ε 0 ≃ₗ[ℂ] scalarSections F ζ hζ q S P hP ε)
  (hcoordinates : ∀ ε f g, (coordinates ε f).val g = (f.val g).val 1)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
  (ξ : (valuation (LocalField F q)).integer) (hξ : IsPrimitiveRoot ξ 3)

theorem deformedTest_vector_value
    (f : scalarSections F ζ hζ q S P hP .minus) (s : ℂ)
    (g : ActualCover F ζ hζ q) :
    (deformedTest F ζ hζ q S P hP coordinates f s).val g =
      normPower (LocalField F q)
        (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart g)))
        (sourceParameter .minus s) •
        ((coordinates .minus).symm f).val g := by
  let f₀ := (coordinates .minus).symm f
  have hc := f₀.property.1 (S.iwasawa.borelPart g)
    (S.iwasawa.compactPart g : ActualCover F ζ hζ q)
  rw [← S.iwasawa.decomposition g] at hc
  change inducingAction S.borel P .minus (sourceParameter .minus s)
    (S.iwasawa.borelPart g)
    (f₀.val (S.iwasawa.compactPart g : ActualCover F ζ hζ q)) = _
  rw [hc]
  change (deltaHalf S.borel (S.iwasawa.borelPart g) *
    normPower (LocalField F q) _ (sourceParameter .minus s)) •
    ((borelAction S.borel P .minus (S.iwasawa.borelPart g)) _) =
    _ • ((deltaHalf S.borel (S.iwasawa.borelPart g) *
      normPower (LocalField F q) _ 0) • _)
  simp only [normPower, zero_mul, Complex.exp_zero, mul_one, smul_smul]
  congr 1
  ring

include hcoordinates in

theorem deformedTest_scalar_value
    (f : scalarSections F ζ hζ q S P hP .minus) (s : ℂ)
    (g : ActualCover F ζ hζ q) :
    ((deformedTest F ζ hζ q S P hP coordinates f s).val g).val 1 =
      normPower (LocalField F q)
        (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart g)))
        (sourceParameter .minus s) * f.val g := by
  rw [deformedTest_vector_value]
  change _ * (((coordinates .minus).symm f).val g).val 1 = _
  have hc := hcoordinates .minus ((coordinates .minus).symm f) g
  rw [LinearEquiv.apply_symm_apply] at hc
  rw [← hc]

include hcoordinates in

theorem deformedTest_scalar_support
    (f : scalarSections F ζ hζ q S P hP .minus) (s : ℂ) :
    Function.support (fun g =>
      ((deformedTest F ζ hζ q S P hP coordinates f s).val g).val 1) =
      Function.support f.val := by
  ext g
  rw [Function.mem_support, Function.mem_support, deformedTest_scalar_value
    F ζ hζ q S P hP coordinates hcoordinates]
  have hn : normPower (LocalField F q)
      (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart g)))
      (sourceParameter .minus s) ≠ 0 := Complex.exp_ne_zero _
  simp only [ne_eq, mul_eq_zero, hn, false_or]

include hcoordinates in

theorem deformedTest_support_of_minusTest
    (a : ActualCover F ζ hζ q) (m : ℕ)
    (f : scalarSections F ζ hζ q S P hP .minus)
    (hf : IsMinusTest F ζ hζ q S P hP a m f) (s : ℂ) :
    Function.support (fun g =>
      ((deformedTest F ζ hζ q S P hP coordinates f s).val g).val 1) ⊆
      testSupport F ζ hζ q S P a m := by
  rw [deformedTest_scalar_support F ζ hζ q S P hP coordinates hcoordinates]
  exact hf.2.1

theorem iwasawa_norm_right_compact
    (g : ActualCover F ζ hζ q)
    (k : S.iwasawa.compact.toOpenSubgroup) :
    localAbs (LocalField F q)
      (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart (g * k)))) =
    localAbs (LocalField F q)
      (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart g))) := by
  let b : S.borel.B :=
    (S.iwasawa.borelPart (g * k))⁻¹ * S.iwasawa.borelPart g
  have he : (b : ActualCover F ζ hζ q) =
      (S.iwasawa.compactPart (g * k) : ActualCover F ζ hζ q) *
        (k : ActualCover F ζ hζ q)⁻¹ *
        (S.iwasawa.compactPart g : ActualCover F ζ hζ q)⁻¹ := by
    have h₁ := S.iwasawa.decomposition g
    have h₂ := S.iwasawa.decomposition (g * k)
    dsimp [b]
    conv at h₂ => lhs; lhs; rw [h₁]
    have hh := congrArg (fun z : ActualCover F ζ hζ q =>
      (S.iwasawa.borelPart (g * k) : ActualCover F ζ hζ q)⁻¹ * z *
        (k : ActualCover F ζ hζ q)⁻¹ *
        (S.iwasawa.compactPart g : ActualCover F ζ hζ q)⁻¹) h₂
    simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_right,
      mul_inv_cancel, mul_one] using hh
  have hb : (b : ActualCover F ζ hζ q) ∈ S.iwasawa.compact.toOpenSubgroup := by
    rw [he]
    exact S.iwasawa.compact.toOpenSubgroup.mul_mem
      (S.iwasawa.compact.toOpenSubgroup.mul_mem
        (S.iwasawa.compactPart _).property
        (S.iwasawa.compact.toOpenSubgroup.inv_mem k.property))
      (S.iwasawa.compact.toOpenSubgroup.inv_mem (S.iwasawa.compactPart _).property)
  have hn := S.iwasawa.intersection_norm b hb
  have hprod : S.iwasawa.borelPart (g * k) * b = S.iwasawa.borelPart g := by
    dsimp [b]
    group
  have ha := congrArg (fun c : S.borel.B =>
    localAbs (LocalField F q) (S.borel.coordinate (S.borel.retract c))) hprod
  simpa only [map_mul, localAbs_mul, hn, mul_one] using ha

theorem minusTest_bruhat_value
    (a : ActualCover F ζ hζ q) (m : ℕ)
    (f : scalarSections F ζ hζ q S P hP .minus)
    (hf : IsMinusTest F ζ hζ q S P hP a m f)
    (b : BL F ζ hζ q S P) (k : ActualCover F ζ hζ q)
    (hk : (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹ * k *
      KPPGLLocalCover.W F ζ hζ (Sum.inr q) ∈ splitCongruenceSet F ζ hζ q m) :
    f.val (b * a * k * KPPGLLocalCover.W F ζ hζ (Sum.inr q)) =
      chi F ζ hζ q S P hP .minus b := by
  let w := KPPGLLocalCover.W F ζ hζ (Sum.inr q)
  have hfixed := congrArg
    (fun v : scalarSections F ζ hζ q S P hP .minus => v.val (a * w))
    (hf.1 (w⁻¹ * k * w) hk)
  change f.val ((a * w) * (w⁻¹ * k * w)) = f.val (a * w) at hfixed
  have he : (a * w) * (w⁻¹ * k * w) = a * k * w := by group
  rw [he, hf.2.2] at hfixed
  change f.val ((b : ActualCover F ζ hζ q) * a * k * w) = _
  rw [show (b : ActualCover F ζ hζ q) * a * k * w =
      (b : ActualCover F ζ hζ q) * (a * k * w) by group,
    f.property.1, hfixed, mul_one]

include hcoordinates in

theorem deformedTest_bruhat_scalar_value
    (a : ActualCover F ζ hζ q) (m : ℕ)
    (f : scalarSections F ζ hζ q S P hP .minus)
    (hf : IsMinusTest F ζ hζ q S P hP a m f)
    (b : BL F ζ hζ q S P) (k : ActualCover F ζ hζ q)
    (hk : (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹ * k *
      KPPGLLocalCover.W F ζ hζ (Sum.inr q) ∈ splitCongruenceSet F ζ hζ q m)
    (s : ℂ) :
    let g := b * a * k * KPPGLLocalCover.W F ζ hζ (Sum.inr q)
    ((deformedTest F ζ hζ q S P hP coordinates f s).val g).val 1 =
      normPower (LocalField F q)
        (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart g)))
        (sourceParameter .minus s) * chi F ζ hζ q S P hP .minus b := by
  dsimp only
  rw [deformedTest_scalar_value F ζ hζ q S P hP coordinates hcoordinates,
    minusTest_bruhat_value F ζ hζ q S P hP a m f hf b k hk]

theorem iwasawa_norm_left_borel
    (c : S.borel.B) (g : ActualCover F ζ hζ q) :
    localAbs (LocalField F q)
      (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart (c * g)))) =
    localAbs (LocalField F q) (S.borel.coordinate (S.borel.retract c)) *
      localAbs (LocalField F q)
        (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart g))) := by
  let b : S.borel.B :=
    (S.iwasawa.borelPart (c * g))⁻¹ * c * S.iwasawa.borelPart g
  have he : (b : ActualCover F ζ hζ q) =
      (S.iwasawa.compactPart (c * g) : ActualCover F ζ hζ q) *
        (S.iwasawa.compactPart g : ActualCover F ζ hζ q)⁻¹ := by
    have h₁ := S.iwasawa.decomposition g
    have h₂ := S.iwasawa.decomposition (c * g)
    dsimp [b]
    conv at h₂ => lhs; rhs; rw [h₁]
    have hh := congrArg (fun z : ActualCover F ζ hζ q =>
      (S.iwasawa.borelPart (c * g) : ActualCover F ζ hζ q)⁻¹ * z *
        (S.iwasawa.compactPart g : ActualCover F ζ hζ q)⁻¹) h₂
    simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_right,
      mul_inv_cancel, mul_one] using hh
  have hb : (b : ActualCover F ζ hζ q) ∈ S.iwasawa.compact.toOpenSubgroup := by
    rw [he]
    exact S.iwasawa.compact.toOpenSubgroup.mul_mem
      (S.iwasawa.compactPart _).property
      (S.iwasawa.compact.toOpenSubgroup.inv_mem (S.iwasawa.compactPart _).property)
  have hn := S.iwasawa.intersection_norm b hb
  have hprod : S.iwasawa.borelPart (c * g) * b = c * S.iwasawa.borelPart g := by
    dsimp [b]
    group
  have ha := congrArg (fun d : S.borel.B =>
    localAbs (LocalField F q) (S.borel.coordinate (S.borel.retract d))) hprod
  simpa only [map_mul, localAbs_mul, hn, mul_one] using ha

include hcoordinates in

theorem deformedTest_scalar_borel_covariance
    (f : scalarSections F ζ hζ q S P hP .minus)
    (b : BL F ζ hζ q S P) (s : ℂ) (g : ActualCover F ζ hζ q) :
    ((deformedTest F ζ hζ q S P hP coordinates f s).val (b * g)).val 1 =
      (chi F ζ hζ q S P hP .minus b *
        normPower (LocalField F q)
          (S.borel.coordinate (S.borel.retract (inBorel F ζ hζ q S P b)))
          (sourceParameter .minus s)) *
        ((deformedTest F ζ hζ q S P hP coordinates f s).val g).val 1 := by
  rw [deformedTest_scalar_value F ζ hζ q S P hP coordinates hcoordinates,
    deformedTest_scalar_value F ζ hζ q S P hP coordinates hcoordinates,
    f.property.1]
  have hn := iwasawa_norm_left_borel F ζ hζ q S
    (inBorel F ζ hζ q S P b) g
  change localAbs (LocalField F q)
      (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart (b * g)))) = _ at hn
  unfold normPower
  rw [hn, Real.log_mul
    (ne_of_gt (localAbs_pos (LocalField F q) _))
    (ne_of_gt (localAbs_pos (LocalField F q) _))]
  push_cast
  rw [mul_add, Complex.exp_add]
  ring

end DedekindZetaZeroFree.KPTameTransposeKernelUnfoldingRaw.HigherShellCubicUnitConjugation

end

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Tame.HigherShellTranslationCancellation
section






section
noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeKernelUnfoldingRaw.HigherShellCancellation
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPTameJacquetTestDuality KPLocalExceptionalConstruction

private theorem ball_add_subgroup
    (F : Type) [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F))
    (π : (LocalField F q)ˣ) (r : ℕ) :
    ∃ A : AddSubgroup (LocalField F q), (A : Set (LocalField F q)) = expandingBall F q π r := by
  let a : LocalField F q := ((π ^ r : (LocalField F q)ˣ) : LocalField F q)⁻¹
  let A := (valuation (LocalField F q)).integer.toAddSubgroup.map
    (AddMonoidHom.mulLeft a)
  refine ⟨A, ?_⟩
  ext x
  change (∃ y, y ∈ (valuation (LocalField F q)).integer ∧ a * y = x) ↔
    ∃ u : (valuation (LocalField F q)).integer, x = a * (u : LocalField F q)
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨⟨y, hy⟩, h.symm⟩
  · rintro ⟨u, h⟩
    exact ⟨u, u.property, h.symm⟩

private theorem ball_mono
    (F : Type) [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F))
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    {r s : ℕ} (hrs : r ≤ s) : expandingBall F q π r ⊆ expandingBall F q π s := by
  have hv : valuation (LocalField F q) (π : LocalField F q) ≤ 1 := by
    apply (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)).toOrderIso.le_iff_le.mp
    change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) ≤
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q) 1
    rw [hπ, map_one]
    norm_num
  rintro x ⟨u, rfl⟩
  have hn : (π : LocalField F q) ^ (s-r) ∈ (valuation (LocalField F q)).integer :=
    (valuation (LocalField F q)).integer.pow_mem ((Valuation.mem_integer_iff _ _).mpr hv) _
  refine ⟨⟨(π : LocalField F q) ^ (s-r) * u, (valuation (LocalField F q)).integer.mul_mem hn u.property⟩, ?_⟩
  change ((π : LocalField F q)^r)⁻¹ * u = ((π : LocalField F q)^s)⁻¹ * ((π : LocalField F q)^(s-r) * u)
  have he : (π : LocalField F q) ^ s = (π : LocalField F q) ^ r * (π : LocalField F q) ^ (s-r) := by
    rw [← pow_add, Nat.add_sub_of_le hrs]
  rw [he, mul_inv_rev]
  field_simp

private theorem ball_measurable
    (F : Type) [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F))
    (π : (LocalField F q)ˣ) (r : ℕ) : MeasurableSet (expandingBall F q π r) := by
  let a : LocalField F q := ((π ^ r : (LocalField F q)ˣ) : LocalField F q)⁻¹
  have ha : a ≠ 0 := inv_ne_zero (π ^ r).ne_zero
  have he : expandingBall F q π r =
      (fun x : LocalField F q => x / a) ⁻¹' ((valuation (LocalField F q)).integer : Set (LocalField F q)) := by
    ext x
    change (∃ u : (valuation (LocalField F q)).integer, x = a * (u : LocalField F q)) ↔ _
    constructor
    · rintro ⟨u, rfl⟩
      simpa [ha, mul_div_cancel_left₀] using u.property
    · intro hx
      exact ⟨⟨x/a, hx⟩, (mul_div_cancel₀ x ha).symm⟩
  rw [he]
  exact (valuation (LocalField F q)).isOpen_integer.measurableSet.preimage (by fun_prop)

theorem exists_conductor_one_translation
    (F : Type) [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F))
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (hconductor : HasConductorIntegers F q ψ) :
    ∃ t ∈ expandingBall F q π 1, ψ (Multiplicative.ofAdd (-t)) ≠ 1 := by
  have hv : valuation (LocalField F q) (π : LocalField F q) < 1 := by
    apply (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)).toOrderIso.lt_iff_lt.mp
    change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) <
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q) 1
    rw [hπ, map_one]
    norm_num
  have hni : (π : LocalField F q)⁻¹ ∉ (valuation (LocalField F q)).integer := by
    rw [Valuation.mem_integer_iff, map_inv₀]
    exact not_le.mpr (one_lt_inv₀ ((Valuation.pos_iff (valuation (LocalField F q))).mpr π.ne_zero) |>.mpr hv)
  have hw := mt (hconductor ((π : LocalField F q)⁻¹)).mp hni
  push Not at hw
  obtain ⟨o, ho⟩ := hw
  refine ⟨-((o : LocalField F q) * (π : LocalField F q)⁻¹), ?_, ?_⟩
  · refine ⟨-o, ?_⟩
    simp [expandingBall, mul_comm]
  · simpa only [neg_neg] using ho

theorem integral_zero_of_translation
    (F : Type) [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F))
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (t : LocalField F q) (htball : t ∈ expandingBall F q π 1)
    (ht : ψ (Multiplicative.ofAdd (-t)) ≠ 1)
    (φ : LocalField F q → ℂ) (r : ℕ) (hr : 2 ≤ r)
    (hφ : ∀ x ∈ expandingBall F q π r \ expandingBall F q π (r-1),
      φ (x+t) = φ x) :
    (∫ x in expandingBall F q π r \ expandingBall F q π (r-1),
      φ x * (ψ (Multiplicative.ofAdd (-x)) : ℂ) ∂μ) = 0 := by
  let shell := expandingBall F q π r \ expandingBall F q π (r-1)
  let g := fun x : LocalField F q => φ x * (ψ (Multiplicative.ofAdd (-x)) : ℂ)
  have hball : ∀ s : ℕ, 1 ≤ s → ∀ x : LocalField F q,
      x+t ∈ expandingBall F q π s ↔ x ∈ expandingBall F q π s := by
    intro s hs x
    obtain ⟨A, hA⟩ := ball_add_subgroup F q π s
    have htA : t ∈ A := by
      rw [← SetLike.mem_coe, hA]
      exact ball_mono F q π hπ hs htball
    rw [← hA]
    exact A.add_mem_cancel_right htA
  have hset : ∀ x, x+t ∈ shell ↔ x ∈ shell := by
    intro x
    exact and_congr (hball r (by omega) x) (not_congr (hball (r-1) (by omega) x))
  have hms : MeasurableSet shell := (ball_measurable F q π r).diff (ball_measurable F q π (r-1))
  let c : ℂ := (ψ (Multiplicative.ofAdd (-t)) : ℂ)
  have hc : c ≠ 1 := fun h => ht (Units.ext h)
  have hg : ∀ x ∈ shell, g (x+t) = c * g x := by
    intro x hx
    change φ (x+t) * (ψ (Multiplicative.ofAdd (-(x+t))) : ℂ) =
      (ψ (Multiplicative.ofAdd (-t)) : ℂ) * (φ x * (ψ (Multiplicative.ofAdd (-x)) : ℂ))
    rw [hφ x hx, neg_add, ofAdd_add, map_mul, Units.val_mul]
    ring
  have hind : ∀ x, shell.indicator g (x+t) = c * shell.indicator g x := by
    intro x
    by_cases hx : x ∈ shell
    · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem ((hset x).mpr hx), hg x hx]
    · simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hset x).mp hx), mul_zero]
  have he := integral_add_right_eq_self (shell.indicator g) t (μ := μ)
  simp_rw [hind] at he
  rw [integral_const_mul, integral_indicator hms] at he
  have hz : (c-1) * (∫ x in shell, g x ∂μ) = 0 := by
    linear_combination he
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hc)

end DedekindZetaZeroFree.KPTameTransposeKernelUnfoldingRaw.HigherShellCancellation

end

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.TameTransposeKernel
section







section

noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeKernelUnfolding

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneOppositeZero KPRankOneForwardTestVector
open KPTameJacquetTestDuality
open KPTameValuationCoordinates

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (hP : IsTamePolarization F ζ hζ q S P)

 theorem weyl_involutive (t : actualTorus F ζ hζ q) :
    S.borel.weyl (S.borel.weyl t) = t := by
  have hs : S.borel.liftedW ^ 2 = 1 := by
    rw [(S.openCell S.polarization).weyl_eq]
    simpa only [KPRankOneOpenCellKernel.signedWeyl,
      KPRankOneOpenCellKernel.signedWeyl_eq_prescribed_signed, KPPGLLocalCover.signedW] using
      KPPGLLocalCover.signedW_sq F ζ hζ (Sum.inr q)
  have hi : S.borel.liftedW⁻¹ = S.borel.liftedW := inv_eq_of_mul_eq_one_left (by simpa [pow_two] using hs)
  apply S.borel.torus_injective
  apply Subtype.ext
  rw [S.borel.weyl_from_lift, S.borel.weyl_from_lift, hi]
  simp only [← mul_assoc]
  have hm : S.borel.liftedW * S.borel.liftedW = 1 := by simpa [pow_two] using hs
  rw [hm, one_mul, mul_assoc, hm, mul_one]
 theorem weyl_symm_eq (t : actualTorus F ζ hζ q) :
    S.borel.weyl.symm t = S.borel.weyl t := by
  apply S.borel.weyl.injective
  rw [S.borel.weyl.apply_symm_apply, weyl_involutive F ζ hζ q S]

def scalarCoordinateEquiv (ε : Sign) :
    sectionSpace S.borel P ε 0 ≃ₗ[ℂ] scalarSections F ζ hζ q S P hP ε where
  toFun f := ⟨fun g => (f.val g).val 1, by
    constructor
    · intro b g
      have hf := congrArg (fun v : InducedModule P => v.val 1)
        (f.property.1 (inBorel F ζ hζ q S P b) g)
      cases ε
      · have hv := (f.val g).property (retractL F ζ hζ q S P b) 1
        simp [inducingAction, inducingScalar, deltaHalf, borelAction, tau,
          inducedRepresentation, Representation.subrepresentation_apply,
          rightTranslationRepresentation, normPower, rightTranslate] at hf
        change (f.val ((inBorel F ζ hζ q S P b : ActualCover F ζ hζ q) * g)).val 1 = _
        rw [hf]
        change Complex.exp (2⁻¹ * ↑(Real.log (localAbs (LocalField F q)
          (S.borel.coordinate (S.borel.retract (inBorel F ζ hζ q S P b)))))) *
          (f.val g).val (retractL F ζ hζ q S P b : actualTorus F ζ hζ q) = _
        simp only [mul_one] at hv
        rw [hv]
        simp [chi, chiH, normPower, retractL]
        ring
      · have hv := (f.val g).property (weylHL F ζ hζ q S P hP (retractL F ζ hζ q S P b)) 1
        simp [inducingAction, inducingScalar, deltaHalf, borelAction, weylConjugate, tau,
          inducedRepresentation, Representation.subrepresentation_apply,
          rightTranslationRepresentation, normPower, rightTranslate] at hf
        change (f.val ((inBorel F ζ hζ q S P b : ActualCover F ζ hζ q) * g)).val 1 = _
        rw [hf]
        change Complex.exp (2⁻¹ * ↑(Real.log (localAbs (LocalField F q)
          (S.borel.coordinate (S.borel.retract (inBorel F ζ hζ q S P b)))))) *
          (f.val g).val (weylHL F ζ hζ q S P hP (retractL F ζ hζ q S P b) : actualTorus F ζ hζ q) = _
        simp only [mul_one] at hv
        rw [hv]
        simp [chi, chiH, normPower, retractL]
        ring
    · obtain ⟨J, hJ⟩ := f.property.2
      refine ⟨J, ?_⟩
      intro j hj
      funext g
      exact congrArg (fun v : InducedModule P => v.val 1) (congrFun (hJ j hj) g)⟩
  invFun f := ⟨fun g => ⟨fun t =>
    let t' := match ε with
      | .plus => t
      | .minus => S.borel.weyl.symm t
    (normPower (LocalField F q) (S.borel.coordinate t') (1 / 2))⁻¹ *
      f.val ((S.borel.torus t' : ActualCover F ζ hζ q) * g), by
      intro a t
      cases ε
      · let b : BL F ζ hζ q S P := ⟨S.borel.torus a, ⟨S.borel.torus a,
          by change S.borel.retract (S.borel.torus a) ∈ HL F ζ hζ q S P
             rw [S.borel.retract_torus]
             exact a.property, rfl⟩⟩
        have hf := f.property.1 b ((S.borel.torus t : ActualCover F ζ hζ q) * g)
        have hnorm : ∀ x y : (LocalField F q)ˣ,
            normPower (LocalField F q) (x * y) (1 / 2) =
              normPower (LocalField F q) x (1 / 2) * normPower (LocalField F q) y (1 / 2) := by
          intro x y
          simp [normPower, localAbs_mul, Real.log_mul (ne_of_gt (localAbs_pos _ _))
            (ne_of_gt (localAbs_pos _ _)), mul_add, Complex.exp_add]
        change (normPower (LocalField F q) (S.borel.coordinate (a * t)) (1 / 2))⁻¹ *
          f.val ((S.borel.torus (a * t) : ActualCover F ζ hζ q) * g) = _
        have hr : retractL F ζ hζ q S P b = a := by
          apply Subtype.ext
          change S.borel.retract (S.borel.torus a) = a
          exact S.borel.retract_torus a
        change f.val ((S.borel.torus a : ActualCover F ζ hζ q) *
          ((S.borel.torus t : ActualCover F ζ hζ q) * g)) = _ at hf
        simp only [map_mul, Subgroup.coe_mul, mul_assoc, hf, chi, chiH, hr, hnorm]
        simp only [mul_inv_rev]
        have hn : normPower (LocalField F q) (S.borel.coordinate a) (1 / 2) ≠ 0 :=
          Complex.exp_ne_zero _
        change _ = (P.ωL a : ℂ) * _
        field_simp
        <;> ring
      · let a' : HL F ζ hζ q S P := weylHL F ζ hζ q S P hP a
        let b : BL F ζ hζ q S P := ⟨S.borel.torus a', ⟨S.borel.torus a',
          by change S.borel.retract (S.borel.torus a') ∈ HL F ζ hζ q S P
             rw [S.borel.retract_torus]
             exact a'.property, rfl⟩⟩
        have hf := f.property.1 b ((S.borel.torus (S.borel.weyl.symm t) : ActualCover F ζ hζ q) * g)
        have hnorm : ∀ x y : (LocalField F q)ˣ,
            normPower (LocalField F q) (x * y) (1 / 2) =
              normPower (LocalField F q) x (1 / 2) * normPower (LocalField F q) y (1 / 2) := by
          intro x y
          simp [normPower, localAbs_mul, Real.log_mul (ne_of_gt (localAbs_pos _ _))
            (ne_of_gt (localAbs_pos _ _)), mul_add, Complex.exp_add]
        change (normPower (LocalField F q) (S.borel.coordinate (S.borel.weyl.symm (a * t))) (1 / 2))⁻¹ *
          f.val ((S.borel.torus (S.borel.weyl.symm (a * t)) : ActualCover F ζ hζ q) * g) = _
        have hr : retractL F ζ hζ q S P b = a' := by
          apply Subtype.ext
          change S.borel.retract (S.borel.torus a') = a'
          exact S.borel.retract_torus a'
        change f.val ((S.borel.torus a' : ActualCover F ζ hζ q) *
          ((S.borel.torus (S.borel.weyl.symm t) : ActualCover F ζ hζ q) * g)) = _ at hf
        have hw : S.borel.weyl.symm a = a' := weyl_symm_eq F ζ hζ q S a
        simp only [map_mul, hw, Subgroup.coe_mul, mul_assoc, hf, chi, chiH, hr, hnorm]
        simp only [mul_inv_rev]
        have hn : normPower (LocalField F q) (S.borel.coordinate a') (1 / 2) ≠ 0 :=
          Complex.exp_ne_zero _
        change _ = (P.ωL a : ℂ) * _
        have ha : weylHL F ζ hζ q S P hP a' = a := by
          apply Subtype.ext
          exact weyl_involutive F ζ hζ q S a
        rw [ha]
        field_simp
        <;> ring
⟩, by
    apply KPTameTransposeSectionReconstruction.reconstruction_section_membership
      F ζ hζ q S P hP ε f
    intro g t
    rfl⟩
  left_inv := by
    intro f
    apply Subtype.ext
    funext g
    apply Subtype.ext
    funext t
    cases ε with
    | plus =>
      have hf := congrArg (fun v : InducedModule P => v.val 1)
        (f.property.1 (S.borel.torus t) g)
      dsimp [inducingAction, inducingScalar, deltaHalf, borelAction, tau,
        inducedRepresentation, Representation.subrepresentation,
        rightTranslationRepresentation] at hf ⊢
      simp only [S.borel.retract_torus, normPower, zero_mul, Complex.exp_zero,
        mul_one, one_mul, Pi.smul_apply, smul_eq_mul] at hf ⊢
      rw [hf]
      dsimp [rightTranslate]
      simp [S.borel.retract_torus, Complex.exp_ne_zero,
        ContinuousMulEquiv.apply_symm_apply]
      change (f.val g).val (1 * _) = (f.val g).val t
      simp
    | minus =>
      have hf := congrArg (fun v : InducedModule P => v.val 1)
        (f.property.1 (S.borel.torus (S.borel.weyl.symm t)) g)
      dsimp [inducingAction, inducingScalar, deltaHalf, borelAction, tau,
        weylConjugate, inducedRepresentation, Representation.subrepresentation,
        rightTranslationRepresentation] at hf ⊢
      simp only [S.borel.retract_torus, normPower, zero_mul, Complex.exp_zero,
        mul_one, one_mul, Pi.smul_apply, smul_eq_mul,
        ContinuousMulEquiv.apply_symm_apply] at hf ⊢
      rw [hf]
      dsimp [rightTranslate]
      simp [S.borel.retract_torus, Complex.exp_ne_zero,
        ContinuousMulEquiv.apply_symm_apply]
      change (f.val g).val (1 * _) = (f.val g).val t
      simp
      exact congrArg (f.val g).val (S.borel.weyl.apply_symm_apply t)
  right_inv := by
    intro f
    apply Subtype.ext
    funext g
    cases ε <;>
      simp [normPower, map_one, localAbs_one]
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

variable (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
  (ξ : (valuation (LocalField F q)).integer) (hξ : IsPrimitiveRoot ξ 3)

def deformedTest (f : scalarSections F ζ hζ q S P hP .minus) (s : ℂ) :
    sectionSpace S.borel P .minus (sourceParameter .minus s) :=
  compactTrivialization S.borel P S.iwasawa .minus (sourceParameter .minus s)
    ((compactTrivialization S.borel P S.iwasawa .minus 0).symm
      ((scalarCoordinateEquiv F ζ hζ q S P hP .minus).symm f))

def diagonalLift (π : (LocalField F q)ˣ) (f : DiagonalValuations) :
    ActualCover F ζ hζ q :=
  KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
    (KPLocalCover.sectionMap F ζ hζ (Sum.inr q)
      (KubotaRankTwo.d (LocalField F q) (π ^ f.1) (π ^ f.2)))

def testSupport (a : ActualCover F ζ hζ q) (m : ℕ) : Set (ActualCover F ζ hζ q) :=
  {g | ∃ (b : BL F ζ hζ q S P) (k : ActualCover F ζ hζ q),
    k ∈ splitCongruenceSet F ζ hζ q m ∧
      g = b * a * k * KPPGLLocalCover.W F ζ hζ (Sum.inr q)}

def IsMinusTest (a : ActualCover F ζ hζ q) (m : ℕ)
    (f : scalarSections F ζ hζ q S P hP .minus) : Prop :=
  (∀ k ∈ splitCongruenceSet F ζ hζ q m,
    scalarAction F ζ hζ q S P hP .minus k f = f) ∧
  Function.support f.val ⊆ testSupport F ζ hζ q S P a m ∧
  f.val (a * KPPGLLocalCover.W F ζ hζ (Sum.inr q)) = 1

def lowShell : Set (LocalField F q) := (valuation (LocalField F q)).integer

def conductorOneShell (π : (LocalField F q)ˣ) : Set (LocalField F q) :=
  expandingBall F q π 1 \ lowShell F q

end DedekindZetaZeroFree.KPTameTransposeKernelUnfolding

end

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.NormalizedResidueCharacterExtensions
section






noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeLiteral

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneRootParameter KPTameJacquetTestDuality
open KPTameTransposeKernelUnfolding KPTameValuationCoordinates

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))

abbrev RawResidue := IsLocalRing.ResidueField (KPTameCompact.O F q)

def RawPiFirstOrientation (π : (LocalField F q)ˣ)
    (κ : MulChar (RawResidue F q) ℂ) : Prop :=
  ∀ u : (KPTameCompact.O F q)ˣ,
    κ (IsLocalRing.residue (KPTameCompact.O F q) (u : KPTameCompact.O F q)) =
      (ordinaryIota F ζ hζ
        (KPHilbert.B3 F ζ hζ (Sum.inr q) π
          (KPTameCompact.unitInclusion F q u)) : ℂ)

variable (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (hP : IsTamePolarization F ζ hζ q S P)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
  (ξ : (valuation (LocalField F q)).integer) (hξ : IsPrimitiveRoot ξ 3)

 def aLift (y : (LocalField F q)ˣ) : actualTorus F ζ hζ q :=
 ⟨KPPGLLocalCover.A F ζ hζ (Sum.inr q) y, by
   refine ⟨KubotaRankTwo.d (LocalField F q) y 1, ?_, ?_, ?_⟩
   · rfl
   · simp [KubotaRankTwo.d]
   · simp [KubotaRankTwo.d]⟩
private theorem abs_unit (u : (KPTameCompact.O F q)ˣ) :
 localAbs (LocalField F q) (KPTameCompact.unitInclusion F q u) = 1 := by
 have hv : valuation (LocalField F q) (KPTameCompact.unitInclusion F q u : LocalField F q) = 1 :=
   (Valuation.integer.integers (valuation (LocalField F q))).valuation_unit u
 simp [localAbs, hv]
private theorem class_units : unitCubeClasses (LocalField F q) =
 ((QuotientGroup.mk' (CubicCharacters.cubes (LocalField F q)ˣ)).comp
 (KPTameCompact.unitInclusion F q)).range := by
 rw [unitCubeClasses, Subgroup.map_sup]
 have hz : (CubicCharacters.cubes (LocalField F q)ˣ).map
   (QuotientGroup.mk' (CubicCharacters.cubes (LocalField F q)ˣ)) = ⊥ := by
   rw [Subgroup.map_eq_bot_iff]
   simp
 rw [hz, sup_bot_eq]
 exact (MonoidHom.range_comp _ _).symm

 def unitLift (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3) : (KPTameCompact.O F q)ˣ →* actualTorus F ζ hζ q where
 toFun u := aLift F ζ hζ q (KPTameCompact.unitInclusion F q u)
 map_one' := by
   apply Subtype.ext
   change KPPGLLocalCover.A F ζ hζ (Sum.inr q) _ = 1
   rw [map_one]
   have h1 : KPPGLLocalCover.A F ζ hζ (Sum.inr q) 1 =
     ((S.borel.cubeLift 1 : actualTorus F ζ hζ q) : ActualCover F ζ hζ q) := by
     rw [S.cube_actual]; simp
   rw [h1, map_one]; rfl
 map_mul' u v := by
   apply Subtype.ext
   change KPPGLLocalCover.A F ζ hζ (Sum.inr q) _ =
     KPPGLLocalCover.A F ζ hζ (Sum.inr q) _ * KPPGLLocalCover.A F ζ hζ (Sum.inr q) _
   rw [map_mul, KPPGLLocalCover.A_mul,
     KPTameCompact.B3_units F q ζ hζ ht u v]
   simp

private theorem unit_center_value
 (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3) (u : (KPTameCompact.O F q)ˣ)
 (hu : (unitLift F ζ hζ q S ht u) ∈ S.heisenberg.C) :
 S.heisenberg.ω ⟨unitLift F ζ hζ q S ht u, hu⟩ = 1 := by
 have hc : QuotientGroup.mk' (CubicCharacters.cubes (LocalField F q)ˣ)
   (KPTameCompact.unitInclusion F q u) = 1 := by
   have hk : S.heisenberg.π (unitLift F ζ hζ q S ht u) = 1 := by
     change unitLift F ζ hζ q S ht u ∈ S.heisenberg.π.ker
     rwa [S.heisenberg.quotient_kernel]
   have h := S.cube_class (unitLift F ζ hζ q S ht u)
   rw [hk, map_one, S.coordinate_lift _ _ rfl] at h
   exact h.symm
 have hm := (QuotientGroup.eq_one_iff _).mp hc
 obtain ⟨y, hy⟩ := hm
 have hy' : y ^ 3 = KPTameCompact.unitInclusion F q u := hy
 have he : (⟨unitLift F ζ hζ q S ht u, hu⟩ : S.heisenberg.C) = S.borel.cubeLift y := by
   apply Subtype.ext
   apply Subtype.ext
   rw [S.cube_actual, hy']
   rfl
 apply Units.ext
 rw [he, S.borel.exceptional_cube, hy']
 simp [normPower, abs_unit F q u]

theorem normalized_extension_exists
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3) :
    ∃ P' : Polarization S.heisenberg,
      IsTamePolarization F ζ hζ q S P' ∧
        RawNormalizedExtension F ζ hζ q S P' := by
 classical
 obtain ⟨Q, hQ⟩ := KPLocalTameValuationWhittakerBasis.exists_canonical_tame_polarization F ζ hζ q S htame
 have hmap : Q.L.map S.cubeClassEquiv.toMonoidHom = unitCubeClasses (LocalField F q) := by
   rw [hQ, Subgroup.map_comap_eq_self_of_surjective S.cubeClassEquiv.surjective]
 let U := unitLift F ζ hζ q S htame
 have hUm (u : (KPTameCompact.O F q)ˣ) : U u ∈ Q.L.comap S.heisenberg.π := by
   change S.heisenberg.π (U u) ∈ Q.L
   rw [hQ]
   change S.cubeClassEquiv (S.heisenberg.π (U u)) ∈ unitCubeClasses (LocalField F q)
   rw [S.cube_class, S.coordinate_lift _ _ rfl, class_units F q]
   exact ⟨u, rfl⟩
 let UA : (KPTameCompact.O F q)ˣ →* Q.L.comap S.heisenberg.π := U.codRestrict _ hUm
 let pA : Q.L.comap S.heisenberg.π →* Q.L :=
   (S.heisenberg.π.comp (Q.L.comap S.heisenberg.π).subtype).codRestrict _ (fun a => a.property)
 let pU := pA.comp UA
 have hsurj : Function.Surjective pU := by
   intro d
   have hm : S.cubeClassEquiv d ∈ unitCubeClasses (LocalField F q) := by
     rw [← hmap]; exact ⟨d, d.property, rfl⟩
   rw [class_units F q] at hm
   obtain ⟨u, hu⟩ := hm
   refine ⟨u, ?_⟩
   apply Subtype.ext
   apply S.cubeClassEquiv.injective
   change S.cubeClassEquiv (S.heisenberg.π (U u)) = S.cubeClassEquiv d
   rw [S.cube_class, S.coordinate_lift _ _ rfl]
   exact hu
 let f := Q.ωL.toMonoidHom.comp UA
 have hk : pU.ker ≤ f.ker := by
   intro u hu
   have hc : U u ∈ S.heisenberg.C := by
     rw [← S.heisenberg.quotient_kernel]
     change S.heisenberg.π (U u) = 1
     exact congrArg Subtype.val hu
   change Q.ωL (UA u) = 1
   rw [Q.extends_center _ hc]
   exact unit_center_value F ζ hζ q S htame u hc
 let c := pU.liftOfSurjective hsurj ⟨f, hk⟩
 have hcu (u) : c (pU u) = f u := by
   exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
 let corr : Q.L.comap S.heisenberg.π →* ℂˣ := c.comp pA
 have hcorr (a : Q.L.comap S.heisenberg.π) (ha : (a : actualTorus F ζ hζ q) ∈ S.heisenberg.C) : corr a = 1 := by
   have hp : pA a = 1 := by
     apply Subtype.ext
     change S.heisenberg.π a = 1
     change (a : actualTorus F ζ hζ q) ∈ S.heisenberg.π.ker
     rwa [S.heisenberg.quotient_kernel]
   change c (pA a) = 1
   rw [hp, map_one]
 have hcont : Continuous corr := by
   apply continuous_of_continuousAt_one corr
   have hopen : IsOpen {a : Q.L.comap S.heisenberg.π | (a : actualTorus F ζ hζ q) ∈ S.heisenberg.C} :=
     S.heisenberg.center_open.preimage continuous_subtype_val
   have hevent : ∀ᶠ a in nhds (1 : Q.L.comap S.heisenberg.π), corr a = 1 := by
     filter_upwards [hopen.mem_nhds S.heisenberg.C.one_mem] with a ha
     exact hcorr a ha
   simpa using (continuousAt_const (y := (1 : ℂˣ))).congr_of_eventuallyEq hevent
 let corrC : Q.L.comap S.heisenberg.π →ₜ* ℂˣ := ⟨corr, hcont⟩
 let ωnew := Q.ωL * corrC⁻¹
 have hext (a : Q.L.comap S.heisenberg.π) (ha : (a : actualTorus F ζ hζ q) ∈ S.heisenberg.C) :
   ωnew a = S.heisenberg.ω ⟨a, ha⟩ := by
   change Q.ωL a * (corr a)⁻¹ = _
   rw [hcorr a ha, inv_one, mul_one, Q.extends_center a ha]
 let P' : Polarization S.heisenberg := ⟨Q.L, Q.maximal, ωnew, hext⟩
 have hun (u) : ωnew (UA u) = 1 := by
   change Q.ωL (UA u) * (c (pU u))⁻¹ = 1
   rw [hcu]
   exact mul_inv_cancel _
 refine ⟨P', hmap, ?_⟩
 intro h e u y hh
 let ce := S.central e * S.borel.cubeLift y
 have hce : (ce : actualTorus F ζ hζ q) ∈ Q.L.comap S.heisenberg.π := by
   change S.heisenberg.π ce ∈ Q.L
   have hk : S.heisenberg.π ce = 1 := by
     change (ce : actualTorus F ζ hζ q) ∈ S.heisenberg.π.ker
     rw [S.heisenberg.quotient_kernel]; exact ce.property
   rw [hk]; exact Q.L.one_mem
 let ca : Q.L.comap S.heisenberg.π := ⟨ce, hce⟩
 have heq : h = ca * UA u := by
   apply Subtype.ext
   apply Subtype.ext
   change (h.val : ActualCover F ζ hζ q) =
     ((ce : actualTorus F ζ hζ q) : ActualCover F ζ hζ q) *
     (U u : ActualCover F ζ hζ q)
   rw [hh]
   change _ = (((S.central e : actualTorus F ζ hζ q) : ActualCover F ζ hζ q) *
     ((S.borel.cubeLift y : actualTorus F ζ hζ q) : ActualCover F ζ hζ q)) * _
   rw [S.central_actual, S.cube_actual]
   have hc : Commute (S.borel.cubeLift y : actualTorus F ζ hζ q) (U u) :=
     (Subgroup.mem_center_iff.mp (S.heisenberg.central (S.borel.cubeLift y).property) (U u)).symm
   have hc' := congrArg (fun t : actualTorus F ζ hζ q => (t : ActualCover F ζ hζ q)) hc.eq
   simp only [Subgroup.coe_mul, S.cube_actual] at hc'
   change KPPGLLocalCover.A F ζ hζ (Sum.inr q) (y ^ 3) *
     KPPGLLocalCover.A F ζ hζ (Sum.inr q) ((KPTameCompact.unitInclusion F q) u) =
     KPPGLLocalCover.A F ζ hζ (Sum.inr q) ((KPTameCompact.unitInclusion F q) u) *
     KPPGLLocalCover.A F ζ hζ (Sum.inr q) (y ^ 3) at hc'
   rw [mul_assoc, mul_assoc, ← hc']
   rfl
 change (ωnew h : ℂ) = _
 rw [heq, map_mul, hun, mul_one, hext ca ce.property]
 change (S.heisenberg.ω (S.central e * S.borel.cubeLift y) : ℂ) = _
 rw [map_mul, Units.val_mul, S.central_character, S.borel.exceptional_cube]

end DedekindZetaZeroFree.KPTameTransposeLiteral

end

end
