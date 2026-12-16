-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0354
public import DZ436.P0351
public import DZ436.P0349
public import DZ436.P0343

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.FiniteHeisenberg.CenterCharactersAndCommutators
section







open scoped NumberField Classical

open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.TorusFiniteCenterQuotient

noncomputable section

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

open KPGlobalTorusFiniteStages

variable (C : CompatibleModelData F ζ hζ) (L : Level F ζ hζ C)

theorem centerCharacter_cube (z : center F ζ hζ C L) :
    centerCharacter F ζ hζ C L z ^ 3 = 1 := by
  obtain ⟨k, rfl⟩ := phaseToCenter_surjective F ζ hζ C L z
  rw [centerCharacter_phase]
  exact phaseCharacter_cube F ζ hζ C L k

def ordinaryRoots : rootsOfUnity 3 F →* rootsOfUnity 3 ℂ where
  toFun ε := ⟨KPGlobalTorusFunctionData.iota F ζ hζ ε, by
    change KPGlobalTorusFunctionData.iota F ζ hζ ε ^ 3 = 1
    rw [← map_pow]
    have hp : ε ^ 3 = 1 := by apply Subtype.ext; exact ε.property
    rw [hp, map_one]⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' x y := by apply Subtype.ext; exact map_mul _ x y

theorem ordinaryRoots_injective : Function.Injective (ordinaryRoots F ζ hζ) := by
  intro ε δ he
  have hi : KPGlobalTorusFunctionData.iota F ζ hζ ε = KPGlobalTorusFunctionData.iota F ζ hζ δ :=
    congrArg (fun z : rootsOfUnity 3 ℂ => (z : ℂˣ)) he
  have h6 := KPLocalCover.coefficientEmbedding_injective F ζ hζ hi
  exact Subtype.ext (congrArg (fun z : rootsOfUnity 6 F => (z : Fˣ)) h6)

theorem ordinaryRoots_surjective : Function.Surjective (ordinaryRoots F ζ hζ) := by
  letI : Fintype (rootsOfUnity 3 F) := Fintype.ofFinite _
  letI : Fintype (rootsOfUnity 3 ℂ) := Fintype.ofFinite _
  have hF : Nat.card (rootsOfUnity 3 F) = 3 :=
    (hζ.pow (by norm_num : 0 < 12) (by norm_num : 12 = 4 * 3)).card_rootsOfUnity
  have hcard : Fintype.card (rootsOfUnity 3 F) = Fintype.card (rootsOfUnity 3 ℂ) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hF, Complex.card_rootsOfUnity]
  exact ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨ordinaryRoots_injective F ζ hζ, hcard⟩).2

theorem center_eq_cubicCenter : center F ζ hζ C L = cubicCenter F ζ hζ C L := by
  apply le_antisymm _ (cubicCenter_le_center F ζ hζ C L)
  intro z hz
  let cz : center F ζ hζ C L := ⟨z, hz⟩
  let εC : rootsOfUnity 3 ℂ := ⟨centerCharacter F ζ hζ C L cz, centerCharacter_cube F ζ hζ C L cz⟩
  obtain ⟨ε, hε⟩ := ordinaryRoots_surjective F ζ hζ εC
  have hchar : centerCharacter F ζ hζ C L (phaseToCenter F ζ hζ C L (rootPhase F ζ hζ C L ε)) =
      centerCharacter F ζ hζ C L cz := by
    rw [centerCharacter_phase, rootPhase_character]
    exact congrArg (fun t : rootsOfUnity 3 ℂ => (t : ℂˣ)) hε
  have he := centerCharacter_faithful F ζ hζ C L hchar
  exact ⟨ε, congrArg (fun t : center F ζ hζ C L => (t : H F ζ hζ C L)) he⟩

def centerEquiv : rootsOfUnity 3 F ≃* center F ζ hζ C L :=
  (cubicCenterEquiv F ζ hζ C L).trans
    (MulEquiv.subgroupCongr (center_eq_cubicCenter F ζ hζ C L).symm)

instance center_finite : Finite (center F ζ hζ C L) :=
  Finite.of_equiv (rootsOfUnity 3 F) (centerEquiv F ζ hζ C L).toEquiv

instance H_finite : Finite (H F ζ hζ C L) := by
  letI := quotient_finite F ζ hζ C L
  letI : Finite (projection F ζ hζ C L).ker := by
    rw [projection_kernel]
    infer_instance
  letI : Fintype (symplecticQuotient F ζ hζ C L) := Fintype.ofFinite _
  letI : Fintype (projection F ζ hζ C L).ker := Fintype.ofFinite _
  letI : Fintype (H F ζ hζ C L) := Group.fintypeOfKerOfCodom (projection F ζ hζ C L)
  infer_instance

end

end DedekindZetaZeroFree.TorusFiniteCenterQuotient

section

open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.TorusFiniteCenterQuotient
noncomputable section
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
open KPGlobalTorusFiniteStages
variable (C : CompatibleModelData F ζ hζ) (L : Level F ζ hζ C)

theorem centerEquiv_apply (ε : rootsOfUnity 3 F) :
    centerEquiv F ζ hζ C L ε = phaseToCenter F ζ hζ C L (rootPhase F ζ hζ C L ε) := by
  apply Subtype.ext
  rfl

theorem centerEquiv_character (ε : rootsOfUnity 3 F) :
    centerCharacter F ζ hζ C L (centerEquiv F ζ hζ C L ε) =
      KPGlobalTorusFunctionData.iota F ζ hζ ε := by
  rw [centerEquiv_apply, centerCharacter_phase, rootPhase_character]

theorem H_commutator_formula (x y : H F ζ hζ C L) :
    x * y * x⁻¹ * y⁻¹ =
      (centerEquiv F ζ hζ C L (stagePairing F ζ hζ C L
        (projection F ζ hζ C L x) (projection F ζ hζ C L y) ^ 4)).val := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  rw [centerEquiv_apply]
  exact commutator_formula F ζ hζ C L a b

theorem H_commutator_mem (x y : H F ζ hζ C L) :
    x * y * x⁻¹ * y⁻¹ ∈ center F ζ hζ C L := by
  rw [H_commutator_formula]
  exact (centerEquiv F ζ hζ C L _).property

theorem H_commutator_character (x y : H F ζ hζ C L) :
    centerCharacter F ζ hζ C L ⟨x * y * x⁻¹ * y⁻¹, H_commutator_mem F ζ hζ C L x y⟩ =
      KPGlobalTorusFunctionData.iota F ζ hζ (stagePairing F ζ hζ C L
        (projection F ζ hζ C L x) (projection F ζ hζ C L y) ^ 4) := by
  have he : (⟨x * y * x⁻¹ * y⁻¹, H_commutator_mem F ζ hζ C L x y⟩ : center F ζ hζ C L) =
      centerEquiv F ζ hζ C L (stagePairing F ζ hζ C L
        (projection F ζ hζ C L x) (projection F ζ hζ C L y) ^ 4) :=
    Subtype.ext (H_commutator_formula F ζ hζ C L x y)
  rw [he, centerEquiv_character]

end
end DedekindZetaZeroFree.TorusFiniteCenterQuotient

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.FiniteHeisenberg.StagePairing
section






open scoped NumberField Classical commutatorElement
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.TorusFiniteHeisenberg
noncomputable section
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
open KPGlobalTorusFiniteStages TorusFiniteCenterQuotient
variable (C : CompatibleModelData F ζ hζ) (L : Level F ζ hζ C)

local instance : Fintype (symplecticQuotient F ζ hζ C L) :=
  @Fintype.ofFinite _ (quotient_finite F ζ hζ C L)

private theorem root_four (ε : rootsOfUnity 3 F) : ε ^ 4 = ε := by
  have hp : ε ^ 3 = 1 := by apply Subtype.ext; exact ε.property
  rw [pow_succ, hp, one_mul]

private theorem stage_exponent_three (x : symplecticQuotient F ζ hζ C L) : x ^ 3 = 1 := by
  obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective x
  have hd : d.val ^ 3 = 1 := by
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective
      (CubicCharacters.cubes (KPGlobalCubicIdelePairing.Ideles F)) d.val
    rw [← hy, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨y, rfl⟩
  have hd' : d ^ 3 = 1 := Subtype.ext hd
  rw [← QuotientGroup.mk'_apply, ← map_pow, hd', map_one]

 def actualPairing : symplecticQuotient F ζ hζ C L →*
    (symplecticQuotient F ζ hζ C L →* rootsOfUnity 3 ℂ) := by
  let b := stagePairing F ζ hζ C L
  have hb := finite_symplectic F ζ hζ C L
  have h1 (x) : b x 1 = 1 := by
    have hh := hb.2.1 x 1 1
    simpa only [mul_one, mul_eq_left] using hh.symm
  have h2 (y) : b 1 y = 1 := by
    have hh := hb.1 1 1 y
    simpa only [mul_one, mul_eq_left] using hh.symm
  exact
    { toFun := fun x =>
        { toFun := fun y => ordinaryRoots F ζ hζ (b x y ^ 4)
          map_one' := by rw [h1, one_pow, map_one]
          map_mul' := by intro y z; dsimp only [b]; rw [hb.2.1, mul_pow, map_mul] }
      map_one' := by
        apply MonoidHom.ext
        intro y
        change ordinaryRoots F ζ hζ (b 1 y ^ 4) = 1
        rw [h2, one_pow, map_one]
      map_mul' := by
        intro x y
        apply MonoidHom.ext
        intro z
        change ordinaryRoots F ζ hζ (b (x * y) z ^ 4) =
          ordinaryRoots F ζ hζ (b x z ^ 4) * ordinaryRoots F ζ hζ (b y z ^ 4)
        dsimp only [b]
        rw [hb.1, mul_pow, map_mul] }

private theorem actualPairing_injective : Function.Injective (actualPairing F ζ hζ C L) := by
  intro x y he
  have hb := finite_symplectic F ζ hζ C L
  have hn : ∀ z, stagePairing F ζ hζ C L (x / y) z = 1 := by
    intro z
    have hv := congrArg (fun f : symplecticQuotient F ζ hζ C L →* rootsOfUnity 3 ℂ => f z) he
    change ordinaryRoots F ζ hζ (stagePairing F ζ hζ C L x z ^ 4) =
      ordinaryRoots F ζ hζ (stagePairing F ζ hζ C L y z ^ 4) at hv
    have heq := ordinaryRoots_injective F ζ hζ hv
    rw [root_four, root_four] at heq
    have hh := hb.1 (x / y) y z
    rw [div_mul_cancel, heq] at hh
    exact (mul_right_cancel (hh.symm.trans (one_mul _).symm))
  exact div_eq_one.mp (hb.2.2.2 _ hn)

private theorem actualPairing_perfect : Function.Bijective (actualPairing F ζ hζ C L) := by
  let V := symplecticQuotient F ζ hζ C L
  let A := V →* rootsOfUnity 3 ℂ
  letI : Finite V := quotient_finite F ζ hζ C L
  let n := Monoid.exponent V
  letI : NeZero n := ⟨Monoid.exponent_ne_zero_of_finite⟩
  letI : HasEnoughRootsOfUnity ℂ n := HasEnoughRootsOfUnity.of_card_le
    (by rw [Complex.card_rootsOfUnity])
  have hcard : Nat.card (V →* ℂˣ) = Nat.card V :=
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity V ℂ
  let φ : A → V →* ℂˣ := fun f => (rootsOfUnity 3 ℂ).subtype.comp f
  have hφ : Function.Injective φ := by
    intro f g he
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun h : V →* ℂˣ => h x) he
  letI : Finite (V →* ℂˣ) := Finite.of_equiv V
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity V ℂ).some.toEquiv.symm
  letI : Finite A := Finite.of_injective φ hφ
  letI : Fintype A := Fintype.ofFinite _
  have hle : Fintype.card A ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← hcard]
    exact Nat.card_le_card_of_injective φ hφ
  refine ⟨actualPairing_injective F ζ hζ C L, ?_⟩
  by_contra hn
  have hh := Fintype.card_lt_of_injective_not_surjective (actualPairing F ζ hζ C L)
    (actualPairing_injective F ζ hζ C L) hn
  exact (not_lt_of_ge hle) hh

theorem actual_finite_heisenberg :
    ∃ T : FinitePolarization.HeisenbergData
        (H F ζ hζ C L) (symplecticQuotient F ζ hζ C L),
      ∃ hC : T.C = center F ζ hζ C L,
        T.π = projection F ζ hζ C L ∧
        (∀ z : T.C, T.ω z = centerCharacter F ζ hζ C L
          ⟨z.val, hC ▸ z.property⟩) ∧
        ∀ x y, T.pairing x y = ordinaryRoots F ζ hζ
          (stagePairing F ζ hζ C L x y ^ 4) := by
  let T : FinitePolarization.HeisenbergData (H F ζ hζ C L) (symplecticQuotient F ζ hζ C L) :=
    { C := center F ζ hζ C L
      central := center_central F ζ hζ C L
      π := projection F ζ hζ C L
      quotient_surjective := projection_surjective F ζ hζ C L
      quotient_kernel := projection_kernel F ζ hζ C L
      exponent_three := stage_exponent_three F ζ hζ C L
      ω := centerCharacter F ζ hζ C L
      faithful := centerCharacter_faithful F ζ hζ C L
      pairing := actualPairing F ζ hζ C L
      alternating := by
        intro x
        change ordinaryRoots F ζ hζ (stagePairing F ζ hζ C L x x ^ 4) = 1
        rw [(finite_symplectic F ζ hζ C L).2.2.1, one_pow, map_one]
      perfect := actualPairing_perfect F ζ hζ C L
      commutator_mem := H_commutator_mem F ζ hζ C L
      commutator_pairing := H_commutator_character F ζ hζ C L }
  exact ⟨T, rfl, rfl, (by intro z; rfl), (by intro x y; rfl)⟩

end
end DedekindZetaZeroFree.TorusFiniteHeisenberg

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.Cusps.BoundedShapeFrequencyGap
section







noncomputable section
open scoped Classical

namespace DedekindZetaZeroFree
namespace KPCuspFrequencyGap

abbrev Euclidean (d : ℕ) := EuclideanSpace ℂ (Fin d)

def coordinates (d : ℕ) : Euclidean d ≃ₗ[ℝ] (Fin d → ℂ) :=
  WithLp.linearEquiv 2 ℝ (Fin d → ℂ)

def shapeEnergy {d : ℕ} (b : KPCuspLogShape.hyperplane d) (ξ : Euclidean d) : ℝ :=
  ∑ i, Real.exp (2 * (b : Fin d → ℝ) i) * ‖coordinates d ξ i‖ ^ 2

def horizontalEnergy {d : ℕ} (t : ℝ) (b : KPCuspLogShape.hyperplane d)
    (ξ : Euclidean d) : ℝ :=
  4 * Real.pi ^ 2 * Real.exp (2 * t) * shapeEnergy b ξ

def horizontalLaplacian {d : ℕ} (t : ℝ) (b : KPCuspLogShape.hyperplane d)
    (f : (Fin d → ℂ) → ℂ) (y : Fin d → ℂ) : ℂ :=
  -∑ i, (Real.exp (2 * (t + (b : Fin d → ℝ) i)) : ℂ) *
    (fderiv ℝ (fun x => fderiv ℝ f x (Pi.single i 1)) y (Pi.single i 1) +
      fderiv ℝ (fun x => fderiv ℝ f x (Pi.single i Complex.I)) y
        (Pi.single i Complex.I))

theorem uniform_shortest_frequency (d : ℕ) (L : Submodule ℤ (Euclidean d))
    [DiscreteTopology L] [IsZLattice ℝ L]
    (B : Set (KPCuspLogShape.hyperplane d)) (hB : IsCompact B) :
    ∃ c : ℝ, 0 < c ∧ ∀ b ∈ B, ∀ ξ : PoissonArch.dualLattice L,
      (ξ : Euclidean d) ≠ 0 → c ≤ shapeEnergy b ξ := by
  classical

  haveI : DiscreteTopology (PoissonArch.dualLattice L) := inferInstance
  have h0mem : ({0} : Set (PoissonArch.dualLattice L)) ∈ nhds (0 : PoissonArch.dualLattice L) :=
    (isOpen_discrete _).mem_nhds (Set.mem_singleton 0)
  obtain ⟨ε, hεpos, hε⟩ := Metric.mem_nhds_iff.mp h0mem
  have hnorm : ∀ ξ : PoissonArch.dualLattice L,
      (ξ : Euclidean d) ≠ 0 → ε ≤ ‖(ξ : Euclidean d)‖ := by
    intro ξ hξ
    by_contra hlt
    rw [not_le] at hlt
    have hmem : ξ ∈ Metric.ball (0 : PoissonArch.dualLattice L) ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      simpa using hlt
    have h0 : ξ = 0 := by
      have := hε hmem
      simpa using this
    exact hξ (by simpa [h0])

  have hbound : ∀ i : Fin d, ∃ m : ℝ, ∀ b ∈ B, m ≤ (b : Fin d → ℝ) i := by
    intro i
    have hc : Continuous (fun b : KPCuspLogShape.hyperplane d => (b : Fin d → ℝ) i) :=
      (continuous_apply i).comp continuous_subtype_val
    obtain ⟨mm, hmm⟩ := (hB.image hc).bddBelow
    exact ⟨mm, fun b hb => hmm ⟨b, hb, rfl⟩⟩
  choose m hm using hbound
  set M : ℝ := ∑ i, |m i| with hM
  have hbge : ∀ b ∈ B, ∀ i, -M ≤ (b : Fin d → ℝ) i := by
    intro b hb i
    have h1 : m i ≤ (b : Fin d → ℝ) i := hm i b hb
    have h2 : -|m i| ≤ m i := neg_abs_le _
    have h3 : |m i| ≤ M := by
      rw [hM]
      exact Finset.single_le_sum (fun j _ => abs_nonneg (m j)) (Finset.mem_univ i)
    linarith
  refine ⟨Real.exp (-2 * M) * ε ^ 2, ?_, ?_⟩
  · have := Real.exp_pos (-2 * M)
    positivity
  · intro b hb ξ hξ
    have hsum : shapeEnergy b ξ =
        ∑ i, Real.exp (2 * (b : Fin d → ℝ) i) * ‖(ξ : Euclidean d) i‖ ^ 2 := rfl
    rw [hsum]
    calc Real.exp (-2 * M) * ε ^ 2
        ≤ Real.exp (-2 * M) * ‖(ξ : Euclidean d)‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          exact pow_le_pow_left₀ (le_of_lt hεpos) (hnorm ξ hξ) 2
      _ = Real.exp (-2 * M) * ∑ i, ‖(ξ : Euclidean d) i‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
      _ = ∑ i, Real.exp (-2 * M) * ‖(ξ : Euclidean d) i‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ ∑ i, Real.exp (2 * (b : Fin d → ℝ) i) * ‖(ξ : Euclidean d) i‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          apply Real.exp_le_exp.mpr
          have := hbge b hb i
          linarith

section Cusp
variable {F : Type} [Field F] [NumberField F]
variable {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable (S : Subgroup (KPCuspArithmetic.PGL2 F))
variable (D : KPCuspCharts.ParabolicData F S) (ρ : S →* rootsOfUnity 3 F)

def kernelEuclideanLattice : Submodule ℤ (Euclidean (KPCuspLogShape.dimension F)) :=
  ((KPCuspCharts.translationLattice F
    (KPCuspGenuineMonodromy.kernelLattice S D ρ)).toIntSubmodule).map
      ((coordinates (KPCuspLogShape.dimension F)).symm.toLinearMap.restrictScalars ℤ)

abbrev Frequency := PoissonArch.dualLattice (kernelEuclideanLattice S D ρ)

def fourierCharacter (ξ : Euclidean (KPCuspLogShape.dimension F))
    (y : KPCuspCharts.Horizontal F) : ℂ :=
  Complex.exp ((2 * Real.pi * inner ℝ ξ
    ((coordinates (KPCuspLogShape.dimension F)).symm y) : ℝ) * Complex.I)

 def exponentLinear (ξ : Euclidean (KPCuspLogShape.dimension F)) :
    KPCuspCharts.Horizontal F →L[ℝ] ℂ :=
  (Complex.ofRealCLM.comp ((innerSL ℝ ξ).comp ((coordinates _).symm.toLinearMap.toContinuousLinearMap))).smulRight ((2 * Real.pi : ℂ) * Complex.I)
private theorem exponent_apply (ξ : Euclidean (KPCuspLogShape.dimension F)) (y : KPCuspCharts.Horizontal F) :
    exponentLinear ξ y = (2 * Real.pi * inner ℝ ξ ((coordinates _).symm y) : ℝ) * Complex.I := by
  change ((inner ℝ ξ ((coordinates _).symm y) : ℝ) : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) = _
  push_cast
  ring
private theorem fourier_deriv (ξ : Euclidean (KPCuspLogShape.dimension F)) (y : KPCuspCharts.Horizontal F) :
    fderiv ℝ (fourierCharacter ξ) y = fourierCharacter ξ y • exponentLinear ξ := by
  have he : (fun x => Complex.exp (exponentLinear ξ x)) = fourierCharacter (F := F) ξ := by
    funext x; rw [exponent_apply]; rfl
  have hh := ((exponentLinear ξ).hasFDerivAt (x := y)).cexp.fderiv
  rw [he] at hh
  rw [show Complex.exp (exponentLinear ξ y) = fourierCharacter ξ y from congrFun he y] at hh
  exact hh
private theorem fourier_second (ξ : Euclidean (KPCuspLogShape.dimension F)) (v y : KPCuspCharts.Horizontal F) :
    fderiv ℝ (fun x => fderiv ℝ (fourierCharacter ξ) x v) y v =
      fourierCharacter ξ y * (exponentLinear ξ v)^2 := by
  simp_rw [fourier_deriv, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hh := (((exponentLinear ξ).hasFDerivAt (x := y)).cexp).mul_const (exponentLinear ξ v)
  have he : (fun x => Complex.exp (exponentLinear ξ x)) = fourierCharacter (F := F) ξ := by
    funext x; rw [exponent_apply]; rfl
  change HasFDerivAt (fun x => (fun x => Complex.exp (exponentLinear ξ x)) x * exponentLinear ξ v) _ y at hh
  rw [he] at hh
  rw [show Complex.exp (exponentLinear ξ y) = fourierCharacter ξ y from congrFun he y] at hh
  rw [hh.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring
private theorem exponent_single (ξ : Euclidean (KPCuspLogShape.dimension F)) (i : Fin (KPCuspLogShape.dimension F)) (z : ℂ) :
    exponentLinear ξ (Pi.single i z) =
      (2 * Real.pi : ℂ) * Complex.I * ((star (coordinates _ ξ i) * z).re : ℝ) := by
  rw [exponent_apply]
  simp_rw [PiLp.inner_apply (𝕜 := ℝ)]
  push_cast
  have hs : ∀ j, ((coordinates (KPCuspLogShape.dimension F)).symm (Pi.single i z)).ofLp j = (Pi.single i z : KPCuspCharts.Horizontal F) j := by intro j; rfl
  simp only [hs, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp only [if_true]
    rw [real_inner_eq_re_inner ℂ]
    simp only [RCLike.inner_apply]
    change 2 * (Real.pi : ℂ) * ((z * star (coordinates _ ξ i)).re : ℝ) * Complex.I = _
    rw [mul_comm z]
    ring
  · intro b hb hbi
    simp [hbi]
  · simp
private theorem eigen_test (t : ℝ) (b : KPCuspCharts.Shape F)
    (ξ : Euclidean (KPCuspLogShape.dimension F)) (y : KPCuspCharts.Horizontal F) :
    horizontalLaplacian t b (fourierCharacter ξ) y =
      (horizontalEnergy t b ξ : ℂ) * fourierCharacter ξ y := by
  unfold horizontalLaplacian horizontalEnergy shapeEnergy
  simp_rw [fourier_second, exponent_single]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, sub_zero,
    zero_sub, neg_neg, Complex.I_sq]
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show 2 * (t + (b : Fin _ → ℝ) i) = 2 * t + 2 * (b : Fin _ → ℝ) i by ring,
    Real.exp_add, Complex.ofReal_mul]
  rw [show (‖coordinates _ ξ i‖ : ℂ)^2 = (Complex.normSq (coordinates _ ξ i) : ℝ) from by
    rw [← Complex.ofReal_pow, Complex.sq_norm]]
  simp only [Complex.normSq_apply]
  simp only [show ∀ z : ℂ, (star z).re = z.re from fun z => rfl,
    show ∀ z : ℂ, (star z).im = -z.im from fun z => rfl, neg_neg]
  change -((Real.exp (2*t) : ℂ) * (Real.exp (2 * (b : Fin _ → ℝ) i) : ℂ) *
    (fourierCharacter ξ y * ((2 * (Real.pi : ℂ) * Complex.I * (coordinates _ ξ i).re)^2) +
      fourierCharacter ξ y * ((2 * (Real.pi : ℂ) * Complex.I * (coordinates _ ξ i).im)^2))) = _
  simp only [mul_pow, Complex.I_sq]
  push_cast
  ring

def allowedFrequency (ξ : Frequency S D ρ) : Prop :=
  ∀ x : D.L, fourierCharacter (ξ : Euclidean (KPCuspLogShape.dimension F))
    (KPCuspCharts.embedding F x) =
      (KPCuspGenuineMonodromy.chi F ζ hζ
        (ρ (D.inclusion (Multiplicative.ofAdd x))) : ℂ)

 lemma fourierCharacter_add (ξ : Euclidean (KPCuspLogShape.dimension F))
    (x y : KPCuspCharts.Horizontal F) :
    fourierCharacter (F := F) ξ (x + y) =
      fourierCharacter (F := F) ξ x * fourierCharacter (F := F) ξ y := by
  unfold fourierCharacter
  rw [map_add, inner_add_right]
  rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

 lemma fourierCharacter_translation (ξ : Frequency S D ρ) (v : KPCuspCharts.Horizontal F)
    (hv : v ∈ KPCuspCharts.translationLattice F
      (KPCuspGenuineMonodromy.kernelLattice S D ρ)) :
    fourierCharacter (F := F) (ξ : Euclidean (KPCuspLogShape.dimension F)) v = 1 := by
  obtain ⟨x, hx, hxv⟩ := AddSubgroup.mem_map.mp hv
  subst hxv
  set w := (coordinates (KPCuspLogShape.dimension F)).symm (KPCuspCharts.embedding F x) with hwdef
  have hw : w ∈ kernelEuclideanLattice S D ρ := by
    rw [kernelEuclideanLattice]
    exact Submodule.mem_map.mpr ⟨KPCuspCharts.embedding F x,
      AddSubgroup.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩
  have hmem : (ξ : Euclidean (KPCuspLogShape.dimension F)) ∈
      LinearMap.BilinForm.dualSubmodule (innerₗ (Euclidean (KPCuspLogShape.dimension F)))
        (kernelEuclideanLattice S D ρ) := ξ.property
  have hdual : inner ℝ (ξ : Euclidean (KPCuspLogShape.dimension F)) w ∈ (1 : Submodule ℤ ℝ) := by
    have h := (LinearMap.BilinForm.mem_dualSubmodule
      (B := innerₗ (Euclidean (KPCuspLogShape.dimension F)))).mp hmem w hw
    simpa using h
  obtain ⟨n, hn⟩ := Submodule.mem_one.mp hdual
  have hn' : (n : ℝ) = inner ℝ (ξ : Euclidean (KPCuspLogShape.dimension F)) w := hn
  have hmain : fourierCharacter (F := F) (ξ : Euclidean (KPCuspLogShape.dimension F))
      (KPCuspCharts.embedding F x) =
      Complex.exp ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
    unfold fourierCharacter
    rw [← hn']
    congr 1
    push_cast
    ring
  rw [hmain, Complex.exp_int_mul_two_pi_mul_I]

def torusMode (ξ : Frequency S D ρ) :
    KPCuspGenuineMonodromy.KernelTorus S D ρ → ℂ :=
  Quotient.lift (fourierCharacter (F := F) (ξ : Euclidean (KPCuspLogShape.dimension F)))
    (by
      intro a b hab
      have hab' : -a + b ∈ KPCuspCharts.translationLattice F
          (KPCuspGenuineMonodromy.kernelLattice S D ρ) :=
        QuotientAddGroup.leftRel_apply.mp hab
      have hb : b = a + (-a + b) := by abel
      rw [hb, fourierCharacter_add, fourierCharacter_translation S D ρ ξ (-a + b) hab', mul_one])

def constantSections (V : Submodule ℂ ℂ) :
    Submodule ℂ (KPCuspGenuineMonodromy.KernelTorus S D ρ → ℂ) where
  carrier := {f | f ∈ KPCuspGenuineMonodromy.torusSections
    (ζ := ζ) (hζ := hζ) S D ρ V ∧ ∀ z, f z = f 0}
  zero_mem' := ⟨Submodule.zero_mem _, by intro z; simp⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨Submodule.add_mem _ hf.1 hg.1,
      by intro z; rw [Pi.add_apply, Pi.add_apply, hf.2 z, hg.2 z]⟩
  smul_mem' := by
    intro a f hf
    exact ⟨Submodule.smul_mem _ a hf.1,
      by intro z; rw [Pi.smul_apply, Pi.smul_apply, hf.2 z]⟩

private theorem character_add (ξ : Euclidean (KPCuspLogShape.dimension F)) (x y : KPCuspCharts.Horizontal F) :
    fourierCharacter ξ (x+y) = fourierCharacter ξ x * fourierCharacter ξ y := by
  unfold fourierCharacter
  rw [map_add, inner_add_right]
  rw [mul_add]
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]
private theorem character_zero (ξ : Euclidean (KPCuspLogShape.dimension F)) :
    fourierCharacter ξ (0 : KPCuspCharts.Horizontal F) = 1 := by
  simp [fourierCharacter]
private theorem mode_lift (ξ : Frequency S D ρ) (y : KPCuspCharts.Horizontal F) :
    torusMode S D ρ ξ (QuotientAddGroup.mk y) = fourierCharacter ξ y := rfl
set_option maxHeartbeats 600000 in
private theorem mode_equiv_test (V : Submodule ℂ ℂ) (ξ : Frequency S D ρ) (a : ℂ) :
    (fun z => a * torusMode S D ρ ξ z) ∈
      KPCuspGenuineMonodromy.torusSections (ζ := ζ) (hζ := hζ) S D ρ V ↔
      a ∈ V ∧ (a = 0 ∨ allowedFrequency (ζ := ζ) (hζ := hζ) S D ρ ξ) := by
  constructor
  · rintro ⟨hV, htrans⟩
    have ha : a ∈ V := by
      have hh := hV (QuotientAddGroup.mk (0 : KPCuspCharts.Horizontal F))
      change a * torusMode S D ρ ξ (QuotientAddGroup.mk (0 : KPCuspCharts.Horizontal F)) ∈ V at hh
      simpa only [mode_lift, character_zero, mul_one] using hh
    refine ⟨ha, ?_⟩
    by_cases haz : a = 0
    · exact Or.inl haz
    · refine Or.inr ?_
      intro x
      have hh := htrans x 0
      simp only [mode_lift, zero_add, character_zero, mul_one] at hh
      exact (mul_left_cancel₀ haz (by simpa [mul_comm] using hh))
  · rintro ⟨ha, haz | hallowed⟩
    · subst a
      have hz : (fun z => (0 : ℂ) * torusMode S D ρ ξ z) = 0 := by funext z; exact zero_mul _
      rw [hz]
      exact Submodule.zero_mem _
    · constructor
      · intro z
        induction z using Quotient.inductionOn with
        | h y =>
          change a * torusMode S D ρ ξ (QuotientAddGroup.mk y) ∈ V
          rw [mode_lift, mul_comm]
          exact V.smul_mem (fourierCharacter (F := F) (ξ : Euclidean (KPCuspLogShape.dimension F)) y) ha
      · intro x y
        simp only [mode_lift, character_add, hallowed x]
        ring
private theorem zero_mode_test (V : Submodule ℂ ℂ) (f : constantSections (ζ := ζ) (hζ := hζ) S D ρ V) z :
    f.val z = f.val 0 * torusMode S D ρ 0 z := by
  induction z using Quotient.inductionOn with
  | h y => simp [mode_lift, fourierCharacter, f.property.2]
private theorem zero_holonomy_test (V : Submodule ℂ ℂ) (h : ∃ x : D.L,
    KPCuspGenuineMonodromy.chi F ζ hζ (ρ (D.inclusion (Multiplicative.ofAdd x))) ≠ 1) :
    constantSections (ζ := ζ) (hζ := hζ) S D ρ V = ⊥ := by
  obtain ⟨x, hx⟩ := h
  apply le_antisymm _ bot_le
  intro f hf
  change f = 0
  funext z
  have hh := hf.1.2 x 0
  simp only [hf.2] at hh
  have hchi : (KPCuspGenuineMonodromy.chi F ζ hζ (ρ (D.inclusion (Multiplicative.ofAdd x))) : ℂ) ≠ 1 := by
    intro h; apply hx; exact Units.ext h
  have hz : f 0 = 0 := by
    have he : ((KPCuspGenuineMonodromy.chi F ζ hζ (ρ (D.inclusion (Multiplicative.ofAdd x))) : ℂ) - 1) * f 0 = 0 := by linear_combination -hh
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hchi)
  exact (hf.2 z).trans hz

 def evalConstant (V : Submodule ℂ ℂ) : constantSections (ζ := ζ) (hζ := hζ) S D ρ V →ₗ[ℂ] ℂ where
  toFun f := f.val 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private theorem eval_injective (V : Submodule ℂ ℂ) : Function.Injective (evalConstant (ζ := ζ) (hζ := hζ) S D ρ V) := by
  intro f g h
  apply Subtype.ext
  funext z
  exact (f.property.2 z).trans (h.trans (g.property.2 z).symm)
 def scalarAction (V : Submodule ℂ ℂ) : S →* (constantSections (ζ := ζ) (hζ := hζ) S D ρ V ≃ₗ[ℂ]
    constantSections (ζ := ζ) (hζ := hζ) S D ρ V) where
  toFun s := LinearEquiv.smulOfUnit (KPCuspGenuineMonodromy.chi F ζ hζ (ρ s))
  map_one' := by
    ext f z
    change (KPCuspGenuineMonodromy.chi F ζ hζ (ρ 1) : ℂ) * f.val z = f.val z
    simp
  map_mul' s t := by
    ext f z
    change (KPCuspGenuineMonodromy.chi F ζ hζ (ρ (s*t)) : ℂ) * f.val z =
      (KPCuspGenuineMonodromy.chi F ζ hζ (ρ s) : ℂ) *
        ((KPCuspGenuineMonodromy.chi F ζ hζ (ρ t) : ℂ) * f.val z)
    simp [mul_assoc]
private theorem scalar_ker (V : Submodule ℂ ℂ) : D.ratio.ker ≤ (scalarAction (ζ := ζ) (hζ := hζ) S D ρ V).ker := by
  intro s hs
  rw [← D.exact] at hs
  obtain ⟨x, rfl⟩ := hs
  apply LinearEquiv.ext
  intro f
  apply Subtype.ext
  funext z
  have heq := f.property.1.2 x.toAdd (0 : KPCuspCharts.Horizontal F)
  change (KPCuspGenuineMonodromy.chi F ζ hζ (ρ (D.inclusion x)) : ℂ) * f.val z = f.val z
  have hc := f.property.2
  change f.val _ = (KPCuspGenuineMonodromy.chi F ζ hζ (ρ (D.inclusion x)) : ℂ) * f.val _ at heq
  simpa only [hc, zero_add] using heq.symm

structure ConstantLocalSystem (V : Submodule ℂ ℂ)
    (O : KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ) S D ρ V) where
  finiteDimensional : FiniteDimensional ℂ (constantSections (ζ := ζ) (hζ := hζ) S D ρ V)
  rank_le_one : Module.finrank ℂ (constantSections (ζ := ζ) (hζ := hζ) S D ρ V) ≤ 1
  transport : D.E →* (constantSections (ζ := ζ) (hζ := hζ) S D ρ V ≃ₗ[ℂ]
    constantSections (ζ := ζ) (hζ := hζ) S D ρ V)
  transition_formula : ∀ (s : S)
    (f : constantSections (ζ := ζ) (hζ := hζ) S D ρ V) z,
    (transport (D.ratio s) f).val z =
      (KPCuspGenuineMonodromy.chi F ζ hζ (ρ s) : ℂ) * f.val (O.monodromy s⁻¹ z)
  unitary : ∀ u (f : constantSections (ζ := ζ) (hζ := hζ) S D ρ V),
    ‖(transport u f).val 0‖ = ‖f.val 0‖
  locally_constant : ∀ u (f : constantSections (ζ := ζ) (hζ := hζ) S D ρ V),
    IsLocallyConstant (fun _ : KPCuspCharts.Shape F => transport u f)
  translation_trivial : ∀ (x : D.L)
    (f : constantSections (ζ := ζ) (hζ := hζ) S D ρ V),
    transport (D.ratio (D.inclusion (Multiplicative.ofAdd x))) f = f

private theorem constantSystem_test (V : Submodule ℂ ℂ)
    (O : KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ) S D ρ V) :
    Nonempty (ConstantLocalSystem (ζ := ζ) (hζ := hζ) S D ρ V O) := by
  let ev := evalConstant (ζ := ζ) (hζ := hζ) S D ρ V
  letI := FiniteDimensional.of_injective ev (eval_injective S D ρ V)
  let α := scalarAction (ζ := ζ) (hζ := hζ) S D ρ V
  let τ := MonoidHom.liftOfSurjective D.ratio D.surjective ⟨α, scalar_ker S D ρ V⟩
  have ht : ∀ s, τ (D.ratio s) = α s := by
    intro s
    exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  refine ⟨{ finiteDimensional := inferInstance
            rank_le_one := ?_
            transport := τ
            transition_formula := ?_
            unitary := ?_
            locally_constant := fun u f => IsLocallyConstant.const _
            translation_trivial := ?_ }⟩
  · simpa using (LinearMap.finrank_le_finrank_of_injective (eval_injective (ζ := ζ) (hζ := hζ) S D ρ V))
  · intro s f z
    rw [ht]
    change (KPCuspGenuineMonodromy.chi F ζ hζ (ρ s) : ℂ) * f.val z = _
    rw [f.property.2 z, f.property.2 (O.monodromy s⁻¹ z)]
  · intro u f
    obtain ⟨s, rfl⟩ := D.surjective u
    rw [ht]
    change ‖(KPCuspGenuineMonodromy.chi F ζ hζ (ρ s) : ℂ) * f.val 0‖ = _
    rw [norm_mul]
    have hp : (KPCuspGenuineMonodromy.chi F ζ hζ (ρ s) : ℂ) ^ 3 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow]
      have hpow : ρ s ^ 3 = 1 := by
        apply Subtype.ext
        exact (ρ s).property
      rw [hpow, map_one, Units.val_one]
    rw [Complex.norm_eq_one_of_pow_eq_one hp (by norm_num), one_mul]
  · intro x f
    have hx : D.ratio (D.inclusion (Multiplicative.ofAdd x)) = 1 := by
      change D.inclusion (Multiplicative.ofAdd x) ∈ D.ratio.ker
      rw [← D.exact]
      exact ⟨_, rfl⟩
    rw [hx, map_one]
    rfl

private theorem triple_kernel (x : D.L) : (3 : ℤ) • (x : F) ∈ KPCuspGenuineMonodromy.kernelLattice S D ρ := by
  refine ⟨D.L.zsmul_mem x.property 3, ?_⟩
  intro hx
  have he : (⟨(3 : ℤ) • (x : F), hx⟩ : D.L) = (3 : ℤ) • x := rfl
  rw [he]
  change ρ (D.inclusion ((Multiplicative.ofAdd x) ^ (3 : ℤ))) = 1
  rw [map_zpow, map_zpow]
  change ρ (D.inclusion (Multiplicative.ofAdd x)) ^ (3 : ℕ) = 1
  apply Subtype.ext
  exact (ρ (D.inclusion (Multiplicative.ofAdd x))).property
private theorem kernel_horiz_full (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (G : KPCuspCharts.ChartOutput F hF S D) :
    ∃ hd : DiscreteTopology (KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice S D ρ)).toIntSubmodule,
    letI := hd; IsZLattice ℝ (KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice S D ρ)).toIntSubmodule := by
  obtain ⟨hd, hf⟩ := G.lattice
  letI := hd
  letI := hf
  have hle : KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice S D ρ) ≤
      KPCuspCharts.translationLattice F D.L := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx.1, rfl⟩
  letI : DiscreteTopology (KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice S D ρ)).toIntSubmodule := DiscreteTopology.of_subset hd hle
  refine ⟨inferInstance, ⟨?_⟩⟩
  apply top_le_iff.mp
  rw [← IsZLattice.span_top (K := ℝ) (L := (KPCuspCharts.translationLattice F D.L).toIntSubmodule)]
  apply Submodule.span_le.mpr
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hm : (3 : ℤ) • KPCuspCharts.embedding F x ∈
      KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice S D ρ) := by
    refine ⟨(3 : ℤ) • x, triple_kernel S D ρ ⟨x,hx⟩, ?_⟩
    exact map_zsmul _ _ _
  have hs := Submodule.subset_span (R := ℝ) hm
  have hh := Submodule.smul_mem (Submodule.span ℝ (KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice S D ρ) : Set (KPCuspCharts.Horizontal F))) (1/3 : ℝ) hs
  rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul] at hh
  norm_num at hh
  exact hh
private theorem kernel_euclidean_full (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (G : KPCuspCharts.ChartOutput F hF S D) :
    ∃ hd : DiscreteTopology (kernelEuclideanLattice S D ρ), letI := hd; IsZLattice ℝ (kernelEuclideanLattice S D ρ) := by
  obtain ⟨hd, hf⟩ := kernel_horiz_full S D ρ hF G
  letI := hd
  letI := hf
  let e := (coordinates (KPCuspLogShape.dimension F)).toContinuousLinearEquiv
  have he : kernelEuclideanLattice S D ρ =
      ZLattice.comap ℝ (KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice S D ρ)).toIntSubmodule e.toLinearMap := by
    ext y
    constructor
    · rintro ⟨z, hz, hzy⟩
      change e y ∈ (KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice S D ρ)).toIntSubmodule
      subst y
      exact hz
    · intro hy
      exact ⟨e y, hy, (coordinates _).symm_apply_apply y⟩
  rw [he]
  exact ⟨inferInstance, inferInstance⟩

 def linearScale (u : Fˣ) : Euclidean (KPCuspLogShape.dimension F) →ₗ[ℝ] Euclidean (KPCuspLogShape.dimension F) where
  toFun x := (coordinates _).symm (fun i => star (KPCuspCharts.embedding F (u : F) i) * coordinates _ x i)
  map_add' x y := by
    ext i
    change star (KPCuspCharts.embedding F (u : F) i) * (coordinates _ (x+y) i) =
      star (KPCuspCharts.embedding F (u : F) i) * coordinates _ x i + star (KPCuspCharts.embedding F (u : F) i) * coordinates _ y i
    simp [mul_add]
  map_smul' a x := by
    ext i
    change star (KPCuspCharts.embedding F (u : F) i) * (coordinates _ (a • x) i) =
      a • (star (KPCuspCharts.embedding F (u : F) i) * coordinates _ x i)
    simp [mul_comm, mul_left_comm]
private theorem scale_pair (u : Fˣ) (ξ : Euclidean (KPCuspLogShape.dimension F)) (y : KPCuspCharts.Horizontal F) :
    inner ℝ (linearScale u ξ) ((coordinates _).symm y) =
      inner ℝ ξ ((coordinates _).symm (fun i => KPCuspCharts.embedding F (u : F) i * y i)) := by
  simp only [PiLp.inner_apply (𝕜 := ℝ)]
  apply Finset.sum_congr rfl
  intro i hi
  change inner ℝ (star (KPCuspCharts.embedding F (u : F) i) * coordinates _ ξ i) (y i) =
    inner ℝ (coordinates _ ξ i) (KPCuspCharts.embedding F (u : F) i * y i)
  simp_rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  change (y i * star (star (KPCuspCharts.embedding F (u : F) i) * coordinates _ ξ i)).re =
    ((KPCuspCharts.embedding F (u : F) i * y i) * star (coordinates _ ξ i)).re
  simp [mul_comm, mul_left_comm, mul_assoc]
 theorem scale_mul (u v : Fˣ) (ξ : Euclidean (KPCuspLogShape.dimension F)) :
    linearScale (u*v) ξ = linearScale u (linearScale v ξ) := by
  ext i
  change star (KPCuspCharts.embedding F ((u*v : Fˣ) : F) i) * coordinates _ ξ i =
    star (KPCuspCharts.embedding F (u : F) i) * (star (KPCuspCharts.embedding F (v : F) i) * coordinates _ ξ i)
  simp [KPCuspCharts.embedding, mul_assoc]
 theorem scale_one (ξ : Euclidean (KPCuspLogShape.dimension F)) : linearScale (1 : Fˣ) ξ = ξ := by
  ext i
  change star (KPCuspCharts.embedding F (1 : F) i) * coordinates _ ξ i = coordinates _ ξ i
  simp [KPCuspCharts.embedding]
 theorem scale_dual (V : Submodule ℂ ℂ)
    (O : KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ) S D ρ V)
    (s : S) (ξ : Frequency S D ρ) : linearScale (D.ratio s : Fˣ) ξ ∈ Frequency S D ρ := by
  apply (LinearMap.BilinForm.mem_dualSubmodule _).mpr
  intro y hy
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨x, hx, rfl⟩ := hz
  change inner ℝ (linearScale (D.ratio s : Fˣ) ξ) ((coordinates _).symm (KPCuspCharts.embedding F x)) ∈ (1 : Submodule ℤ ℝ)
  rw [scale_pair]
  apply (LinearMap.BilinForm.mem_dualSubmodule _).mp ξ.property
  apply Submodule.mem_map.mpr
  refine ⟨KPCuspCharts.embedding F (((D.ratio s : Fˣ) : F) * x), ?_, ?_⟩
  · exact ⟨_, O.stable s ⟨x,hx⟩, rfl⟩
  · change (coordinates _).symm (KPCuspCharts.embedding F (((D.ratio s : Fˣ) : F) * x)) =
      (coordinates _).symm (fun i => KPCuspCharts.embedding F ((D.ratio s : Fˣ) : F) i * KPCuspCharts.embedding F x i)
    congr 1
    funext i
    simp [KPCuspCharts.embedding]
 def dualScale (V : Submodule ℂ ℂ)
    (O : KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ) S D ρ V) (s : S) :
    AddAut (Frequency S D ρ) where
  toFun ξ := ⟨linearScale (D.ratio s : Fˣ) ξ, scale_dual S D ρ V O s ξ⟩
  invFun ξ := ⟨linearScale (D.ratio s⁻¹ : Fˣ) ξ, scale_dual S D ρ V O s⁻¹ ξ⟩
  left_inv ξ := by
    apply Subtype.ext
    change linearScale (D.ratio s⁻¹ : Fˣ) (linearScale (D.ratio s : Fˣ) ξ) = ξ
    rw [← scale_mul]
    simp only [map_inv, Subgroup.coe_inv, inv_mul_cancel]
    exact scale_one _
  right_inv ξ := by
    apply Subtype.ext
    change linearScale (D.ratio s : Fˣ) (linearScale (D.ratio s⁻¹ : Fˣ) ξ) = ξ
    rw [← scale_mul]
    simp only [map_inv, Subgroup.coe_inv, mul_inv_cancel]
    exact scale_one _
  map_add' ξ η := by apply Subtype.ext; exact (linearScale _).map_add _ _
 def frequencyTransport (V : Submodule ℂ ℂ)
    (O : KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ) S D ρ V) :
    S →* Multiplicative (AddAut (Frequency S D ρ)) where
  toFun s := Multiplicative.ofAdd (dualScale S D ρ V O s)
  map_one' := by
    apply AddEquiv.ext
    intro ξ
    apply Subtype.ext
    change linearScale (D.ratio 1 : Fˣ) ξ = ξ
    simp only [map_one, Subgroup.coe_one]
    exact scale_one _
  map_mul' s t := by
    apply AddEquiv.ext
    intro ξ
    apply Subtype.ext
    change linearScale (D.ratio (s*t) : Fˣ) ξ = linearScale (D.ratio s : Fˣ) (linearScale (D.ratio t : Fˣ) ξ)
    rw [map_mul, Subgroup.coe_mul, scale_mul]
private theorem translation_conjugate (s : S) (x : D.L) :
    ∃ y : D.L, (y : F) = ((D.ratio s : Fˣ) : F) * x ∧
      D.inclusion (Multiplicative.ofAdd y) = s * D.inclusion (Multiplicative.ofAdd x) * s⁻¹ := by
  obtain ⟨τ, hτone, hτmul, hτformula⟩ := KPCuspLogShape.upper_translation_cocycle F S D.upper D.E D.ratio D.ratioFormula
  have hker (x : Multiplicative D.L) : D.ratio (D.inclusion x) = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [← D.exact]
    exact ⟨x, rfl⟩
  have hτi (x : D.L) : τ (D.inclusion (Multiplicative.ofAdd x)) = (x : F) := by
    obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective (D.inclusion (Multiplicative.ofAdd x) : KPCuspArithmetic.PGL2 F)
    obtain ⟨h0, hd, ht⟩ := D.unipotentFormula x A hA
    have hn : A 1 1 ≠ 0 := by
      intro hz
      exact A.det_ne_zero (by simp [Matrix.det_fin_two, h0, hz])
    rw [hτformula _ A hA, ht, hd, mul_div_cancel_right₀ _ hn]
  let k := D.inclusion (Multiplicative.ofAdd x)
  have hconj : s * k * s⁻¹ ∈ D.inclusion.range := by
    rw [D.exact, MonoidHom.mem_ker]
    simp [k, hker]
  obtain ⟨y, hy⟩ := hconj
  refine ⟨y.toAdd, ?_, hy⟩
  have ht : τ (s * k * s⁻¹) = ((D.ratio s : Fˣ) : F) * x := by
    have hiinv := hτmul s s⁻¹
    simp only [mul_inv_cancel, hτone] at hiinv
    rw [hτmul, hτmul]
    have hrk : D.ratio k = 1 := hker _
    simp only [map_mul, hrk, mul_one, Units.val_mul, Subgroup.coe_mul]
    have hk : τ k = x := hτi x
    rw [hk]
    linear_combination -hiinv
  rw [← ht, ← hy]
  exact (hτi y.toAdd).symm
private theorem scale_character (u : Fˣ) (ξ : Euclidean (KPCuspLogShape.dimension F)) (y : KPCuspCharts.Horizontal F) :
    fourierCharacter (linearScale u ξ) y =
      fourierCharacter ξ (fun i => KPCuspCharts.embedding F (u : F) i * y i) := by
  unfold fourierCharacter
  rw [scale_pair]
private theorem preserves_allowed_forward (V : Submodule ℂ ℂ)
    (O : KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ) S D ρ V)
    (s : S) (ξ : Frequency S D ρ) (h : allowedFrequency (ζ := ζ) (hζ := hζ) S D ρ ξ) :
    allowedFrequency (ζ := ζ) (hζ := hζ) S D ρ (frequencyTransport S D ρ V O s ξ) := by
  intro x
  change fourierCharacter (linearScale (D.ratio s : Fˣ) ξ) (KPCuspCharts.embedding F x) = _
  rw [scale_character]
  obtain ⟨y, hy, hi⟩ := translation_conjugate S D s x
  have he : (fun i => KPCuspCharts.embedding F ((D.ratio s : Fˣ) : F) i * KPCuspCharts.embedding F x i) = KPCuspCharts.embedding F y := by
    funext i
    rw [hy]
    simp [KPCuspCharts.embedding]
  rw [he, h y, hi]
  simp [mul_assoc]
private theorem preserves_allowed_test (V : Submodule ℂ ℂ)
    (O : KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ) S D ρ V)
    (s : S) (ξ : Frequency S D ρ) :
    allowedFrequency (ζ := ζ) (hζ := hζ) S D ρ (frequencyTransport S D ρ V O s ξ) ↔
      allowedFrequency (ζ := ζ) (hζ := hζ) S D ρ ξ := by
  constructor
  · intro h
    have hh := preserves_allowed_forward S D ρ V O s⁻¹ _ h
    have he : frequencyTransport S D ρ V O s⁻¹ (frequencyTransport S D ρ V O s ξ) = ξ := by
      change (dualScale S D ρ V O s⁻¹) ((dualScale S D ρ V O s) ξ) = ξ
      apply Subtype.ext
      change linearScale (D.ratio s⁻¹ : Fˣ) (linearScale (D.ratio s : Fˣ) ξ) = ξ
      rw [← scale_mul]
      simp only [map_inv, Subgroup.coe_inv, inv_mul_cancel]
      exact scale_one _
    rw [he] at hh
    exact hh
  · exact preserves_allowed_forward S D ρ V O s ξ

structure CuspOutput (V : Submodule ℂ ℂ)
    (O : KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ) S D ρ V) where
  kernel_discrete : DiscreteTopology (kernelEuclideanLattice S D ρ)
  kernel_full : letI := kernel_discrete; IsZLattice ℝ (kernelEuclideanLattice S D ρ)
  dual_discrete : DiscreteTopology (Frequency S D ρ)
  dual_full : letI := dual_discrete; IsZLattice ℝ (Frequency S D ρ)
  mode_lift_formula : ∀ (ξ : Frequency S D ρ) (y : KPCuspCharts.Horizontal F),
    torusMode S D ρ ξ (QuotientAddGroup.mk y) =
      fourierCharacter (ξ : Euclidean (KPCuspLogShape.dimension F)) y
  frequency_transport : S →* Multiplicative (AddAut (Frequency S D ρ))
  frequency_transport_formula : ∀ (s : S) (ξ : Frequency S D ρ) i,
    coordinates (KPCuspLogShape.dimension F) (frequency_transport s ξ) i =
      star (KPCuspCharts.embedding F ((D.ratio s : Fˣ) : F) i) *
        coordinates (KPCuspLogShape.dimension F) ξ i
  preserves_allowed : ∀ (s : S) (ξ : Frequency S D ρ),
    allowedFrequency (ζ := ζ) (hζ := hζ) S D ρ (frequency_transport s ξ) ↔
      allowedFrequency (ζ := ζ) (hζ := hζ) S D ρ ξ
  individual_mode_eigenvalue : ∀ (t : ℝ) (b : KPCuspCharts.Shape F)
    (ξ : Frequency S D ρ) (y : KPCuspCharts.Horizontal F),
    horizontalLaplacian t b
      (fourierCharacter (F := F) (ξ : Euclidean (KPCuspLogShape.dimension F))) y =
        (horizontalEnergy t b ξ : ℂ) *
          fourierCharacter (ξ : Euclidean (KPCuspLogShape.dimension F)) y
  mode_equivariance : ∀ (ξ : Frequency S D ρ) (a : ℂ),
    (fun z => a * torusMode S D ρ ξ z) ∈
      KPCuspGenuineMonodromy.torusSections (ζ := ζ) (hζ := hζ) S D ρ V ↔
      a ∈ V ∧ (a = 0 ∨ allowedFrequency (ζ := ζ) (hζ := hζ) S D ρ ξ)
  zero_mode : ∀ (f : constantSections (ζ := ζ) (hζ := hζ) S D ρ V) z,
    f.val z = f.val 0 * torusMode S D ρ 0 z
  zero_if_holonomy : (∃ x : D.L,
    KPCuspGenuineMonodromy.chi F ζ hζ (ρ (D.inclusion (Multiplicative.ofAdd x))) ≠ 1) →
    constantSections (ζ := ζ) (hζ := hζ) S D ρ V = ⊥
  constantSystem : ConstantLocalSystem (ζ := ζ) (hζ := hζ) S D ρ V O
  gap : ∀ (B : Set (KPCuspCharts.Shape F)), IsCompact B →
    ∃ c : ℝ, 0 < c ∧ ∀ b ∈ B, ∀ ξ : Frequency S D ρ,
      (ξ : Euclidean (KPCuspLogShape.dimension F)) ≠ 0 →
      c ≤ shapeEnergy b ξ ∧ ∀ t : ℝ,
        4 * Real.pi ^ 2 * c * Real.exp (2 * t) ≤ horizontalEnergy t b ξ

theorem cusp_frequency_gap
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (G : KPCuspCharts.ChartOutput F hF S D) (V : Submodule ℂ ℂ)
    (O : KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ) S D ρ V) :
    Nonempty (CuspOutput (ζ := ζ) (hζ := hζ) S D ρ V O) := by
  obtain ⟨hdisc, hfull⟩ := kernel_euclidean_full S D ρ hF G
  letI := hdisc
  letI := hfull
  obtain ⟨C⟩ := constantSystem_test S D ρ V O
  refine ⟨{ kernel_discrete := hdisc
            kernel_full := hfull
            dual_discrete := inferInstance
            dual_full := inferInstance
            mode_lift_formula := mode_lift S D ρ
            frequency_transport := frequencyTransport S D ρ V O
            frequency_transport_formula := fun s ξ i => rfl
            preserves_allowed := preserves_allowed_test S D ρ V O
            individual_mode_eigenvalue := fun t b ξ y => eigen_test t b ξ y
            mode_equivariance := mode_equiv_test S D ρ V
            zero_mode := zero_mode_test S D ρ V
            zero_if_holonomy := zero_holonomy_test S D ρ V
            constantSystem := C
            gap := ?_ }⟩
  intro B hB
  obtain ⟨c, hc, hgap⟩ := uniform_shortest_frequency _ (kernelEuclideanLattice S D ρ) B hB
  refine ⟨c, hc, ?_⟩
  intro b hb ξ hξ
  have hh := hgap b hb ξ hξ
  refine ⟨hh, fun t => ?_⟩
  unfold horizontalEnergy
  calc
    4 * Real.pi ^ 2 * c * Real.exp (2 * t) =
        (4 * Real.pi ^ 2 * Real.exp (2 * t)) * c := by ring
    _ ≤ (4 * Real.pi ^ 2 * Real.exp (2 * t)) * shapeEnergy b ξ :=
      mul_le_mul_of_nonneg_left hh (by positivity)

end Cusp
end KPCuspFrequencyGap

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.Cusps.FiniteComponentCuspCharts
section









noncomputable section
open scoped Classical NumberField
open MeasureTheory

namespace DedekindZetaZeroFree.KPFiniteAdelicCuspEnds

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

structure ComponentEndData
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : CompactOpenLevel (KPCuspGenuineMonodromy.FiniteCover F ζ hζ)) (g : KPCuspGenuineMonodromy.FiniteCover F ζ hζ)
    (line : KPCuspGenuineMonodromy.LineOutput F ζ hζ U g)
    (ends : ∀ Γ : Subgroup (KPCuspArithmetic.PGL2 F),
      KPCuspArithmetic.PGL2 F → ℝ → Set (KPCuspSiegel.OrbitQuotient F Γ))
    (transport : ∀ (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
      (q : KPCuspArithmetic.Cusp F) (σ : KPCuspArithmetic.PGL2 F) (T : ℝ),
      KPCuspCharts.HighQuotient F (KPCuspArithmetic.conjugatedStabilizer F Γ q σ) T →
        KPCuspSiegel.OrbitQuotient F Γ)
    (volume : ∀ Γ : Subgroup (KPCuspArithmetic.PGL2 F),
      Set (KPCuspGenuineMonodromy.SymmetricSpace F) →
        Measure (KPCuspSiegel.OrbitQuotient F Γ)) where
  cuspCount : ℕ
  positive_cuspCount : 0 < cuspCount
  cusp : Fin cuspCount → KPCuspArithmetic.Cusp F
  representative : Fin cuspCount → KPCuspArithmetic.PGL2 F
  representative_formula : ∀ a, representative a • KPCuspArithmetic.infinity F = cusp a
  exhaustive : ∀ q : KPCuspArithmetic.Cusp F,
    ∃ (a : Fin cuspCount) (γ : KPCuspGenuineMonodromy.Component F ζ hζ U g),
      γ • cusp a = q
  inequivalent : ∀ (a b : Fin cuspCount), a ≠ b →
    ∀ γ : KPCuspGenuineMonodromy.Component F ζ hζ U g, γ • cusp a ≠ cusp b
  threshold : ℝ
  parabolic : ∀ a, KPCuspCharts.ParabolicData F
    (KPCuspArithmetic.conjugatedStabilizer F
      (KPCuspGenuineMonodromy.Component F ζ hζ U g) (cusp a) (representative a))
  geometry : ∀ a, KPCuspCharts.ChartOutput F hF _ (parabolic a)
  monodromy : ∀ a, KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ)
    _ (parabolic a)
    (line.rho.comp (KPCuspGenuineMonodromy.cuspInclusion F
      (KPCuspGenuineMonodromy.Component F ζ hζ U g) (cusp a) (representative a)))
    (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U)
  frequencies : ∀ a, KPCuspFrequencyGap.CuspOutput (ζ := ζ) (hζ := hζ)
    _ (parabolic a)
    (line.rho.comp (KPCuspGenuineMonodromy.cuspInclusion F
      (KPCuspGenuineMonodromy.Component F ζ hζ U g) (cusp a) (representative a)))
    (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U) (monodromy a)
  boundedShapes : Fin cuspCount → Set (KPCuspCharts.Shape F)
  compact_boundedShapes : ∀ a, IsCompact (boundedShapes a)
  shapes_cover : ∀ a (b : KPCuspCharts.Shape F), ∃ b' ∈ boundedShapes a,
    (QuotientAddGroup.mk b : KPCuspCharts.Base F hF
      (parabolic a).E (parabolic a).integralUnits) = QuotientAddGroup.mk b'

  frequencyGap : ℝ
  positive_frequencyGap : 0 < frequencyGap
  shortest_frequency : ∀ a (b : KPCuspCharts.Shape F), b ∈ boundedShapes a →
    ∀ ξ : KPCuspFrequencyGap.Frequency _ (parabolic a)
      (line.rho.comp (KPCuspGenuineMonodromy.cuspInclusion F
        (KPCuspGenuineMonodromy.Component F ζ hζ U g) (cusp a) (representative a))),
    (ξ : KPCuspFrequencyGap.Euclidean (KPCuspLogShape.dimension F)) ≠ 0 →
      frequencyGap ≤ KPCuspFrequencyGap.shapeEnergy b ξ

  constant_rank : ∀ a, Module.finrank ℂ
    (KPCuspFrequencyGap.constantSections (ζ := ζ) (hζ := hζ) _ (parabolic a)
      (line.rho.comp (KPCuspGenuineMonodromy.cuspInclusion F
        (KPCuspGenuineMonodromy.Component F ζ hζ U g) (cusp a) (representative a)))
      (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U)) ≤ 1
  constant_finite : ∀ a, FiniteDimensional ℂ
    (KPCuspFrequencyGap.constantSections (ζ := ζ) (hζ := hζ) _ (parabolic a)
      (line.rho.comp (KPCuspGenuineMonodromy.cuspInclusion F
        (KPCuspGenuineMonodromy.Component F ζ hζ U g) (cusp a) (representative a)))
      (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U))
  open_ends : ∀ a, IsOpen (ends
    (KPCuspGenuineMonodromy.Component F ζ hζ U g) (representative a) threshold)
  disjoint_ends : Pairwise fun a b : Fin cuspCount => Disjoint
    (ends (KPCuspGenuineMonodromy.Component F ζ hζ U g) (representative a) threshold)
    (ends (KPCuspGenuineMonodromy.Component F ζ hζ U g) (representative b) threshold)
  compact_core : IsCompact ((Set.univ :
    Set (KPCuspSiegel.OrbitQuotient F (KPCuspGenuineMonodromy.Component F ζ hζ U g))) \
      (⋃ a, ends (KPCuspGenuineMonodromy.Component F ζ hζ U g)
        (representative a) threshold))
  end_embedding : ∀ a, Topology.IsEmbedding (transport
    (KPCuspGenuineMonodromy.Component F ζ hζ U g) (cusp a) (representative a) threshold)
  end_range : ∀ a, Set.range (transport
    (KPCuspGenuineMonodromy.Component F ζ hζ U g) (cusp a) (representative a) threshold) =
      ends (KPCuspGenuineMonodromy.Component F ζ hζ U g) (representative a) threshold
  fundamentalDomain : Set (KPCuspGenuineMonodromy.SymmetricSpace F)
  measurable_fundamentalDomain : MeasurableSet fundamentalDomain
  isFundamentalDomain : IsFundamentalDomain
    (KPCuspGenuineMonodromy.Component F ζ hζ U g) fundamentalDomain
    (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F))

  end_volume : ∀ a,
    Measure.map (transport (KPCuspGenuineMonodromy.Component F ζ hζ U g)
      (cusp a) (representative a) threshold)
      (Measure.map ((geometry a).highPresentation threshold)
        ((geometry a).sectionMeasure.prod
          (Measure.comap (Subtype.val : Set.Ioi threshold → ℝ)
            (KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F))))) =
    (volume (KPCuspGenuineMonodromy.Component F ζ hζ U g)
      fundamentalDomain).restrict
      (ends (KPCuspGenuineMonodromy.Component F ζ hζ U g) (representative a) threshold)

theorem component_transport_range
    (hd : 0 < KPCuspLogShape.dimension F)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F)) (q : KPCuspArithmetic.Cusp F)
    (σ : KPCuspArithmetic.PGL2 F) (T : ℝ)
    (f : KPCuspCharts.HighQuotient F
      (KPCuspArithmetic.conjugatedStabilizer F Γ q σ) T →
        KPCuspSiegel.OrbitQuotient F Γ)
    (hf : ∀ (p : {p : KPCuspCharts.Coordinates F // T < p.2}),
      f (Quotient.mk _ p) =
        KPCuspSiegel.projection F Γ (σ • KPCuspCharts.toArch F p.val)) :
    Set.range f = KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F σ T := by
  let e := KPCuspCharts.highCoordinatesHomeomorph F hd σ T
  apply Set.ext
  intro y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective x
    rw [hf]
    exact ⟨(e p).val, (e p).property, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    let p := e.symm ⟨z, hz⟩
    refine ⟨Quotient.mk _ p, ?_⟩
    rw [hf]
    exact congrArg (KPCuspSiegel.projection F Γ)
      (congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩))

theorem component_transport_embedding
    (hd : 0 < KPCuspLogShape.dimension F)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F)) (q : KPCuspArithmetic.Cusp F)
    (σ : KPCuspArithmetic.PGL2 F) (T : ℝ)
    (f : KPCuspCharts.HighQuotient F
      (KPCuspArithmetic.conjugatedStabilizer F Γ q σ) T →
        KPCuspSiegel.OrbitQuotient F Γ)
    (hf : ∀ (p : {p : KPCuspCharts.Coordinates F // T < p.2}),
      f (Quotient.mk _ p) =
        KPCuspSiegel.projection F Γ (σ • KPCuspCharts.toArch F p.val))
    (j : KPCuspSiegel.CuspQuotient F Γ q (KPCuspSiegel.highCusp F σ T) →
      KPCuspSiegel.OrbitQuotient F Γ)
    (hj : Topology.IsEmbedding j)
    (hjf : ∀ z : KPCuspSiegel.highCusp F σ T,
      j (Quotient.mk _ z) = KPCuspSiegel.projection F Γ z) :
    Topology.IsEmbedding f := by
  let e := KPCuspCharts.highCuspQuotientHomeomorph F hd Γ q σ T
  have he : f = j ∘ e := by
    funext x
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨z, hz, hez⟩ :=
      KPCuspCharts.highCuspQuotientHomeomorph_formula F hd Γ q σ T p
    change f (Quotient.mk _ p) = j (e (Quotient.mk _ p))
    rw [hf, hez, hjf, hz]
    rfl
  rw [he]
  exact hj.comp e.isEmbedding

theorem component_bounded_shapes
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (S : Subgroup (KPCuspArithmetic.PGL2 F)) (D : KPCuspCharts.ParabolicData F S) :
    ∃ B : Set (KPCuspCharts.Shape F), IsCompact B ∧
      ∀ b : KPCuspCharts.Shape F, ∃ b' ∈ B,
        (QuotientAddGroup.mk b : KPCuspCharts.Base F hF D.E D.integralUnits) =
          QuotientAddGroup.mk b' := by
  obtain ⟨_, _, _, _, _, e, _, he, hcover, _⟩ :=
    kp_cusp_log_unit_shape F hF D.E D.integralUnits D.unitIndex
  refine ⟨parallelepiped e, he, ?_⟩
  intro b
  obtain ⟨u, hu⟩ := hcover b
  refine ⟨b - KPCuspLogShape.logarithm F hF D.E D.integralUnits
    (Additive.ofMul u), hu, ?_⟩
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  simp only [sub_sub_cancel]
  exact ⟨Additive.ofMul u, rfl⟩

theorem component_common_frequency_gap
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    {ι : Type} [Finite ι]
    (S : ι → Subgroup (KPCuspArithmetic.PGL2 F))
    (D : ∀ a, KPCuspCharts.ParabolicData F (S a))
    (ρ : ∀ a, S a →* rootsOfUnity 3 F)
    (V : Submodule ℂ ℂ)
    (C : ∀ a, KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ)
      (S a) (D a) (ρ a) V)
    (O : ∀ a, KPCuspFrequencyGap.CuspOutput (ζ := ζ) (hζ := hζ)
      (S a) (D a) (ρ a) V (C a))
    (B : ι → Set (KPCuspCharts.Shape F)) (hB : ∀ a, IsCompact (B a)) :
    ∃ c : ℝ, 0 < c ∧ ∀ a (b : KPCuspCharts.Shape F), b ∈ B a →
      ∀ ξ : KPCuspFrequencyGap.Frequency (S a) (D a) (ρ a),
        (ξ : KPCuspFrequencyGap.Euclidean (KPCuspLogShape.dimension F)) ≠ 0 →
          c ≤ KPCuspFrequencyGap.shapeEnergy b ξ := by
  classical
  choose c hc hgap using fun a => (O a).gap (B a) (hB a)
  obtain ⟨δ, hδ, hδc⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ a, δ ≤ c a := by
    have h : ∀ s : Finset ι, ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ s, δ ≤ c a := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1, zero_lt_one, by simp⟩
      | @insert a s ha ih =>
        obtain ⟨δ, hδ, hδc⟩ := ih
        refine ⟨min (c a) δ, lt_min (hc a) hδ, ?_⟩
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (hδc b hb)
    letI := Fintype.ofFinite ι
    obtain ⟨δ, hδ, hδc⟩ := h Finset.univ
    exact ⟨δ, hδ, fun a => hδc a (Finset.mem_univ a)⟩
  exact ⟨δ, hδ, fun a b hb ξ hξ => (hδc a).trans (hgap a b hb ξ hξ).1⟩

theorem component_local_cusp_data
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : CompactOpenLevel (KPCuspGenuineMonodromy.FiniteCover F ζ hζ))
    (g : KPCuspGenuineMonodromy.FiniteCover F ζ hζ)
    (line : KPCuspGenuineMonodromy.LineOutput F ζ hζ U g)
    (q : KPCuspArithmetic.Cusp F) (σ : KPCuspArithmetic.PGL2 F)
    (hσ : σ • KPCuspArithmetic.infinity F = q) :
    let S := KPCuspArithmetic.conjugatedStabilizer F
      (KPCuspGenuineMonodromy.Component F ζ hζ U g) q σ
    let ρ := line.rho.comp (KPCuspGenuineMonodromy.cuspInclusion F
      (KPCuspGenuineMonodromy.Component F ζ hζ U g) q σ)
    ∃ (D : KPCuspCharts.ParabolicData F S)
      (G : KPCuspCharts.ChartOutput F hF S D)
      (C : KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ) S D ρ
        (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U)),
      Nonempty (KPCuspFrequencyGap.CuspOutput (ζ := ζ) (hζ := hζ) S D ρ
        (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U) C) := by
  obtain ⟨hc, ho⟩ := KPCuspMonodromy.projected_finite_level_compact_open F ζ hζ U
  obtain ⟨D, ⟨G⟩⟩ := KPCuspMonodromy.finite_adelic_cusp_charts F hF
    (U.toOpenSubgroup.toSubgroup.map (KPCuspGenuineMonodromy.finiteBase F ζ hζ)) hc ho
    (KPCuspGenuineMonodromy.finiteBase F ζ hζ g) q σ hσ
  obtain ⟨C⟩ := KPCuspGenuineMonodromy.cuspOutput_exists _ D _ hF G
    (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U)
  exact ⟨D, G, C, KPCuspFrequencyGap.cusp_frequency_gap _ _ _ hF G _ C⟩

theorem component_open_end
    (F : Type) [Field F] [NumberField F]
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F)) (σ : KPCuspArithmetic.PGL2 F) (T : ℝ) :
    IsOpen (KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F σ T) := by
  haveI : ContinuousConstSMul (KPCuspArithmetic.PGL2 F)
      (KPArch.Space (KPCuspLogShape.dimension F)) :=
    ⟨KPCuspSiegel.continuous_action F⟩
  haveI : ContinuousConstSMul Γ (KPArch.Space (KPCuspLogShape.dimension F)) :=
    ⟨fun γ => KPCuspSiegel.continuous_action F γ⟩
  apply MulAction.isOpenQuotientMap_quotientMk.isOpenMap
  unfold KPCuspSiegel.highCusp
  apply (Homeomorph.smul σ).isOpenMap
  apply isOpen_lt continuous_const
  unfold KPCuspLogShape.meanHeight
  fun_prop

theorem component_ends_exist
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : CompactOpenLevel (KPCuspGenuineMonodromy.FiniteCover F ζ hζ))
    (g : KPCuspGenuineMonodromy.FiniteCover F ζ hζ)
    (line : KPCuspGenuineMonodromy.LineOutput F ζ hζ U g)
    (ends : ∀ Γ : Subgroup (KPCuspArithmetic.PGL2 F),
      KPCuspArithmetic.PGL2 F → ℝ → Set (KPCuspSiegel.OrbitQuotient F Γ))
    (transport : ∀ (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
      (q : KPCuspArithmetic.Cusp F) (σ : KPCuspArithmetic.PGL2 F) (T : ℝ),
      KPCuspCharts.HighQuotient F (KPCuspArithmetic.conjugatedStabilizer F Γ q σ) T →
        KPCuspSiegel.OrbitQuotient F Γ)
    (volume : ∀ Γ : Subgroup (KPCuspArithmetic.PGL2 F),
      Set (KPCuspGenuineMonodromy.SymmetricSpace F) →
        Measure (KPCuspSiegel.OrbitQuotient F Γ))
    (hends : ∀ Γ σ T, ends Γ σ T =
      KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F σ T)
    (htransport : ∀ Γ q σ T
      (p : {p : KPCuspCharts.Coordinates F // T < p.2}),
      transport Γ q σ T (Quotient.mk _ p) =
        KPCuspSiegel.projection F Γ (σ • KPCuspCharts.toArch F p.val))
    (hvolume : ∀ Γ A, volume Γ A =
      Measure.map (KPCuspSiegel.projection F Γ)
        ((KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict A)) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ∃ D : ComponentEndData F ζ hζ hF U g line ends transport volume,
        D.threshold = T := by
  classical
  obtain ⟨hUc, hUo⟩ :=
    KPCuspMonodromy.projected_finite_level_compact_open F ζ hζ U
  obtain ⟨n, q, σ, T₀, hn, hσ, hexhaust, hinequiv, hhigh⟩ :=
    finite_adelic_component_reduction F hF
      (U.toOpenSubgroup.toSubgroup.map (KPCuspGenuineMonodromy.finiteBase F ζ hζ))
      hUc hUo (KPCuspGenuineMonodromy.finiteBase F ζ hζ g)
  obtain ⟨A, hA, hFD⟩ := finite_adelic_component_fundamental_domain F hF
    (U.toOpenSubgroup.toSubgroup.map (KPCuspGenuineMonodromy.finiteBase F ζ hζ))
    hUc hUo (KPCuspGenuineMonodromy.finiteBase F ζ hζ g)
  choose P G C hO using fun a : Fin n =>
    component_local_cusp_data F ζ hζ hF U g line (q a) (σ a) (hσ a)
  let O := fun a => Classical.choice (hO a)
  choose B hBc hBcover using fun a : Fin n => component_bounded_shapes F hF _ (P a)
  obtain ⟨δ, hδ, hgap⟩ := component_common_frequency_gap F ζ hζ
    (fun a => KPCuspArithmetic.conjugatedStabilizer F
      (KPCuspGenuineMonodromy.Component F ζ hζ U g) (q a) (σ a)) P
    (fun a => line.rho.comp (KPCuspGenuineMonodromy.cuspInclusion F
      (KPCuspGenuineMonodromy.Component F ζ hζ U g) (q a) (σ a)))
    (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U) C O B hBc
  refine ⟨T₀, ?_⟩
  intro T hT
  obtain ⟨hdisjoint, hcompact, hj⟩ := hhigh T hT
  have hemb : ∀ a : Fin n, Topology.IsEmbedding
      (transport (KPCuspGenuineMonodromy.Component F ζ hζ U g) (q a) (σ a) T) := by
    intro a
    obtain ⟨j, hj, hjf⟩ := hj a
    exact component_transport_embedding F (G a).positive_dimension _ (q a) (σ a) T
      _ (htransport _ (q a) (σ a) T) j hj hjf
  refine ⟨{
    cuspCount := n
    positive_cuspCount := hn
    cusp := q
    representative := σ
    representative_formula := hσ
    exhaustive := hexhaust
    inequivalent := hinequiv
    threshold := T
    parabolic := P
    geometry := G
    monodromy := C
    frequencies := O
    boundedShapes := B
    compact_boundedShapes := hBc
    shapes_cover := hBcover
    frequencyGap := δ
    positive_frequencyGap := hδ
    shortest_frequency := hgap
    constant_rank := fun a => (O a).constantSystem.rank_le_one
    constant_finite := fun a => (O a).constantSystem.finiteDimensional
    open_ends := ?_
    disjoint_ends := ?_
    compact_core := ?_
    end_embedding := hemb
    end_range := ?_
    fundamentalDomain := A
    measurable_fundamentalDomain := hA
    isFundamentalDomain := hFD
    end_volume := ?_ }, rfl⟩
  · intro a
    rw [hends]
    exact component_open_end F _ (σ a) T
  · simpa only [hends] using hdisjoint
  · simpa only [hends] using hcompact
  · intro a
    rw [hends]
    exact component_transport_range F (G a).positive_dimension _ (q a) (σ a) T
      _ (htransport _ (q a) (σ a) T)
  · intro a
    rw [hvolume, hends]
    exact embedded_cusp_end_volume F hF _ (q a) (σ a) (hσ a) T
      (P a) (G a) _ (htransport _ (q a) (σ a) T) (hemb a) A hA hFD

end DedekindZetaZeroFree.KPFiniteAdelicCuspEnds

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.FiniteCuspAtlas
section






section

noncomputable section

open scoped Classical NumberField

open MeasureTheory

namespace DedekindZetaZeroFree

namespace KPFiniteCuspAtlas

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev FiniteCover := KPCuspGenuineMonodromy.FiniteCover F ζ hζ

abbrev SymmetricSpace := KPCuspGenuineMonodromy.SymmetricSpace F

theorem central_comm (ε : rootsOfUnity 3 F) (c : FiniteCover F ζ hζ) :
    KPCuspGenuineMonodromy.central F ζ hζ ε * c =
      c * KPCuspGenuineMonodromy.central F ζ hζ ε := by
  apply Subtype.ext
  exact (Subgroup.mem_center_iff.mp
    (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ
      ⟨ε, rfl⟩) c).symm

def sphericalRelation (U : CompactOpenLevel (FiniteCover F ζ hζ)) :
    Setoid (SymmetricSpace F × FiniteCover F ζ hζ) where
  r p p' := ∃ (γ : KPCuspArithmetic.PGL2 F) (ε : rootsOfUnity 3 F)
      (u : U.toOpenSubgroup),
    p'.1 = γ • p.1 ∧ p'.2 =
      KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ *
        KPCuspGenuineMonodromy.central F ζ hζ ε * p.2 * u
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro p
      exact ⟨1, 1, 1, by simp, by simp⟩
    · rintro p p' ⟨γ, ε, u, hx, hc⟩
      refine ⟨γ⁻¹, ε⁻¹, u⁻¹, ?_, ?_⟩
      · rw [hx]; simp
      · rw [hc]
        rw [← central_comm F ζ hζ ε⁻¹
          (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ⁻¹)]
        simp [map_inv, mul_assoc]
    · rintro p p' p'' ⟨γ, ε, u, hx, hc⟩ ⟨δ, η, v, hy, hd⟩
      refine ⟨δ * γ, η * ε, u * v, ?_, ?_⟩
      · rw [hy, hx, mul_smul]
      · rw [hd, hc]
        simp only [map_mul]
        have hcomm := central_comm F ζ hζ η
          (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ)
        simp only [mul_assoc]
        rw [← mul_assoc (KPCuspGenuineMonodromy.central F ζ hζ η), hcomm]
        simp only [mul_assoc]
        rfl

abbrev rawXU (U : CompactOpenLevel (FiniteCover F ζ hζ)) :=
  Quotient (sphericalRelation F ζ hζ U)

end KPFiniteCuspAtlas

end DedekindZetaZeroFree

end

end

section

noncomputable section
open scoped Classical

namespace DedekindZetaZeroFree.KPFiniteAdelicCuspEnds

theorem compact_core_of_finite_components
    {ι : Type*} [Finite ι] {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]
    {X : Type*} [TopologicalSpace X]
    (e : (Σ i, Y i) ≃ₜ X) (f : ∀ i, Y i → X)
    (hf : ∀ i y, e ⟨i,y⟩ = f i y)
    (J : ι → Type*) (E : ∀ i, J i → Set (Y i))
    (hc : ∀ i, IsCompact ((Set.univ : Set (Y i)) \ (⋃ a, E i a))) :
    IsCompact ((Set.univ : Set X) \ (⋃ i, ⋃ a, f i '' E i a)) := by
  have hcont : ∀ i, Continuous (f i) := by
    intro i
    have he := e.continuous.comp (continuous_sigmaMk (i := i))
    convert he using 1
    ext y
    exact (hf i y).symm
  have hset : ((Set.univ : Set X) \ (⋃ i, ⋃ a, f i '' E i a)) =
      ⋃ i, f i '' ((Set.univ : Set (Y i)) \ (⋃ a, E i a)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨i, y⟩, hy⟩ := e.surjective x
      have hfy : f i y = x := (hf i y).symm.trans hy
      apply Set.mem_iUnion.mpr
      refine ⟨i, y, ⟨Set.mem_univ _, ?_⟩, hfy⟩
      intro hE
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hE
      exact hx.2 (Set.mem_iUnion.mpr ⟨i,
        Set.mem_iUnion.mpr ⟨a, ⟨y, ha, hfy⟩⟩⟩)
    · intro hx
      obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
      refine ⟨Set.mem_univ _, ?_⟩
      intro hE
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hE
      obtain ⟨a, z, hz, heq⟩ := Set.mem_iUnion.mp hj
      have hpair : (⟨j, z⟩ : Sigma Y) = ⟨i, y⟩ :=
        e.injective (by simpa only [hf] using heq)
      cases hpair
      exact hy.2 (Set.mem_iUnion.mpr ⟨a, hz⟩)
  rw [hset]
  exact isCompact_iUnion fun i => (hc i).image (hcont i)

end DedekindZetaZeroFree.KPFiniteAdelicCuspEnds

end
end

section

noncomputable section
open scoped Classical NumberField

namespace DedekindZetaZeroFree.KPFiniteAdelicCuspEnds

open KPCuspGenuineMonodromy

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem central_comm (ε : rootsOfUnity 3 F) (c : FiniteCover F ζ hζ) :
    central F ζ hζ ε * c = c * central F ζ hζ ε := by
  apply Subtype.ext
  exact (Subgroup.mem_center_iff.mp
    (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨ε, rfl⟩) c).symm

private theorem base_relation (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (c d : FiniteCover F ζ hζ) (γ : KPCuspArithmetic.PGL2 F) :
    (∃ u : U.toOpenSubgroup, finiteBase F ζ hζ d =
      KPFiniteComponents.diagonal F γ * finiteBase F ζ hζ c * finiteBase F ζ hζ u) ↔
    ∃ (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup),
      d = finiteRationalLift F ζ hζ γ * central F ζ hζ ε * c * u := by
  have hd := (finite_cover_exact F ζ hζ).2.2.2.1
  have hc : ∀ ε, finiteBase F ζ hζ (central F ζ hζ ε) = 1 := by
    intro ε
    apply MonoidHom.mem_ker.mp
    rw [← (finite_cover_exact F ζ hζ).2.1]
    exact ⟨ε, rfl⟩
  constructor
  · rintro ⟨u, hu⟩
    let t := finiteRationalLift F ζ hζ γ * c * u
    have ht : finiteBase F ζ hζ d = finiteBase F ζ hζ t := by
      simpa only [t, map_mul, ← MonoidHom.comp_apply, hd] using hu
    have hk : d * t⁻¹ ∈ (central F ζ hζ).range := by
      rw [(finite_cover_exact F ζ hζ).2.1]
      change finiteBase F ζ hζ (d * t⁻¹) = 1
      rw [map_mul, map_inv, ht, mul_inv_cancel]
    obtain ⟨ε, he⟩ := hk
    refine ⟨ε, u, ?_⟩
    have he' := (eq_mul_inv_iff_mul_eq).mp he
    dsimp [t] at he'
    rw [← mul_assoc, ← mul_assoc, central_comm F ζ hζ ε (finiteRationalLift F ζ hζ γ)] at he'
    exact he'.symm
  · rintro ⟨ε, u, rfl⟩
    refine ⟨u, ?_⟩
    simp only [map_mul, hc, mul_one, ← MonoidHom.comp_apply, hd]

private theorem component_iff (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (g : FiniteCover F ζ hζ) (γ : KPCuspArithmetic.PGL2 F) :
    γ ∈ Component F ζ hζ U g ↔
      ∃ (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup),
        g = finiteRationalLift F ζ hζ γ * central F ζ hζ ε * g * u := by
  rw [← base_relation F ζ hζ U g g γ]
  change KPFiniteComponents.diagonal F γ ∈
    (U.toOpenSubgroup.toSubgroup.map (finiteBase F ζ hζ)).map
      (MulAut.conj (finiteBase F ζ hζ g)).toMonoidHom ↔ _
  constructor
  · rintro ⟨b, ⟨u, hu, rfl⟩, hb⟩
    refine ⟨⟨u⁻¹, U.toOpenSubgroup.inv_mem hu⟩, ?_⟩
    simp only [MulAut.conj_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe] at hb
    rw [← hb]
    simp [mul_assoc]
  · rintro ⟨u, hu⟩
    refine ⟨finiteBase F ζ hζ (u : FiniteCover F ζ hζ)⁻¹,
      ⟨(u : FiniteCover F ζ hζ)⁻¹, U.toOpenSubgroup.inv_mem u.property, rfl⟩, ?_⟩
    have hh := congrArg (fun b => b * (finiteBase F ζ hζ u)⁻¹ *
      (finiteBase F ζ hζ g)⁻¹) hu
    simpa [MulAut.conj_apply, mul_assoc] using hh

private theorem slice_open
    (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (s : Setoid (SymmetricSpace F × FiniteCover F ζ hζ))
    (hs : ∀ p p', s.r p p' ↔ ∃ (γ : KPCuspArithmetic.PGL2 F)
      (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup),
      p'.1 = γ • p.1 ∧ p'.2 = finiteRationalLift F ζ hζ γ *
        central F ζ hζ ε * p.2 * u)
    (g : FiniteCover F ζ hζ) : IsOpenMap (fun x : SymmetricSpace F => Quotient.mk s (x,g)) := by
  letI : IsTopologicalGroup (Cover F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  letI : ContinuousConstSMul (KPCuspArithmetic.PGL2 F) (SymmetricSpace F) :=
    ⟨KPCuspSiegel.continuous_action F⟩
  intro O hO
  apply isQuotientMap_quotient_mk'.isCoinducing.isOpen_preimage.mp
  apply isOpen_iff_forall_mem_open.mpr
  rintro ⟨y,c⟩ ⟨x, hx, he⟩
  obtain ⟨γ, ε, u, hy, hc⟩ := (hs (x,g) (y,c)).mp (Quotient.exact he)
  let a := finiteRationalLift F ζ hζ γ * central F ζ hζ ε * g
  let V := (Homeomorph.smul γ '' O) ×ˢ
    (Homeomorph.mulLeft a '' (U.toOpenSubgroup : Set (FiniteCover F ζ hζ)))
  refine ⟨V, ?_, (Homeomorph.smul γ).isOpenMap O hO |>.prod
    ((Homeomorph.mulLeft a).isOpenMap _ U.toOpenSubgroup.isOpen), ?_⟩
  · rintro ⟨z,d⟩ ⟨⟨w, hw, rfl⟩, ⟨v, hv, rfl⟩⟩
    refine ⟨w, hw, Quotient.sound ((hs (w,g) (γ • w, a * v)).mpr ?_)⟩
    exact ⟨γ, ε, ⟨v,hv⟩, rfl, rfl⟩
  · exact ⟨⟨x,hx,hy.symm⟩, ⟨u,u.property,hc.symm⟩⟩

theorem finite_spherical_components
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : CompactOpenLevel (KPCuspGenuineMonodromy.FiniteCover F ζ hζ))
    (s : Setoid (KPCuspGenuineMonodromy.SymmetricSpace F ×
      KPCuspGenuineMonodromy.FiniteCover F ζ hζ))
    (hs : ∀ p p', s.r p p' ↔ ∃ (γ : KPCuspArithmetic.PGL2 F)
      (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup),
      p'.1 = γ • p.1 ∧ p'.2 =
        KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ *
        KPCuspGenuineMonodromy.central F ζ hζ ε * p.2 * u)
    (ι : ∀ g : KPCuspGenuineMonodromy.FiniteCover F ζ hζ,
      KPCuspSiegel.OrbitQuotient F (KPCuspGenuineMonodromy.Component F ζ hζ U g) →
        Quotient s)
    (hι : ∀ g x, ι g (KPCuspSiegel.projection F _ x) = Quotient.mk s (x,g)) :
    ∃ (n : ℕ) (hn : 0 < n)
      (g : Fin n → KPCuspGenuineMonodromy.FiniteCover F ζ hζ)
      (e : (Σ i : Fin n, KPCuspSiegel.OrbitQuotient F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (g i))) ≃ₜ Quotient s),
      ∀ i x, e ⟨i,x⟩ = ι (g i) x := by
  classical
  let π := finiteBase F ζ hζ
  let H := U.toOpenSubgroup.toSubgroup.map π
  let D := (KPFiniteComponents.diagonal F).range
  let Q := DoubleCoset.Quotient (D : Set (KPFiniteComponents.FinitePGL2 F))
    (H : Set (KPFiniteComponents.FinitePGL2 F))
  obtain ⟨hcompact, hopen⟩ := KPCuspMonodromy.projected_finite_level_compact_open F ζ hζ U
  letI : Finite Q := kp_cusp_finite_adelic_components F H hcompact hopen
  letI : Fintype Q := Fintype.ofFinite Q
  let n := Fintype.card Q
  let r : Fin n ≃ Q := (Fintype.equivFin Q).symm
  have hπ := (finite_cover_exact F ζ hζ).2.2.1
  let g : Fin n → FiniteCover F ζ hζ := fun i => (hπ ((r i).out)).choose
  have hg : ∀ i, DoubleCoset.mk D H (π (g i)) = r i := by
    intro i
    dsimp [g]
    rw [(hπ ((r i).out)).choose_spec]
    exact Quotient.out_eq _
  have hn : 0 < n := Fintype.card_pos
  have hbase : ∀ {x y : SymmetricSpace F} {c d : FiniteCover F ζ hζ},
      s.r (x,c) (y,d) → DoubleCoset.mk D H (π c) = DoubleCoset.mk D H (π d) := by
    intro x y c d h
    obtain ⟨γ, ε, u, _, hc⟩ := (hs (x,c) (y,d)).mp h
    obtain ⟨v, hv⟩ := (base_relation F ζ hζ U c d γ).mpr ⟨ε,u,hc⟩
    exact DoubleCoset.eq.mpr ⟨_, ⟨γ,rfl⟩, _, ⟨v,v.property,rfl⟩, hv⟩
  have hinj : ∀ c, Function.Injective (ι c) := by
    intro c x y he
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y =>
        change ι c (KPCuspSiegel.projection F _ x) = ι c (KPCuspSiegel.projection F _ y) at he
        rw [hι c x, hι c y] at he
        obtain ⟨γ, ε, u, hy, hc⟩ := (hs (x,c) (y,c)).mp (Quotient.exact he)
        have hγ := (component_iff F ζ hζ U c γ).mpr ⟨ε,u,hc⟩
        apply Quotient.sound
        apply MulAction.orbitRel_apply.mpr
        apply MulAction.mem_orbit_iff.mpr
        refine ⟨(⟨γ,hγ⟩ : Component F ζ hζ U c)⁻¹, ?_⟩
        change γ⁻¹ • y = x
        change y = γ • x at hy
        rw [hy, inv_smul_smul]
  let f : (Σ i : Fin n, KPCuspSiegel.OrbitQuotient F (Component F ζ hζ U (g i))) →
      Quotient s := fun p => ι (g p.1) p.2
  have hfi : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    have hij : i = j := by
      induction x using Quotient.inductionOn with
      | h x =>
        induction y using Quotient.inductionOn with
        | h y =>
          change ι (g i) (KPCuspSiegel.projection F _ x) =
            ι (g j) (KPCuspSiegel.projection F _ y) at he
          rw [hι, hι] at he
          apply r.injective
          rw [← hg i, ← hg j]
          exact hbase (Quotient.exact he)
    subst j
    have hxy : x = y := hinj (g i) he
    subst y
    rfl
  have hfs : Function.Surjective f := by
    intro z
    induction z using Quotient.inductionOn with
    | h p =>
      obtain ⟨i, hi⟩ := r.surjective (DoubleCoset.mk D H (π p.2))
      have he : DoubleCoset.mk D H (π (g i)) = DoubleCoset.mk D H (π p.2) := by
        rw [hg i, hi]
      obtain ⟨a, ⟨γ,rfl⟩, b, ⟨u,hu,rfl⟩, hp⟩ := DoubleCoset.eq.mp he
      obtain ⟨ε,v,hv⟩ := (base_relation F ζ hζ U (g i) p.2 γ).mp ⟨⟨u,hu⟩,hp⟩
      refine ⟨⟨i,KPCuspSiegel.projection F _ (γ⁻¹ • p.1)⟩, ?_⟩
      change ι (g i) (KPCuspSiegel.projection F _ (γ⁻¹ • p.1)) = _
      rw [hι]
      apply Quotient.sound
      exact (hs _ _).mpr ⟨γ,ε,v,by simp,hv⟩
  have hfcont : Continuous f := by
    apply continuous_sigma
    intro i
    letI := MulAction.orbitRel (Component F ζ hζ U (g i)) (SymmetricSpace F)
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    have hh : (ι (g i)) ∘ Quotient.mk' =
        (fun x : SymmetricSpace F => Quotient.mk s (x,g i)) := by
      funext x
      exact hι (g i) x
    rw [hh]
    exact continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)
  have hfopen : IsOpenMap f := by
    apply isOpenMap_sigma.mpr
    intro i
    letI := MulAction.orbitRel (Component F ζ hζ U (g i)) (SymmetricSpace F)
    apply IsOpenMap.of_comp continuous_quotient_mk' Quotient.mk'_surjective
    have hh : (ι (g i)) ∘ Quotient.mk' =
        (fun x : SymmetricSpace F => Quotient.mk s (x,g i)) := by
      funext x
      exact hι (g i) x
    rw [hh]
    exact slice_open F ζ hζ U s hs (g i)
  exact ⟨n,hn,g,(Equiv.ofBijective f ⟨hfi,hfs⟩).toHomeomorphOfContinuousOpen hfcont hfopen,
    fun _ _ => rfl⟩

end DedekindZetaZeroFree.KPFiniteAdelicCuspEnds

end
end

section

noncomputable section
open scoped Classical NumberField

namespace DedekindZetaZeroFree.KPFiniteAdelicCuspEnds

open KPCuspGenuineMonodromy

private theorem central_comm' (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (ε : rootsOfUnity 3 F)
    (c : FiniteCover F ζ hζ) : central F ζ hζ ε * c = c * central F ζ hζ ε := by
  apply Subtype.ext
  exact (Subgroup.mem_center_iff.mp
    (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ
      ⟨ε, rfl⟩) c).symm

private theorem component_of_compare (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : CompactOpenLevel (FiniteCover F ζ hζ)) (g : FiniteCover F ζ hζ)
    (γ : KPCuspArithmetic.PGL2 F) (ε η : rootsOfUnity 3 F) (u v : U.toOpenSubgroup)
    (h : finiteRationalLift F ζ hζ γ * (central F ζ hζ ε * g * u) =
      central F ζ hζ η * g * v) : γ ∈ Component F ζ hζ U g := by
  have hc : ∀ δ, finiteBase F ζ hζ (central F ζ hζ δ) = 1 := by
    intro δ
    have : central F ζ hζ δ ∈ (finiteBase F ζ hζ).ker := by
      rw [← (finite_cover_exact F ζ hζ).2.1]
      exact ⟨δ, rfl⟩
    exact this
  have hp := congrArg (finiteBase F ζ hζ) h
  simp only [map_mul, hc, one_mul] at hp
  rw [← MonoidHom.comp_apply, (finite_cover_exact F ζ hζ).2.2.2.1] at hp
  change KPFiniteComponents.diagonal F γ ∈
    (U.toOpenSubgroup.toSubgroup.map (finiteBase F ζ hζ)).map
      (MulAut.conj (finiteBase F ζ hζ g)).toMonoidHom
  refine ⟨finiteBase F ζ hζ ((v : FiniteCover F ζ hζ) * u⁻¹),
    ⟨(v : FiniteCover F ζ hζ) * u⁻¹, U.toOpenSubgroup.mul_mem v.property
      (U.toOpenSubgroup.inv_mem u.property), rfl⟩, ?_⟩
  change finiteBase F ζ hζ g * finiteBase F ζ hζ ((v : FiniteCover F ζ hζ) * u⁻¹) *
    (finiteBase F ζ hζ g)⁻¹ = KPFiniteComponents.diagonal F γ
  rw [map_mul]
  change finiteBase F ζ hζ g * (finiteBase F ζ hζ v * finiteBase F ζ hζ (u : FiniteCover F ζ hζ)⁻¹) *
    (finiteBase F ζ hζ g)⁻¹ = KPFiniteComponents.diagonal F γ
  rw [map_inv]
  apply mul_right_cancel (b := finiteBase F ζ hζ g * finiteBase F ζ hζ u)
  calc
    _ = finiteBase F ζ hζ g * finiteBase F ζ hζ v := by group
    _ = _ := hp.symm

theorem finite_component_scalar_descent
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : CompactOpenLevel (KPCuspGenuineMonodromy.FiniteCover F ζ hζ))
    (s : Setoid (KPCuspGenuineMonodromy.SymmetricSpace F ×
      KPCuspGenuineMonodromy.FiniteCover F ζ hζ))
    (hs : ∀ p p', s.r p p' ↔ ∃ (γ : KPCuspArithmetic.PGL2 F)
      (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup),
      p'.1 = γ • p.1 ∧ p'.2 =
        KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ *
        KPCuspGenuineMonodromy.central F ζ hζ ε * p.2 * u)
    (n : ℕ) (g : Fin n → KPCuspGenuineMonodromy.FiniteCover F ζ hζ)
    (e : (Σ i : Fin n, KPCuspSiegel.OrbitQuotient F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (g i))) ≃ₜ Quotient s)
    (he : ∀ i x, e ⟨i, KPCuspSiegel.projection F _ x⟩ = Quotient.mk s (x,g i))
    (L : ∀ i, KPCuspGenuineMonodromy.LineOutput F ζ hζ U (g i))
    (S : Submodule ℂ (KPCuspGenuineMonodromy.SymmetricSpace F ×
      KPCuspGenuineMonodromy.FiniteCover F ζ hζ → ℂ))
    (hS : ∀ H, H ∈ S ↔
      (∀ x c (γ : KPCuspArithmetic.PGL2 F),
        H (γ • x, KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ * c) = H (x,c)) ∧
      (∀ x c (ε : rootsOfUnity 3 F),
        H (x, KPCuspGenuineMonodromy.central F ζ hζ ε * c) =
          (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * H (x,c)) ∧
      (∀ x c (u : U.toOpenSubgroup), H (x, c * u) = H (x,c))) :
    ∃ r : S ≃ₗ[ℂ] (∀ i : Fin n,
      KPCuspGenuineMonodromy.sections F ζ hζ U (g i) (L i).rho),
      ∀ H i x, (r H i).val x = H.val (x,g i) := by
  classical
  let R := fun (p : SymmetricSpace F × FiniteCover F ζ hζ) (i : Fin n)
    (x : SymmetricSpace F) (γ : KPCuspArithmetic.PGL2 F)
    (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup) =>
      p.1 = γ • x ∧ p.2 = finiteRationalLift F ζ hζ γ * (central F ζ hζ ε * g i * u)
  have hex : ∀ p, ∃ i x γ ε u, R p i x γ ε u := by
    intro p
    obtain ⟨⟨i, q⟩, hq⟩ := e.surjective (Quotient.mk s p)
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    change e ⟨i, KPCuspSiegel.projection F _ x⟩ = Quotient.mk s p at hq
    rw [he] at hq
    obtain ⟨γ, ε, u, hx, hc⟩ := (hs _ _).mp (Quotient.exact hq)
    exact ⟨i, x, γ, ε, u, hx, by simpa [mul_assoc] using hc⟩
  have hind : ∀ p i x γ ε u j y δ η v,
      R p i x γ ε u → R p j y δ η v → i = j := by
    intro p i x γ ε u j y δ η v hi hj
    have hqi : e ⟨i, KPCuspSiegel.projection F _ x⟩ = Quotient.mk s p := by
      rw [he]
      apply Quotient.sound
      apply (hs _ _).mpr
      exact ⟨γ, ε, u, hi.1, by simpa [mul_assoc] using hi.2⟩
    have hqj : e ⟨j, KPCuspSiegel.projection F _ y⟩ = Quotient.mk s p := by
      rw [he]
      apply Quotient.sound
      apply (hs _ _).mpr
      exact ⟨δ, η, v, hj.1, by simpa [mul_assoc] using hj.2⟩
    exact congrArg Sigma.fst (e.injective (hqi.trans hqj.symm))
  have hvalue : ∀ p i x γ ε u y δ η v
      (A : automorphicScalars F ζ hζ U (g i)),
      R p i x γ ε u → R p i y δ η v →
      A.val (x, central F ζ hζ ε * g i * u) =
        A.val (y, central F ζ hζ η * g i * v) := by
    intro p i x γ ε u y δ η v A hi hj
    have hc : finiteRationalLift F ζ hζ (δ⁻¹ * γ) *
        (central F ζ hζ ε * g i * u) = central F ζ hζ η * g i * v := by
      rw [map_mul, map_inv, mul_assoc, ← hi.2, hj.2]
      group
    let k : Component F ζ hζ U (g i) :=
      ⟨δ⁻¹ * γ, component_of_compare F ζ hζ U (g i) _ ε η u v hc⟩
    have hx : (k : KPCuspArithmetic.PGL2 F) • x = y := by
      change (δ⁻¹ * γ) • x = y
      rw [mul_smul, ← hi.1, hj.1, inv_smul_smul]
    have hv := A.property.2.2.2 k x (central F ζ hζ ε * g i * u)
    rw [hx, hc] at hv
    exact hv.symm
  let ri := fun p => (hex p).choose
  let rx := fun p => (hex p).choose_spec.choose
  let rg := fun p => (hex p).choose_spec.choose_spec.choose
  let re := fun p => (hex p).choose_spec.choose_spec.choose_spec.choose
  let ru := fun p => (hex p).choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hr : ∀ p, R p (ri p) (rx p) (rg p) (re p) (ru p) := fun p =>
    (hex p).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let V := ∀ i : Fin n, sections F ζ hζ U (g i) (L i).rho
  let a : V → ∀ i, automorphicScalars F ζ hζ U (g i) := fun f i =>
    (sectionEquiv F ζ hζ U (g i) (L i).rho (L i).finite_comparison).symm (f i)
  have ha : ∀ f i x, (a f i).val (x,g i) = (f i).val x := by
    intro f i x
    exact congrArg (fun t : sections F ζ hζ U (g i) (L i).rho => t.val x)
      ((sectionEquiv F ζ hζ U (g i) (L i).rho (L i).finite_comparison).apply_symm_apply (f i))
  let E : V → (SymmetricSpace F × FiniteCover F ζ hζ → ℂ) := fun f p =>
    (a f (ri p)).val (rx p, central F ζ hζ (re p) * g (ri p) * ru p)
  have hE : ∀ f p i x γ ε u, R p i x γ ε u →
      E f p = (a f i).val (x, central F ζ hζ ε * g i * u) := by
    intro f p i x γ ε u hp
    have hi := hind p (ri p) (rx p) (rg p) (re p) (ru p) i x γ ε u (hr p) hp
    have hrp := hr p
    dsimp only [E]
    rw [hi] at hrp ⊢
    exact hvalue p i (rx p) (rg p) (re p) (ru p) x γ ε u (a f i) hrp hp
  have hEmem : ∀ f : V, E f ∈ S := by
    intro f
    apply (hS _).mpr
    refine ⟨?_, ?_, ?_⟩
    · intro x c γ
      obtain ⟨i, y, δ, ε, u, hp⟩ := hex (x,c)
      dsimp only [R, Prod.fst, Prod.snd] at hp
      rw [hE f (x,c) i y δ ε u hp]
      apply hE f _ i y (γ * δ) ε u
      exact ⟨by change γ • x = (γ * δ) • y; rw [hp.1, mul_smul],
        by simp only [Prod.snd]; rw [hp.2, map_mul]; simp only [mul_assoc]⟩
    · intro x c ε
      obtain ⟨i, y, δ, η, u, hp⟩ := hex (x,c)
      dsimp only [R, Prod.fst, Prod.snd] at hp
      have ht : R (x, central F ζ hζ ε * c) i y δ (ε * η) u := by
        refine ⟨hp.1, ?_⟩
        dsimp only [Prod.snd]
        rw [hp.2, map_mul]
        simp only [← mul_assoc]
        rw [central_comm' F ζ hζ ε (finiteRationalLift F ζ hζ δ)]
      rw [hE f _ i y δ (ε * η) u ht, hE f _ i y δ η u hp]
      rw [map_mul]
      have hv := (a f i).property.2.1 y (central F ζ hζ η * g i * u) ε
      simpa only [mul_assoc] using hv
    · intro x c u
      obtain ⟨i, y, δ, ε, v, hp⟩ := hex (x,c)
      dsimp only [R, Prod.fst, Prod.snd] at hp
      have ht : R (x, c * u) i y δ ε (v * u) := by
        refine ⟨hp.1, ?_⟩
        change c * (u : FiniteCover F ζ hζ) = finiteRationalLift F ζ hζ δ *
          (central F ζ hζ ε * g i * ((v : FiniteCover F ζ hζ) * u))
        rw [hp.2]
        simp only [mul_assoc]
      rw [hE f _ i y δ ε (v * u) ht, hE f _ i y δ ε v hp]
      have hv := (a f i).property.2.2.1 y (central F ζ hζ ε * g i * v) u
      change (a f i).val (y, central F ζ hζ ε * g i * ((v : FiniteCover F ζ hζ) * u)) = _
      simpa only [mul_assoc] using hv
  let T : S →ₗ[ℂ] V := {
    toFun := fun H i => ⟨fun x => H.val (x,g i), by
      have hH := (hS H.val).mp H.property
      refine ⟨?_, ?_⟩
      · intro x ε hε
        have hc := hH.2.1 x (g i) ε
        rw [central_comm' F ζ hζ ε (g i)] at hc
        exact hc.symm.trans (hH.2.2 x (g i) ⟨central F ζ hζ ε, hε⟩)
      · intro γ x
        obtain ⟨u, hu⟩ := (L i).finite_comparison γ
        have hv := hH.1 x (g i) γ
        rw [hu, hH.2.2, hH.2.1] at hv
        have hv' := congrArg (fun z : ℂ => (chi F ζ hζ ((L i).rho γ) : ℂ) * z) hv
        simpa [map_inv, mul_assoc] using hv'⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hTinj : Function.Injective T := by
    intro H J ht
    apply Subtype.ext
    funext p
    obtain ⟨i, x, γ, ε, u, hp⟩ := hex p
    have hH := (hS H.val).mp H.property
    have hJ := (hS J.val).mp J.property
    rcases p with ⟨y,c⟩
    dsimp only [R, Prod.fst, Prod.snd] at hp
    rw [hp.1, hp.2, hH.1, hJ.1, hH.2.2, hJ.2.2, hH.2.1, hJ.2.1]
    exact congrArg ((chi F ζ hζ ε : ℂ) * ·)
      (congrArg (fun f : V => (f i).val x) ht)
  have hTsurj : Function.Surjective T := by
    intro f
    refine ⟨⟨E f, hEmem f⟩, ?_⟩
    funext i
    apply Subtype.ext
    funext x
    change E f (x,g i) = (f i).val x
    have hp : R (x,g i) i x 1 1 1 := by simp [R]
    rw [hE f _ i x 1 1 1 hp]
    simpa using ha f i x
  exact ⟨LinearEquiv.ofBijective T ⟨hTinj, hTsurj⟩, fun H i x => rfl⟩

end DedekindZetaZeroFree.KPFiniteAdelicCuspEnds

end
end

section

noncomputable section
open scoped Classical NumberField
open MeasureTheory

namespace DedekindZetaZeroFree
namespace KPFiniteCuspAtlas

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def genuineScalars (U : CompactOpenLevel (FiniteCover F ζ hζ)) :
    Submodule ℂ (SymmetricSpace F × FiniteCover F ζ hζ → ℂ) where
  carrier := {H |
    (∀ x c (γ : KPCuspArithmetic.PGL2 F),
      H (γ • x, KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ * c) = H (x,c)) ∧
    (∀ x c (ε : rootsOfUnity 3 F),
      H (x, KPCuspGenuineMonodromy.central F ζ hζ ε * c) =
        (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * H (x,c)) ∧
    (∀ x c (u : U.toOpenSubgroup), H (x,c * u) = H (x,c))}
  zero_mem' := ⟨by intro x c γ; simp, by intro x c ε; simp,
    by intro x c u; simp⟩
  add_mem' := by
    rintro f g ⟨hf1, hf2, hf3⟩ ⟨hg1, hg2, hg3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x c γ; simp only [Pi.add_apply]; rw [hf1 x c γ, hg1 x c γ]
    · intro x c ε; simp only [Pi.add_apply]; rw [hf2 x c ε, hg2 x c ε, mul_add]
    · intro x c u; simp only [Pi.add_apply]; rw [hf3 x c u, hg3 x c u]
  smul_mem' := by
    rintro a f ⟨hf1, hf2, hf3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x c γ; simp only [Pi.smul_apply]; rw [hf1 x c γ]
    · intro x c ε; simp only [Pi.smul_apply, smul_eq_mul]; rw [hf2 x c ε]; ring
    · intro x c u; simp only [Pi.smul_apply]; rw [hf3 x c u]

def componentMap (U : CompactOpenLevel (FiniteCover F ζ hζ))
    (g : FiniteCover F ζ hζ) :
    KPCuspSiegel.OrbitQuotient F (KPCuspGenuineMonodromy.Component F ζ hζ U g) →
      rawXU F ζ hζ U :=
  Quotient.lift (fun x => Quotient.mk _ (x,g)) (by
    intro x y h
    obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    obtain ⟨ε, u, hu⟩ := KPCuspGenuineMonodromy.finiteComparison_exists F ζ hζ U g γ
    apply Eq.symm
    apply Quotient.sound
    refine ⟨γ, ε⁻¹, u⁻¹, hγ.symm, ?_⟩
    change g = _
    rw [← central_comm F ζ hζ ε⁻¹
      (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ)]
    rw [mul_assoc (KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹)
      (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ) g, hu]
    simp [map_inv, mul_assoc])

def endSet (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (σ : KPCuspArithmetic.PGL2 F) (T : ℝ) :
    Set (KPCuspSiegel.OrbitQuotient F Γ) :=
  KPCuspSiegel.projection F Γ '' KPCuspSiegel.highCusp F σ T

def endMap (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (q : KPCuspArithmetic.Cusp F) (σ : KPCuspArithmetic.PGL2 F) (T : ℝ) :
    KPCuspCharts.HighQuotient F
      (KPCuspArithmetic.conjugatedStabilizer F Γ q σ) T →
        KPCuspSiegel.OrbitQuotient F Γ :=
  Quotient.lift (fun p => KPCuspSiegel.projection F Γ
    (KPCuspSiegel.action F σ (KPCuspCharts.toArch F p.val))) (by
    intro p p' h
    obtain ⟨s, hs⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    apply Quotient.sound
    apply MulAction.orbitRel_apply.mpr
    apply MulAction.mem_orbit_iff.mpr
    refine ⟨KPCuspGenuineMonodromy.cuspInclusion F Γ q σ s, ?_⟩
    change (KPCuspGenuineMonodromy.cuspInclusion F Γ q σ s :
      KPCuspArithmetic.PGL2 F) • (σ • KPCuspCharts.toArch F p'.val) =
        σ • KPCuspCharts.toArch F p.val
    rw [KPCuspGenuineMonodromy.cuspInclusion_formula]
    simp only [mul_smul, inv_smul_smul]
    exact congrArg (fun z => σ • z) hs)

theorem endMap_range (hd : 0 < KPCuspLogShape.dimension F)
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (q : KPCuspArithmetic.Cusp F) (σ : KPCuspArithmetic.PGL2 F) (T : ℝ) :
    Set.range (endMap F Γ q σ T) = endSet F Γ σ T := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    induction p using Quotient.inductionOn with
    | h p =>
      refine ⟨σ • KPCuspCharts.toArch F p.val, ?_, rfl⟩
      refine ⟨KPCuspCharts.toArch F p.val, ?_, rfl⟩
      change T < KPCuspLogShape.meanHeight _ (KPCuspCharts.toArch F p.val)
      rw [KPCuspCharts.toArch_meanHeight F hd]
      exact p.property
  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    let p := (KPCuspCharts.toArchHomeomorph F hd).symm y
    have hp : KPCuspCharts.toArch F p = y :=
      (KPCuspCharts.toArchHomeomorph F hd).apply_symm_apply y
    have ht : T < p.2 := by
      rw [← KPCuspCharts.toArch_meanHeight F hd p, hp]
      exact hy
    refine ⟨Quotient.mk _ (⟨p, ht⟩ : {p : KPCuspCharts.Coordinates F // T < p.2}), ?_⟩
    change KPCuspSiegel.projection F Γ (σ • KPCuspCharts.toArch F p) = _
    rw [hp]
    rfl

def quotientVolume (Γ : Subgroup (KPCuspArithmetic.PGL2 F))
    (A : Set (SymmetricSpace F)) : Measure (KPCuspSiegel.OrbitQuotient F Γ) :=
  Measure.map (KPCuspSiegel.projection F Γ)
    ((KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict A)

structure ComponentAtlas
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : CompactOpenLevel (FiniteCover F ζ hζ)) (g : FiniteCover F ζ hζ)
    (line : KPCuspGenuineMonodromy.LineOutput F ζ hζ U g) where
  cuspCount : ℕ
  positive_cuspCount : 0 < cuspCount
  cusp : Fin cuspCount → KPCuspArithmetic.Cusp F
  representative : Fin cuspCount → KPCuspArithmetic.PGL2 F
  representative_formula : ∀ a, representative a • KPCuspArithmetic.infinity F = cusp a
  exhaustive : ∀ q : KPCuspArithmetic.Cusp F,
    ∃ (a : Fin cuspCount) (γ : KPCuspGenuineMonodromy.Component F ζ hζ U g),
      γ • cusp a = q
  inequivalent : ∀ (a b : Fin cuspCount), a ≠ b →
    ∀ γ : KPCuspGenuineMonodromy.Component F ζ hζ U g, γ • cusp a ≠ cusp b
  threshold : ℝ
  parabolic : ∀ a, KPCuspCharts.ParabolicData F
    (KPCuspArithmetic.conjugatedStabilizer F
      (KPCuspGenuineMonodromy.Component F ζ hζ U g) (cusp a) (representative a))
  geometry : ∀ a, KPCuspCharts.ChartOutput F hF _ (parabolic a)
  monodromy : ∀ a, KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ)
    _ (parabolic a)
    (line.rho.comp (KPCuspGenuineMonodromy.cuspInclusion F
      (KPCuspGenuineMonodromy.Component F ζ hζ U g) (cusp a) (representative a)))
    (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U)
  frequencies : ∀ a, KPCuspFrequencyGap.CuspOutput (ζ := ζ) (hζ := hζ)
    _ (parabolic a)
    (line.rho.comp (KPCuspGenuineMonodromy.cuspInclusion F
      (KPCuspGenuineMonodromy.Component F ζ hζ U g) (cusp a) (representative a)))
    (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U) (monodromy a)
  boundedShapes : Fin cuspCount → Set (KPCuspCharts.Shape F)
  compact_boundedShapes : ∀ a, IsCompact (boundedShapes a)
  shapes_cover : ∀ a (b : KPCuspCharts.Shape F), ∃ b' ∈ boundedShapes a,
    (QuotientAddGroup.mk b : KPCuspCharts.Base F hF
      (parabolic a).E (parabolic a).integralUnits) = QuotientAddGroup.mk b'

  frequencyGap : ℝ
  positive_frequencyGap : 0 < frequencyGap
  shortest_frequency : ∀ a (b : KPCuspCharts.Shape F), b ∈ boundedShapes a →
    ∀ ξ : KPCuspFrequencyGap.Frequency _ (parabolic a)
      (line.rho.comp (KPCuspGenuineMonodromy.cuspInclusion F
        (KPCuspGenuineMonodromy.Component F ζ hζ U g) (cusp a) (representative a))),
    (ξ : KPCuspFrequencyGap.Euclidean (KPCuspLogShape.dimension F)) ≠ 0 →
      frequencyGap ≤ KPCuspFrequencyGap.shapeEnergy b ξ

  constant_rank : ∀ a, Module.finrank ℂ
    (KPCuspFrequencyGap.constantSections (ζ := ζ) (hζ := hζ) _ (parabolic a)
      (line.rho.comp (KPCuspGenuineMonodromy.cuspInclusion F
        (KPCuspGenuineMonodromy.Component F ζ hζ U g) (cusp a) (representative a)))
      (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U)) ≤ 1
  constant_finite : ∀ a, FiniteDimensional ℂ
    (KPCuspFrequencyGap.constantSections (ζ := ζ) (hζ := hζ) _ (parabolic a)
      (line.rho.comp (KPCuspGenuineMonodromy.cuspInclusion F
        (KPCuspGenuineMonodromy.Component F ζ hζ U g) (cusp a) (representative a)))
      (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U))
  open_ends : ∀ a, IsOpen (endSet F
    (KPCuspGenuineMonodromy.Component F ζ hζ U g) (representative a) threshold)
  disjoint_ends : Pairwise fun a b : Fin cuspCount => Disjoint
    (endSet F (KPCuspGenuineMonodromy.Component F ζ hζ U g) (representative a) threshold)
    (endSet F (KPCuspGenuineMonodromy.Component F ζ hζ U g) (representative b) threshold)
  compact_core : IsCompact ((Set.univ :
    Set (KPCuspSiegel.OrbitQuotient F (KPCuspGenuineMonodromy.Component F ζ hζ U g))) \
      (⋃ a, endSet F (KPCuspGenuineMonodromy.Component F ζ hζ U g)
        (representative a) threshold))
  end_embedding : ∀ a, Topology.IsEmbedding (endMap F
    (KPCuspGenuineMonodromy.Component F ζ hζ U g) (cusp a) (representative a) threshold)
  end_range : ∀ a, Set.range (endMap F
    (KPCuspGenuineMonodromy.Component F ζ hζ U g) (cusp a) (representative a) threshold) =
      endSet F (KPCuspGenuineMonodromy.Component F ζ hζ U g) (representative a) threshold
  fundamentalDomain : Set (SymmetricSpace F)
  measurable_fundamentalDomain : MeasurableSet fundamentalDomain
  isFundamentalDomain : IsFundamentalDomain
    (KPCuspGenuineMonodromy.Component F ζ hζ U g) fundamentalDomain
    (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F))

  end_volume : ∀ a,
    Measure.map (endMap F (KPCuspGenuineMonodromy.Component F ζ hζ U g)
      (cusp a) (representative a) threshold)
      (Measure.map ((geometry a).highPresentation threshold)
        ((geometry a).sectionMeasure.prod
          (Measure.comap (Subtype.val : Set.Ioi threshold → ℝ)
            (KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F))))) =
    (quotientVolume F (KPCuspGenuineMonodromy.Component F ζ hζ U g)
      fundamentalDomain).restrict
      (endSet F (KPCuspGenuineMonodromy.Component F ζ hζ U g) (representative a) threshold)

structure Atlas (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : CompactOpenLevel (FiniteCover F ζ hζ)) where
  componentCount : ℕ
  positive_componentCount : 0 < componentCount
  representative : Fin componentCount → FiniteCover F ζ hζ
  components : (Σ i : Fin componentCount,
    KPCuspSiegel.OrbitQuotient F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (representative i))) ≃ₜ rawXU F ζ hζ U
  components_formula : ∀ i x, components ⟨i,x⟩ = componentMap F ζ hζ U (representative i) x
  line : ∀ i, KPCuspGenuineMonodromy.LineOutput F ζ hζ U (representative i)
  scalar_realization : genuineScalars F ζ hζ U ≃ₗ[ℂ]
    (∀ i : Fin componentCount, KPCuspGenuineMonodromy.sections F ζ hζ U
      (representative i) (line i).rho)
  scalar_realization_formula : ∀ H i x,
    (scalar_realization H i).val x = H.val (x, representative i)
  cuspAtlas : ∀ i, ComponentAtlas F ζ hζ hF U (representative i) (line i)

  threshold : ℝ
  common_threshold : ∀ i, (cuspAtlas i).threshold = threshold

  compact_core : IsCompact ((Set.univ : Set (rawXU F ζ hζ U)) \
    (⋃ i : Fin componentCount, ⋃ a : Fin (cuspAtlas i).cuspCount,
      componentMap F ζ hζ U (representative i) ''
        endSet F (KPCuspGenuineMonodromy.Component F ζ hζ U (representative i))
          ((cuspAtlas i).representative a) threshold))

  norm_transitions : ∀ i (b : SymmetricSpace F → rootsOfUnity 3 F),
    IsLocallyConstant b → ∀ (γ : KPCuspGenuineMonodromy.Component F ζ hζ U (representative i))
      (x : SymmetricSpace F) (a : ℂ),
    ‖(KPCuspGenuineMonodromy.chi F ζ hζ
      (KPCuspGenuineMonodromy.chartMultiplier F ζ hζ U (representative i)
        (line i).rho b γ x) : ℂ) * a‖ = ‖a‖

private def componentAtlasOfEndData
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : CompactOpenLevel (FiniteCover F ζ hζ)) (g : FiniteCover F ζ hζ)
    (line : KPCuspGenuineMonodromy.LineOutput F ζ hζ U g)
    (D : KPFiniteAdelicCuspEnds.ComponentEndData F ζ hζ hF U g line
      (endSet F) (endMap F) (quotientVolume F)) :
    ComponentAtlas F ζ hζ hF U g line where
  cuspCount := D.cuspCount
  positive_cuspCount := D.positive_cuspCount
  cusp := D.cusp
  representative := D.representative
  representative_formula := D.representative_formula
  exhaustive := D.exhaustive
  inequivalent := D.inequivalent
  threshold := D.threshold
  parabolic := D.parabolic
  geometry := D.geometry
  monodromy := D.monodromy
  frequencies := D.frequencies
  boundedShapes := D.boundedShapes
  compact_boundedShapes := D.compact_boundedShapes
  shapes_cover := D.shapes_cover
  frequencyGap := D.frequencyGap
  positive_frequencyGap := D.positive_frequencyGap
  shortest_frequency := D.shortest_frequency
  constant_rank := D.constant_rank
  constant_finite := D.constant_finite
  open_ends := D.open_ends
  disjoint_ends := D.disjoint_ends
  compact_core := D.compact_core
  end_embedding := D.end_embedding
  end_range := D.end_range
  fundamentalDomain := D.fundamentalDomain
  measurable_fundamentalDomain := D.measurable_fundamentalDomain
  isFundamentalDomain := D.isFundamentalDomain
  end_volume := D.end_volume

end KPFiniteCuspAtlas

set_option maxHeartbeats 800000 in

theorem kp_cont_finite_cusp_atlas
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ)) :
    ∃ hF : NumberField.InfinitePlace.nrRealPlaces F = 0,
      KPCuspLogShape.dimension F = Module.finrank ℚ F / 2 ∧
      Nonempty (KPFiniteCuspAtlas.Atlas F ζ hζ hF U) := by
  letI := primitive12_totallyComplex F ζ hζ
  refine ⟨NumberField.IsTotallyComplex.nrRealPlaces_eq_zero F,
    ?_, ?_⟩
  · change NumberField.InfinitePlace.nrComplexPlaces F = Module.finrank ℚ F / 2
    rw [NumberField.IsTotallyComplex.finrank]
    omega
  · let hF := NumberField.IsTotallyComplex.nrRealPlaces_eq_zero F
    obtain ⟨n, hn, g, e, he⟩ :=
      KPFiniteAdelicCuspEnds.finite_spherical_components F ζ hζ U
        (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U) (fun _ _ => Iff.rfl)
        (KPFiniteCuspAtlas.componentMap F ζ hζ U) (fun _ _ => rfl)
    let L : ∀ i : Fin n, KPCuspGenuineMonodromy.LineOutput F ζ hζ U (g i) :=
      fun i => Classical.choice (KPCuspGenuineMonodromy.lineOutput_exists F ζ hζ U (g i))
    obtain ⟨r, hr⟩ := KPFiniteAdelicCuspEnds.finite_component_scalar_descent F ζ hζ U
      (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U) (fun _ _ => Iff.rfl)
      n g e (fun i x => he i (KPCuspSiegel.projection F _ x)) L
      (KPFiniteCuspAtlas.genuineScalars F ζ hζ U) (fun _ => Iff.rfl)
    have hdata := fun i : Fin n =>
      KPFiniteAdelicCuspEnds.component_ends_exist F ζ hζ hF U (g i) (L i)
        (KPFiniteCuspAtlas.endSet F) (KPFiniteCuspAtlas.endMap F)
        (KPFiniteCuspAtlas.quotientVolume F)
        (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)
    choose T₀ hT₀ using hdata
    obtain ⟨T, hT⟩ := Finite.exists_le T₀
    choose D hD using fun i : Fin n => hT₀ i T (hT i)
    let A : ∀ i : Fin n, KPFiniteCuspAtlas.ComponentAtlas F ζ hζ hF U (g i) (L i) :=
      fun i => KPFiniteCuspAtlas.componentAtlasOfEndData F ζ hζ hF U (g i) (L i) (D i)
    have hA : ∀ i, (A i).threshold = T := hD
    refine ⟨{
      componentCount := n
      positive_componentCount := hn
      representative := g
      components := e
      components_formula := he
      line := L
      scalar_realization := r
      scalar_realization_formula := hr
      cuspAtlas := A
      threshold := T
      common_threshold := hA
      compact_core := ?_
      norm_transitions := ?_ }⟩
    · apply KPFiniteAdelicCuspEnds.compact_core_of_finite_components e
        (fun i => KPFiniteCuspAtlas.componentMap F ζ hζ U (g i)) he
        (fun i => Fin (A i).cuspCount)
        (fun i a => KPFiniteCuspAtlas.endSet F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (g i)) ((A i).representative a) T)
      intro i
      rw [← hA i]
      exact (A i).compact_core
    · intro i b hb γ x a
      rw [norm_mul, (L i).unitary, one_mul]

end DedekindZetaZeroFree

end
end

end
