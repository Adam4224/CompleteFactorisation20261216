-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0356
public import DZ436.P0362

@[expose] public section

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.InducedJetsAndFinalTopology
section






open scoped NumberField Classical NNReal BigOperators Pointwise
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

local instance smoothTopology2 (P : Polarization F ζ hζ) :
    TopologicalSpace (Smooth F ζ hζ P) :=
  KPGlobalTorusFunctionData.torusSmoothTopology F ζ hζ P

abbrev GroupArch := InfinitePlace F → Fin 3 → ℂ

def groupArchDomain : Set (GroupArch F) := {z | ∀ w, z w 1 ≠ 0}

def groupArchTuple (z : GroupArch F) : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ := by
  refine ⟨fun v => ?_, ?_⟩
  · cases v with
    | inl w =>
      let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)
      let y : w.Completionˣ := if h : z w 1 = 0 then 1
        else Units.mk0 (e.symm (z w 1)) (by
          intro h0
          apply h
          simpa using congrArg e h0)
      exact KPStandardLocalRootLifts.LowerN F ζ hζ (Sum.inl w) (e.symm (z w 0)) *
        KPStandardLocalRootLifts.A F ζ hζ (Sum.inl w) y *
        KPStandardLocalRootLifts.N F ζ hζ (Sum.inl w) (e.symm (z w 2))
    | inr q => exact 1
  · apply Filter.Eventually.of_forall
    intro v
    cases v with
    | inl w => exact Subgroup.mem_top _
    | inr q => exact Subgroup.one_mem _

def groupArchChart (z : GroupArch F) : G F ζ hζ :=
  KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (groupArchTuple F ζ hζ z))

 theorem groupArchDomain_open : IsOpen (groupArchDomain F) := by
  have h : groupArchDomain F = ⋂ w : InfinitePlace F, {z : GroupArch F | z w 1 ≠ 0} := by
    ext z
    simp [groupArchDomain]
  rw [h]
  apply isOpen_iInter_of_finite
  intro w
  exact isOpen_ne_fun ((continuous_apply 1).comp (continuous_apply w)) continuous_const

def InducedFunctions (P : Polarization F ζ hζ) :
    Submodule ℂ (G F ζ hζ → Smooth F ζ hζ P) where
  carrier := {f | ∀ (t : E F ζ hζ) (x : KPGlobalTorusFunctionData.Adeles F) (g : G F ζ hζ),
    f ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
      KPGlobalTorusFunctionData.deltaHalf F ζ hζ t •
        KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ P t (f g)}
  zero_mem' := by
    intro t x g
    simp
  add_mem' := by
    intro f k hf hk t x g
    simp only [Pi.add_apply, hf t x g, hk t x g, map_add, smul_add]
  smul_mem' := by
    intro c f hf t x g
    simp only [Pi.smul_apply, hf t x g, map_smul]
    exact smul_comm _ _ _

def InducedLevel (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    Submodule ℂ (InducedFunctions F ζ hζ P) where
  carrier := {f | (∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => (f.val (groupArchChart F ζ hζ z * g)).val.val 1) (groupArchDomain F)) ∧
    ∀ (g : G F ζ hζ) (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J),
      f.val (g * j.val) = f.val g}
  zero_mem' := by
    constructor
    · intro g; exact contDiffOn_const
    · intro g j; rfl
  add_mem' := by
    intro f k hf hk
    constructor
    · intro g; exact (hf.1 g).add (hk.1 g)
    · intro g j
      change f.val (g * j.val) + k.val (g * j.val) = f.val g + k.val g
      rw [hf.2 g j, hk.2 g j]
  smul_mem' := by
    intro c f hf
    constructor
    · intro g; exact contDiffOn_const.smul (hf.1 g)
    · intro g j
      change c • f.val (g * j.val) = c • f.val g
      rw [hf.2 g j]

def Induced (P : Polarization F ζ hζ) : Submodule ℂ (InducedFunctions F ζ hζ P) :=
  ⨆ J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ, InducedLevel F ζ hζ P J

local instance inducedFunctionsAddGroup (P : Polarization F ζ hζ) :
    AddCommGroup (InducedFunctions F ζ hζ P) := @Submodule.addCommGroup ℂ (G F ζ hζ → Smooth F ζ hζ P)
      inferInstance inferInstance inferInstance (InducedFunctions F ζ hζ P)

local instance inducedLevelAddGroup (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    AddCommGroup (InducedLevel F ζ hζ P J) := @Submodule.addCommGroup ℂ (InducedFunctions F ζ hζ P)
      inferInstance inferInstance inferInstance (InducedLevel F ζ hζ P J)

local instance inducedAddGroup (P : Polarization F ζ hζ) :
    AddCommGroup (Induced F ζ hζ P) := @Submodule.addCommGroup ℂ (InducedFunctions F ζ hζ P)
      inferInstance inferInstance inferInstance (Induced F ζ hζ P)

def inducedJetBound (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (g : G F ζ hζ) (n : ℕ)
    (K : KPGlobalTorusFunctionData.JetCompact (groupArchDomain F))
    (f : InducedLevel F ζ hζ P J) : ℝ :=
  sSup ((fun z => ‖iteratedFDerivWithin ℝ n
    (fun y => (f.val.val (groupArchChart F ζ hζ y * g)).val.val 1)
    (groupArchDomain F) z‖) '' K.set)

private theorem jet_image_bdd (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (g : G F ζ hζ) (n : ℕ)
    (K : KPGlobalTorusFunctionData.JetCompact (groupArchDomain F))
    (f : InducedLevel F ζ hζ P J) :
    BddAbove ((fun z => ‖iteratedFDerivWithin ℝ n
      (fun y => (f.val.val (groupArchChart F ζ hζ y * g)).val.val 1)
      (groupArchDomain F) z‖) '' K.set) := by
  apply K.compact.bddAbove_image
  apply ContinuousOn.mono _ K.inside
  exact ((f.property.1 g).continuousOn_iteratedFDerivWithin (by simp)
    (groupArchDomain_open F).uniqueDiffOn).norm

 theorem inducedJetBound_add_le (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (g : G F ζ hζ) (n : ℕ)
    (K : KPGlobalTorusFunctionData.JetCompact (groupArchDomain F))
    (f h : InducedLevel F ζ hζ P J) :
    inducedJetBound F ζ hζ P J g n K (f + h) ≤
      inducedJetBound F ζ hζ P J g n K f + inducedJetBound F ζ hζ P J g n K h := by
  by_cases hK : K.set.Nonempty
  · apply csSup_le (hK.image _)
    rintro r ⟨z, hz, rfl⟩
    have hzU := K.inside hz
    change ‖iteratedFDerivWithin ℝ n
      ((fun y => (f.val.val (groupArchChart F ζ hζ y * g)).val.val 1) +
       (fun y => (h.val.val (groupArchChart F ζ hζ y * g)).val.val 1))
      (groupArchDomain F) z‖ ≤ _
    rw [iteratedFDerivWithin_add_apply
      ((f.property.1 g z hzU).of_le (by simp))
      ((h.property.1 g z hzU).of_le (by simp))
      (groupArchDomain_open F).uniqueDiffOn hzU]
    exact (norm_add_le _ _).trans (add_le_add
      (le_csSup (jet_image_bdd F ζ hζ P J g n K f) (Set.mem_image_of_mem _ hz))
      (le_csSup (jet_image_bdd F ζ hζ P J g n K h) (Set.mem_image_of_mem _ hz)))
  · have hE : K.set = ∅ := Set.not_nonempty_iff_eq_empty.mp hK
    simp [inducedJetBound, hE, Real.sSup_empty]

private theorem norm_jet_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} {v : V} {n : ℕ} {f : V → ℂ} (c : ℂ)
    (hf : ContDiffWithinAt ℝ n f s v) (hs : UniqueDiffOn ℝ s) (hv : v ∈ s) :
    ‖iteratedFDerivWithin ℝ n (c • f) s v‖ =
      ‖c‖ * ‖iteratedFDerivWithin ℝ n f s v‖ := by
  rw [iteratedFDerivWithin_const_smul_apply (R := ℂ) hf hs hv, norm_smul]

 theorem inducedJetBound_smul (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (g : G F ζ hζ) (n : ℕ)
    (K : KPGlobalTorusFunctionData.JetCompact (groupArchDomain F))
    (c : ℂ) (f : InducedLevel F ζ hζ P J) :
    inducedJetBound F ζ hζ P J g n K (c • f) = ‖c‖ * inducedJetBound F ζ hζ P J g n K f := by
  unfold inducedJetBound
  have hEq : (fun z => ‖iteratedFDerivWithin ℝ n
      (fun y => ((c • f).val.val (groupArchChart F ζ hζ y * g)).val.val 1)
      (groupArchDomain F) z‖) '' K.set =
      ‖c‖ • ((fun z => ‖iteratedFDerivWithin ℝ n
      (fun y => (f.val.val (groupArchChart F ζ hζ y * g)).val.val 1)
      (groupArchDomain F) z‖) '' K.set) := by
    change _ = (fun r : ℝ => ‖c‖ • r) '' ((fun z => ‖iteratedFDerivWithin ℝ n
      (fun y => (f.val.val (groupArchChart F ζ hζ y * g)).val.val 1)
      (groupArchDomain F) z‖) '' K.set)
    rw [Set.image_image]
    apply Set.image_congr
    intro z hz
    change ‖iteratedFDerivWithin ℝ n
      (c • (fun y => (f.val.val (groupArchChart F ζ hζ y * g)).val.val 1))
      (groupArchDomain F) z‖ = ‖c‖ * ‖iteratedFDerivWithin ℝ n
      (fun y => (f.val.val (groupArchChart F ζ hζ y * g)).val.val 1)
      (groupArchDomain F) z‖
    exact norm_jet_smul c
      ((f.property.1 g z (K.inside hz)).of_le (by simp))
      (groupArchDomain_open F).uniqueDiffOn (K.inside hz)
  rw [hEq]
  exact Real.sSup_smul_of_nonneg (α := ℝ) (norm_nonneg c) _

def inducedJet (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (g : G F ζ hζ) (n : ℕ)
    (K : KPGlobalTorusFunctionData.JetCompact (groupArchDomain F)) :
    Seminorm ℂ (InducedLevel F ζ hζ P J) :=
  Seminorm.of (inducedJetBound F ζ hζ P J g n K)
    (inducedJetBound_add_le F ζ hζ P J g n K) (inducedJetBound_smul F ζ hζ P J g n K)

def inducedLevelTopology (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    TopologicalSpace (InducedLevel F ζ hζ P J) :=
  (SeminormFamily.moduleFilterBasis
    (fun i : G F ζ hζ × ℕ × KPGlobalTorusFunctionData.JetCompact (groupArchDomain F) =>
      inducedJet F ζ hζ P J i.1 i.2.1 i.2.2)).topology

def inducedStageInclusion (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    InducedLevel F ζ hζ P J →ₗ[ℂ] Induced F ζ hζ P :=
  Submodule.inclusion (le_iSup (fun J => InducedLevel F ζ hζ P J) J)

def inducedFinalSeminorms (P : Polarization F ζ hζ) :=
  {q : Seminorm ℂ (Induced F ζ hζ P) // ∀ J,
    @Continuous (InducedLevel F ζ hζ P J) ℝ
      (inducedLevelTopology F ζ hζ P J) inferInstance
      (q ∘ inducedStageInclusion F ζ hζ P J)}

def inducedTopology (P : Polarization F ζ hζ) : TopologicalSpace (Induced F ζ hζ P) :=
  (SeminormFamily.moduleFilterBasis
    (fun q : inducedFinalSeminorms F ζ hζ P => q.val)).topology

end
end DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.Averaging.FiniteCompactRepresentatives
section






open scoped NumberField Classical NNReal BigOperators Topology
open NumberField IsDedekindDomain MeasureTheory
namespace DedekindZetaZeroFree.TorusChartTransport
open KPGlobalTorusBorelNormTwistTransport KPGlobalTorusFiniteStagesCofinality
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 theorem compact_lift_of_open_surjective
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [T2Space Y]
    (p : X → Y) (hp : Continuous p) (ho : IsOpenMap p)
    (hs : Function.Surjective p) (K : Set Y) (hK : IsCompact K) :
    ∃ T : Set X, IsCompact T ∧ p '' T = K := by
  have hn : ∀ x : X, ∃ V : Set X, IsCompact V ∧ V ∈ 𝓝 x :=
    exists_compact_mem_nhds
  choose V hVc hVn using hn
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover
    (fun x : X => p '' interior (V x)) (fun x => ho _ isOpen_interior) (by
      intro y hy
      obtain ⟨x, rfl⟩ := hs y
      exact Set.mem_iUnion.mpr ⟨x, Set.mem_image_of_mem _ (mem_interior_iff_mem_nhds.mpr (hVn x))⟩)
  let T := (⋃ x ∈ S, V x) ∩ p ⁻¹' K
  refine ⟨T, (S.finite_toSet.isCompact_biUnion (fun x _ => hVc x)).inter_right
    (hK.isClosed.preimage hp), ?_⟩
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact hx.2
  · intro y hy
    have hh := hS hy
    simp only [Set.mem_iUnion] at hh
    obtain ⟨x, hxS, z, hz, rfl⟩ := hh
    refine ⟨z, ⟨?_, hy⟩, rfl⟩
    exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hxS, interior_subset hz⟩⟩

theorem actual_finite_compact_class_representatives (C : ModelData F ζ hζ) :
    ∃ T : Set (finiteTorusForClassLifts F ζ hζ), IsCompact T ∧
      finiteTorusClassProjection F ζ hζ '' T =
        (KPGlobalTorusPeriodizationInverse.M F ζ hζ C : Set (KPGlobalCubicIdelePairing.D F)) := by
  letI := finiteTorusForClassLifts_locallyCompact F ζ hζ
  letI := KPGlobalCubicIdelePairing.hausdorff F
  apply compact_lift_of_open_surjective
    (finiteTorusClassProjection F ζ hζ)
    (finiteTorusClassProjection_continuous F ζ hζ)
    (finiteTorusClassProjection_open_of_surjective F ζ hζ
      (finiteTorusClassProjection_surjective F ζ hζ))
    (finiteTorusClassProjection_surjective F ζ hζ)
    _ (KPGlobalProductPolarizationCharacter.M_compact_open F ζ hζ C).1

theorem actual_finite_compact_averaging_representatives (C : ModelData F ζ hζ) :
    ∃ T : Set (KPGlobalTorusPeriodizationInverse.B F ζ hζ C), IsCompact T ∧
      (∀ b ∈ T, b.val.val ∈ KPGlobalTorusFunctionData.finitePart F ζ hζ) ∧
      KPGlobalTorusPeriodizationInverse.averagingClass F ζ hζ C '' T = Set.univ := by
  obtain ⟨T, hTc, hTp⟩ := actual_finite_compact_class_representatives F ζ hζ C
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hTc
  have hb : ∀ t : T, t.val.val ∈ KPGlobalTorusPeriodizationInverse.B F ζ hζ C := by
    intro t
    change finiteTorusClassProjection F ζ hζ t.val ∈
      (KPGlobalTorusPeriodizationInverse.M F ζ hζ C : Set _)
    rw [← hTp]
    exact Set.mem_image_of_mem _ t.property
  let f : T → KPGlobalTorusPeriodizationInverse.B F ζ hζ C := fun t => ⟨t.val.val, hb t⟩
  have hfc : Continuous f := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  refine ⟨Set.range f, isCompact_range hfc, ?_, ?_⟩
  · rintro b ⟨t, rfl⟩
    exact t.val.property
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective x
    have hm : m.val ∈ finiteTorusClassProjection F ζ hζ '' T := by
      rw [hTp]
      exact m.property
    obtain ⟨t, ht, he⟩ := hm
    refine ⟨f ⟨t, ht⟩, Set.mem_range_self _, ?_⟩
    unfold KPGlobalTorusPeriodizationInverse.averagingClass
    apply congrArg QuotientGroup.mk
    apply Subtype.ext
    exact he

end
end DedekindZetaZeroFree.TorusChartTransport

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.Averaging.WeightedChartExtension
section






open scoped NumberField Classical NNReal BigOperators Topology
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.TorusChartTransport
open KPGlobalTorusBorelNormTwistTransport
open KPGlobalTorusFiniteStagesCofinality
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 800000

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def weightedChartIntegrand (C : ModelData F ζ hζ) (s : ℂ)
    (r : KPGlobalTorusPeriodizationInverse.AveragingRepresentatives F ζ hζ C)
    (f : InducedFunctions F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s))
    (g : G F ζ hζ) (z : GroupArch F)
    (x : KPGlobalTorusPeriodizationInverse.CompactIndex F ζ hζ C) : ℂ :=
  (((twist F ζ hζ (productModel F ζ hζ C) s).character (r.lift x))⁻¹ : ℂˣ) *
    (f.val (groupArchChart F ζ hζ z * g)).val.val (r.lift x).val

theorem weightedChartIntegrand_eq (C : ModelData F ζ hζ) (s : ℂ)
    (r : KPGlobalTorusPeriodizationInverse.AveragingRepresentatives F ζ hζ C)
    (f : InducedFunctions F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s))
    (g : G F ζ hζ) (z : GroupArch F) :
    weightedChartIntegrand F ζ hζ C s r f g z =
      twistedIntegrand F ζ hζ C s r (f.val (groupArchChart F ζ hζ z * g)) 1 := by
  funext x
  simp [weightedChartIntegrand, twistedIntegrand]

theorem weightedChartIntegrand_independent (C : ModelData F ζ hζ) (s : ℂ)
    (r r' : KPGlobalTorusPeriodizationInverse.AveragingRepresentatives F ζ hζ C)
    (f : InducedFunctions F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s))
    (g : G F ζ hζ) (z : GroupArch F) :
    weightedChartIntegrand F ζ hζ C s r f g z =
      weightedChartIntegrand F ζ hζ C s r' f g z := by
  rw [weightedChartIntegrand_eq, weightedChartIntegrand_eq]
  exact twistedIntegrand_independent F ζ hζ C s r r' _ 1

theorem weightedChart_integral_eq (C : ModelData F ζ hζ) (s : ℂ)
    (r : KPGlobalTorusPeriodizationInverse.AveragingRepresentatives F ζ hζ C)
    (f : InducedFunctions F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s))
    (g : G F ζ hζ) (z : GroupArch F) :
    (∫ x, weightedChartIntegrand F ζ hζ C s r f g z x
      ∂KPGlobalTorusPeriodizationInverse.probabilityHaar F ζ hζ C) =
      (twistedQ F ζ hζ C s (f.val (groupArchChart F ζ hζ z * g))).val.val 1 := by
  rw [weightedChartIntegrand_eq, twistedQ_formula F ζ hζ C s r]

 abbrev FinB (C : ModelData F ζ hζ) :=
  (finiteTorusClassProjection F ζ hζ) ⁻¹' (KPGlobalTorusPeriodizationInverse.M F ζ hζ C : Set _)
 def finBRep (C : ModelData F ζ hζ) (b : FinB F ζ hζ C) :
    KPGlobalTorusPeriodizationInverse.B F ζ hζ C := ⟨b.val.val, b.property⟩
 def finBClass (C : ModelData F ζ hζ) (b : FinB F ζ hζ C) :
    KPGlobalTorusPeriodizationInverse.CompactIndex F ζ hζ C :=
  KPGlobalTorusPeriodizationInverse.averagingClass F ζ hζ C (finBRep F ζ hζ C b)
private theorem finBClass_openQuotient (C : ModelData F ζ hζ) :
    IsOpenQuotientMap (finBClass F ζ hζ C) := by
  have hs := finiteTorusClassProjection_surjective F ζ hζ
  have hq : IsOpenQuotientMap (finiteTorusClassProjection F ζ hζ) :=
    ⟨hs, finiteTorusClassProjection_continuous F ζ hζ,
      finiteTorusClassProjection_open_of_surjective F ζ hζ hs⟩
  exact QuotientGroup.isOpenQuotientMap_mk.comp (hq.restrictPreimage _)
private theorem finite_commutes (a : G F ζ hζ)
    (ha : a ∈ KPGlobalTorusFunctionData.finitePart F ζ hζ) (z : GroupArch F) :
    Commute (groupArchChart F ζ hζ z) a := by
  obtain ⟨b, hb, rfl⟩ := ha
  have hc : Commute (groupArchTuple F ζ hζ z) b := by
    show (groupArchTuple F ζ hζ z) * b = b * (groupArchTuple F ζ hζ z)
    apply RestrictedProduct.ext
    intro v
    cases v with
    | inl w =>
      have hw : b (Sum.inl w) = 1 := (Subgroup.mem_iInf.mp hb) w
      simp [hw]
    | inr q =>
      change 1 * b (Sum.inr q) = b (Sum.inr q) * 1
      simp
  exact hc.map ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ))
private theorem fiber_formula (P : Polarization F ζ hζ)
    (f : InducedFunctions F ζ hζ P) (g₀ : G F ζ hζ) (t : E F ζ hζ) :
    (f.val g₀).val.val t = (KPGlobalTorusFunctionData.deltaHalf F ζ hζ t)⁻¹ *
      (f.val (t.val * g₀)).val.val 1 := by
  have hc := f.property t 0 g₀
  have he := congrArg (fun v : Smooth F ζ hζ P => v.val.val 1) hc
  have hd : KPGlobalTorusFunctionData.deltaHalf F ζ hζ t ≠ 0 := by
    unfold KPGlobalTorusFunctionData.deltaHalf
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2
      (NNReal.coe_pos.2 (pos_iff_ne_zero.2
        (Units.ne_zero (KPGlobalTorusFunctionData.delta F ζ hζ t))))))
  have hn : KPGlobalTorusFunctionData.N F ζ hζ (0 : KPGlobalTorusFunctionData.Adeles F) = 1 :=
    (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  simp only [hn, mul_one, KPGlobalTorusPeriodizationInverse.rightAction_formula,
    Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, one_mul] at he
  rw [he, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
private theorem rep_formula (C : ModelData F ζ hζ) (s : ℂ)
    (r : KPGlobalTorusPeriodizationInverse.AveragingRepresentatives F ζ hζ C)
    (f : InducedFunctions F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s))
    (g : G F ζ hζ) (y : GroupArch F) (b : FinB F ζ hζ C) :
    weightedChartIntegrand F ζ hζ C s r f g y (finBClass F ζ hζ C b) =
      ((((twist F ζ hζ (productModel F ζ hζ C) s).character (finBRep F ζ hζ C b))⁻¹ : ℂˣ) : ℂ) *
      (KPGlobalTorusFunctionData.deltaHalf F ζ hζ b.val.val)⁻¹ *
      (f.val (groupArchChart F ζ hζ y * (b.val.val.val * g))).val.val 1 := by
  let x := finBClass F ζ hζ C b
  let r' : KPGlobalTorusPeriodizationInverse.AveragingRepresentatives F ζ hζ C :=
    { lift := fun u => if u = x then finBRep F ζ hζ C b else r.lift u
      projects := fun u => by split_ifs with h; exact h.symm; exact r.projects u }
  have hh := congrFun (weightedChartIntegrand_independent F ζ hζ C s r r' f g y) x
  simp only [weightedChartIntegrand, r', ↓reduceIte] at hh
  unfold weightedChartIntegrand
  rw [hh, fiber_formula F ζ hζ _ f]
  have hc : Commute (groupArchChart F ζ hζ y) b.val.val.val :=
    finite_commutes F ζ hζ _ b.val.property y
  have hm : b.val.val.val * (groupArchChart F ζ hζ y * g) =
      groupArchChart F ζ hζ y * (b.val.val.val * g) := by
    rw [← mul_assoc, hc.symm.eq, mul_assoc]
  dsimp only [finBRep]
  rw [hm]
  ring
private theorem deltaHalf_continuous : Continuous (KPGlobalTorusFunctionData.deltaHalf F ζ hζ) := by
  have he (t : E F ζ hζ) :
      (((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ)) =
        (((KPGlobalCenterRationalCharacter.nu F ζ hζ t : ℝ≥0) : ℝ)) ^ (6 : ℕ) := by
    rw [KPGlobalCenterRationalCharacter.nu_formula]
    change _ = (_ ^ (1 / 6 : ℝ)) ^ (6 : ℕ)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    rfl
  unfold KPGlobalTorusFunctionData.deltaHalf
  simp only [he]
  exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    ((NNReal.continuous_coe.comp (Units.continuous_val.comp
      (KPGlobalCenterRationalCharacter.nu_continuous F ζ hζ))).pow 6))
private theorem bump_extension {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set V} (hU : IsOpen U) (η : V → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hs : tsupport η ⊆ U) (φ : V → ℂ) (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => η y • φ y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ U
  · exact hη.contDiffAt.smul (hφ.contDiffAt (hU.mem_nhds hy))
  · have hyn : y ∉ tsupport η := fun h => hy (hs h)
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hyn] with u hu
    simp only [Set.mem_compl_iff] at hu
    have h0 : η u = 0 := by
      by_contra h
      exact hu (subset_tsupport η h)
    simp [h0]
 def coef (C : ModelData F ζ hζ) (s : ℂ) (b : FinB F ζ hζ C) : ℂ :=
  ((((twist F ζ hζ (productModel F ζ hζ C) s).character (finBRep F ζ hζ C b))⁻¹ : ℂˣ) : ℂ) *
    (KPGlobalTorusFunctionData.deltaHalf F ζ hζ b.val.val)⁻¹
private theorem coef_continuous (C : ModelData F ζ hζ) (s : ℂ) :
    Continuous (coef F ζ hζ C s) := by
  have hb : Continuous (finBRep F ζ hζ C) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hc := (Units.continuous_val.comp
    ((twist F ζ hζ (productModel F ζ hζ C) s).character.continuous.comp hb)).inv₀
      (fun b => Units.ne_zero _)
  unfold coef
  simp only [Units.val_inv_eq_inv_val]
  apply hc.mul
  apply Continuous.inv₀
  · exact (deltaHalf_continuous F ζ hζ).comp
      (continuous_subtype_val.comp continuous_subtype_val)
  · intro b
    unfold KPGlobalTorusFunctionData.deltaHalf
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2
      (NNReal.coe_pos.2 (pos_iff_ne_zero.2
        (Units.ne_zero (KPGlobalTorusFunctionData.delta F ζ hζ b.val.val))))))
private theorem source_locally_constant (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (f : InducedFunctions F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s))
    (hf : f ∈ InducedLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J)
    (g : G F ζ hζ) (b : FinB F ζ hζ C) :
    ∀ᶠ b' in 𝓝 b, ∀ y : GroupArch F,
      (f.val (groupArchChart F ζ hζ y * (b'.val.val.val * g))).val.val 1 =
        (f.val (groupArchChart F ζ hζ y * (b.val.val.val * g))).val.val 1 := by
  have hn : (KPGlobalTorusFunctionData.finitePart F ζ hζ).Normal := by
    rw [finitePart_eq_closure F ζ hζ]
    exact ActualFiniteFactor.finiteSubgroup_normal F ζ hζ
  let e : KPGlobalTorusFunctionData.finitePart F ζ hζ ≃ₜ*
      KPGlobalTorusFunctionData.finitePart F ζ hζ :=
    { toFun := fun u => ⟨g⁻¹ * u.val * g, by
        have h := hn.conj_mem u.val u.property g⁻¹
        simpa only [inv_inv, mul_assoc] using h⟩
      invFun := fun u => ⟨g * u.val * g⁻¹, hn.conj_mem u.val u.property g⟩
      left_inv := by intro u; apply Subtype.ext; dsimp; group
      right_inv := by intro u; apply Subtype.ext; dsimp; group
      map_mul' := by intro u v; apply Subtype.ext; dsimp; group
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let q : FinB F ζ hζ C → KPGlobalTorusFunctionData.finitePart F ζ hζ :=
    fun b => ⟨b.val.val.val, b.val.property⟩
  have hq : Continuous q :=
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have hu : ∀ᶠ b' in 𝓝 b, e ((q b)⁻¹ * q b') ∈ J.toOpenSubgroup := by
    have hc : Continuous (fun b' => e ((q b)⁻¹ * q b')) :=
      e.continuous.comp (continuous_const.mul hq)
    have h1 : e ((q b)⁻¹ * q b) ∈ J.toOpenSubgroup := by simp
    exact hc.continuousAt.preimage_mem_nhds (J.toOpenSubgroup.isOpen.mem_nhds h1)
  filter_upwards [hu] with b' hb'
  let u := e ((q b)⁻¹ * q b')
  let j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J := ⟨u.val, ⟨u, hb', rfl⟩⟩
  have hj : j.val = g⁻¹ * b.val.val.val⁻¹ * b'.val.val.val * g := by
    change g⁻¹ * (b.val.val.val⁻¹ * b'.val.val.val) * g = _
    simp only [mul_assoc]
  intro y
  have hm : groupArchChart F ζ hζ y * (b'.val.val.val * g) =
      (groupArchChart F ζ hζ y * (b.val.val.val * g)) * j.val := by
    rw [hj]
    group
  rw [hm, hf.2 _ j]

theorem weightedChart_local_extension (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (f : InducedFunctions F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s))
    (hf : f ∈ InducedLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J)
    (r : KPGlobalTorusPeriodizationInverse.AveragingRepresentatives F ζ hζ C)
    (g : G F ζ hζ) (z : GroupArch F) (hz : z ∈ groupArchDomain F) :
    ∃ U : Set (GroupArch F), IsOpen U ∧ z ∈ U ∧ U ⊆ groupArchDomain F ∧
      ∃ A : GroupArch F → KPGlobalTorusPeriodizationInverse.CompactIndex F ζ hζ C → ℂ,
        (∀ x, ContDiff ℝ (⊤ : ℕ∞) (fun y => A y x)) ∧
        (∀ n : ℕ, Continuous
          (fun p : GroupArch F × KPGlobalTorusPeriodizationInverse.CompactIndex F ζ hζ C =>
            iteratedFDeriv ℝ n (fun y => A y p.2) p.1)) ∧
        ∀ y ∈ U, ∀ x, A y x = weightedChartIntegrand F ζ hζ C s r f g y x := by
  obtain ⟨d, hd, hdU⟩ := Metric.mem_nhds_iff.mp ((groupArchDomain_open F).mem_nhds hz)
  let η : ContDiffBump z :=
    { rIn := d / 4
      rOut := d / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hηU : tsupport η ⊆ groupArchDomain F := by
    rw [η.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by dsimp [η]; linarith)).trans hdU
  let A := fun y x => η y • weightedChartIntegrand F ζ hζ C s r f g y x
  let φ := fun (b : FinB F ζ hζ C) y =>
    η y • (f.val (groupArchChart F ζ hζ y * (b.val.val.val * g))).val.val 1
  have hφ (b : FinB F ζ hζ C) : ContDiff ℝ (⊤ : ℕ∞) (φ b) :=
    bump_extension (groupArchDomain_open F) η η.contDiff hηU _ (hf.1 _)
  have hA (b : FinB F ζ hζ C) : (fun y => A y (finBClass F ζ hζ C b)) =
      coef F ζ hζ C s b • φ b := by
    funext y
    simp only [A, rep_formula F ζ hζ C s r f g y b, φ, Pi.smul_apply, coef, smul_eq_mul,
      Complex.real_smul]
    ring
  refine ⟨Metric.ball z η.rIn, Metric.isOpen_ball, Metric.mem_ball_self η.rIn_pos,
    ?_, A, ?_, ?_, ?_⟩
  · exact (Metric.ball_subset_ball η.rIn_lt_rOut.le).trans
      (Metric.ball_subset_closedBall.trans (by rw [← η.tsupport_eq]; exact hηU))
  · intro x
    obtain ⟨b, rfl⟩ := (finBClass_openQuotient F ζ hζ C).surjective x
    rw [hA]
    exact (hφ b).const_smul (R := ℂ) _
  · intro n
    apply ((IsOpenQuotientMap.id (X := GroupArch F)).prodMap
      (finBClass_openQuotient F ζ hζ C)).isQuotientMap.continuous_iff.mpr
    rw [continuous_iff_continuousAt]
    rintro ⟨y, b⟩
    have hb := source_locally_constant F ζ hζ C s J f hf g b
    have hj : (fun p : GroupArch F × FinB F ζ hζ C =>
        iteratedFDeriv ℝ n (fun y => A y (finBClass F ζ hζ C p.2)) p.1) =ᶠ[𝓝 (y, b)]
        (fun p => coef F ζ hζ C s p.2 • iteratedFDeriv ℝ n (φ b) p.1) := by
      filter_upwards [continuous_snd.continuousAt.eventually hb] with p hp
      have hφeq : φ p.2 = φ b := by funext u; exact congrArg (fun v : ℂ => η u • v) (hp u)
      rw [hA, hφeq, iteratedFDeriv_const_smul_apply (R := ℂ)
        ((hφ b).contDiffAt.of_le (by simp))]
    exact (((coef_continuous F ζ hζ C s).comp continuous_snd).smul
      ((hφ b).continuous_iteratedFDeriv (by simp) |>.comp continuous_fst)).continuousAt.congr_of_eventuallyEq hj
  · intro y hy x
    have he := η.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp only [A, he, one_smul]

end
end DedekindZetaZeroFree.TorusChartTransport

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Borel.TwistedAveragingContinuity
section






open scoped NumberField Classical NNReal BigOperators
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibilityBorelInduction
open KPGlobalTorusBorelNormTwistTransport
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 800000

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

local instance smoothTopology (P : Polarization F ζ hζ) :
    TopologicalSpace (Smooth F ζ hζ P) :=
  KPGlobalTorusFunctionData.torusSmoothTopology F ζ hζ P

local instance inducedFunctionsAddGroup (P : Polarization F ζ hζ) :
    AddCommGroup (InducedFunctions F ζ hζ P) :=
  @Submodule.addCommGroup ℂ (G F ζ hζ → Smooth F ζ hζ P)
    inferInstance inferInstance inferInstance (InducedFunctions F ζ hζ P)

local instance inducedLevelAddGroup (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    AddCommGroup (InducedLevel F ζ hζ P J) :=
  @Submodule.addCommGroup ℂ (InducedFunctions F ζ hζ P)
    inferInstance inferInstance inferInstance (InducedLevel F ζ hζ P J)

local instance inducedAddGroup (P : Polarization F ζ hζ) :
    AddCommGroup (Induced F ζ hζ P) :=
  @Submodule.addCommGroup ℂ (InducedFunctions F ζ hζ P)
    inferInstance inferInstance inferInstance (Induced F ζ hζ P)

local instance inducedTop (P : Polarization F ζ hζ) :
    TopologicalSpace (Induced F ζ hζ P) := inducedTopology F ζ hζ P

def functionsMap (P Q : Polarization F ζ hζ)
    (T : Smooth F ζ hζ P →ₗ[ℂ] Smooth F ζ hζ Q)
    (hT : ∀ (a : E F ζ hζ) (v : Smooth F ζ hζ P),
      T (KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ P a v) =
        KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ Q a (T v)) :
    InducedFunctions F ζ hζ P →ₗ[ℂ] InducedFunctions F ζ hζ Q where
  toFun f := ⟨fun g => T (f.val g), by
    intro t x g
    change T (f.val ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g)) =
      KPGlobalTorusFunctionData.deltaHalf F ζ hζ t •
        KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ Q t (T (f.val g))
    rw [f.property t x g, map_smul, hT]⟩
  map_add' := by
    intro f k
    apply Subtype.ext
    funext g
    exact T.map_add _ _
  map_smul' := by
    intro c f
    apply Subtype.ext
    funext g
    exact T.map_smul c _

def functionsP (C : ModelData F ζ hζ) (s : ℂ) :
    InducedFunctions F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) →ₗ[ℂ]
      InducedFunctions F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) :=
  functionsMap F ζ hζ _ _ (twistedP F ζ hζ C s).toLinearMap
    (twistedP_intertwines F ζ hζ C s)

def functionsQ (C : ModelData F ζ hζ) (s : ℂ) :
    InducedFunctions F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) →ₗ[ℂ]
      InducedFunctions F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) :=
  functionsMap F ζ hζ _ _ (twistedQ F ζ hζ C s).toLinearMap
    (twistedQ_intertwines F ζ hζ C s)

def levelMap (P Q : Polarization F ζ hζ)
    (L : InducedFunctions F ζ hζ P →ₗ[ℂ] InducedFunctions F ζ hζ Q)
    (hL : ∀ J f, f ∈ InducedLevel F ζ hζ P J →
      L f ∈ InducedLevel F ζ hζ Q J)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    InducedLevel F ζ hζ P J →ₗ[ℂ] InducedLevel F ζ hζ Q J :=
  L.restrict (hL J)

def unionMap (P Q : Polarization F ζ hζ)
    (L : InducedFunctions F ζ hζ P →ₗ[ℂ] InducedFunctions F ζ hζ Q)
    (hL : ∀ J f, f ∈ InducedLevel F ζ hζ P J →
      L f ∈ InducedLevel F ζ hζ Q J) :
    Induced F ζ hζ P →ₗ[ℂ] Induced F ζ hζ Q := by
  refine L.restrict ?_
  have hle : Induced F ζ hζ P ≤ (Induced F ζ hζ Q).comap L := by
    apply iSup_le
    intro J f hf
    exact Submodule.mem_iSup_of_mem J (hL J f hf)
  exact fun f hf => hle hf

theorem unionMap_continuous (P Q : Polarization F ζ hζ)
    (L : InducedFunctions F ζ hζ P →ₗ[ℂ] InducedFunctions F ζ hζ Q)
    (hL : ∀ J f, f ∈ InducedLevel F ζ hζ P J →
      L f ∈ InducedLevel F ζ hζ Q J)
    (hcont : ∀ J,
      @Continuous (InducedLevel F ζ hζ P J) (InducedLevel F ζ hζ Q J)
        (inducedLevelTopology F ζ hζ P J) (inducedLevelTopology F ζ hζ Q J)
        (levelMap F ζ hζ P Q L hL J)) :
    @Continuous (Induced F ζ hζ P) (Induced F ζ hζ Q)
      (inducedTopology F ζ hζ P) (inducedTopology F ζ hζ Q)
      (unionMap F ζ hζ P Q L hL) := by
  have hp : WithSeminorms (fun q : inducedFinalSeminorms F ζ hζ P => q.val) := ⟨rfl⟩
  have hq : WithSeminorms (fun q : inducedFinalSeminorms F ζ hζ Q => q.val) := ⟨rfl⟩
  letI := hp.isTopologicalAddGroup
  apply WithSeminorms.continuous_of_continuous_comp hq
    (unionMap F ζ hζ P Q L hL)
  intro q
  apply hp.continuous_seminorm
    ⟨q.val.comp (unionMap F ζ hζ P Q L hL), ?_⟩
  intro J
  letI := inducedLevelTopology F ζ hζ P J
  letI := inducedLevelTopology F ζ hζ Q J
  have he : (q.val.comp (unionMap F ζ hζ P Q L hL)) ∘
      inducedStageInclusion F ζ hζ P J =
      (q.val ∘ inducedStageInclusion F ζ hζ Q J) ∘
        levelMap F ζ hζ P Q L hL J := by
    funext f
    rfl
  rw [he]
  exact (q.property J).comp (hcont J)

end
end DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibilityBorelInduction

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Borel.TwistedAveragingSmoothness
section







open scoped NumberField Classical NNReal BigOperators
open NumberField IsDedekindDomain MeasureTheory Filter
open scoped Topology ContDiff

namespace DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibilityBorelInduction
open KPGlobalTorusBorelNormTwistTransport
noncomputable section
set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in

theorem integral_contDiffOn_of_locally_dominated_jets
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) (F : E → X → ℂ) (S : Set E) (hS : IsOpen S)
    (hsmooth : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => F u x) S)
    (hmeas : ∀ n : ℕ, ∀ u ∈ S,
      AEStronglyMeasurable (fun x => iteratedFDerivWithin ℝ n (fun v => F v x) S u) μ)
    (hbound : ∀ n : ℕ, ∀ u ∈ S, ∃ (s : Set E) (b : X → ℝ),
      s ∈ nhds u ∧ s ⊆ S ∧ Integrable b μ ∧
        ∀ᵐ x ∂μ, ∀ v ∈ s, ‖iteratedFDerivWithin ℝ n (fun w => F w x) S v‖ ≤ b x) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u => ∫ x, F u x ∂μ) S ∧
      ∀ n : ℕ, ∀ u ∈ S,
        iteratedFDerivWithin ℝ n (fun v => ∫ x, F v x ∂μ) S u =
          ∫ x, iteratedFDerivWithin ℝ n (fun v => F v x) S u ∂μ := by
  have hint (n : ℕ) (u : E) (hu : u ∈ S) :
      Integrable (fun x => iteratedFDerivWithin ℝ n (fun v => F v x) S u) μ := by
    obtain ⟨s, b, hs, _, hb, h⟩ := hbound n u hu
    exact hb.mono' (hmeas n u hu) (h.mono fun x hx => hx u (mem_of_mem_nhds hs))
  let A (n : ℕ) (u : E) := ∫ x, iteratedFDerivWithin ℝ n (fun v => F v x) S u ∂μ
  have hd (n : ℕ) (u : E) (hu : u ∈ S) : HasFDerivAt (A n)
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℂ) (A (n + 1) u)) u := by
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℂ
    obtain ⟨s, b, hs, hsS, hb, h⟩ := hbound (n + 1) u hu
    have hf'm : AEStronglyMeasurable (fun x =>
        fderivWithin ℝ (iteratedFDerivWithin ℝ n (fun v => F v x) S) S u) μ := by
      exact L.continuous.comp_aestronglyMeasurable (hmeas (n + 1) u hu)
    have hh := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (F := fun v x => iteratedFDerivWithin ℝ n (fun w => F w x) S v)
      (F' := fun v x => fderivWithin ℝ (iteratedFDerivWithin ℝ n (fun w => F w x) S) S v)
      hs (Filter.eventually_of_mem (hS.mem_nhds hu) (fun v hv => hmeas n v hv)) (hint n u hu) hf'm
      (h.mono fun x hx v hv => by
        change ‖L (iteratedFDerivWithin ℝ (n + 1) (fun w => F w x) S v)‖ ≤ b x
        rw [L.norm_map]
        exact hx v hv) hb
      (Eventually.of_forall fun x v hv =>
        (((hsmooth x).differentiableOn_iteratedFDerivWithin (m := n)
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) hS.uniqueDiffOn v (hsS hv)).hasFDerivWithinAt
          |>.hasFDerivAt (hS.mem_nhds (hsS hv))))
    have heq : (∫ x, fderivWithin ℝ (iteratedFDerivWithin ℝ n (fun v => F v x) S) S u ∂μ) =
        L (A (n + 1) u) := by
      letI : TopologicalSpace (E [×(n + 1)]→L[ℝ] ℂ) :=
        (inferInstance : NormedAddCommGroup (E [×(n + 1)]→L[ℝ] ℂ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      letI : TopologicalSpace (E →L[ℝ] E [×n]→L[ℝ] ℂ) :=
        (inferInstance : NormedAddCommGroup (E →L[ℝ] E [×n]→L[ℝ] ℂ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      let Lc : (E [×(n + 1)]→L[ℝ] ℂ) →L[ℝ] (E →L[ℝ] E [×n]→L[ℝ] ℂ) :=
        { toLinearMap := L.toLinearEquiv.toLinearMap
          cont := by convert L.continuous using 1 }
      exact @ContinuousLinearMap.integral_comp_comm X (E [×(n + 1)]→L[ℝ] ℂ)
        (E →L[ℝ] E [×n]→L[ℝ] ℂ) _ μ ℝ _ _ _ _ _ _ _ _ _ Lc _ (hint (n + 1) u hu)
    rw [heq] at hh
    exact hh
  have heq (n : ℕ) : Set.EqOn (iteratedFDerivWithin ℝ n (fun u => ∫ x, F u x ∂μ) S) (A n) S := by
    induction n with
    | zero =>
      intro u hu
      simpa [A, iteratedFDerivWithin_zero_eq_comp, Function.comp_apply] using
        ((continuousMultilinearCurryFin0 ℝ E ℂ).symm.toContinuousLinearEquiv.integral_comp_comm (μ := μ) (F u)).symm
    | succ n ih =>
      intro u hu
      rw [iteratedFDerivWithin_succ_eq_comp_left, Function.comp_apply,
        fderivWithin_congr ih (ih hu), (hd n u hu).hasFDerivWithinAt.fderivWithin (hS.uniqueDiffOn u hu)]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℂ).symm_apply_apply _
  refine ⟨?_, fun n u hu => heq n hu⟩
  apply (contDiffOn_iff_continuousOn_differentiableOn hS.uniqueDiffOn).mpr
  constructor
  · intro n hn
    have hA : ContinuousOn (A n) S := fun u hu => (hd n u hu).continuousAt.continuousWithinAt
    exact hA.congr (heq n)
  · intro n hn
    have hA : DifferentiableOn ℝ (A n) S := fun u hu => (hd n u hu).differentiableAt.differentiableWithinAt
    exact hA.congr (heq n)

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem functionsQ_chart_integral (C : ModelData F ζ hζ) (s : ℂ)
    (r : KPGlobalTorusPeriodizationInverse.AveragingRepresentatives F ζ hζ C)
    (f : InducedFunctions F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s))
    (g : G F ζ hζ) (z : GroupArch F) :
    ((functionsQ F ζ hζ C s f).val (groupArchChart F ζ hζ z * g)).val.val 1 =
      ∫ x, twistedIntegrand F ζ hζ C s r
        (f.val (groupArchChart F ζ hζ z * g)) 1 x
        ∂KPGlobalTorusPeriodizationInverse.probabilityHaar F ζ hζ C := by
  exact twistedQ_formula F ζ hζ C s r
    (f.val (groupArchChart F ζ hζ z * g)) 1

theorem functionsQ_right_level (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (f : InducedFunctions F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s))
    (hf : f ∈ InducedLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J)
    (g : G F ζ hζ) (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J) :
    (functionsQ F ζ hζ C s f).val (g * j.val) =
      (functionsQ F ζ hζ C s f).val g := by
  change twistedQ F ζ hζ C s (f.val (g * j.val)) = twistedQ F ζ hζ C s (f.val g)
  rw [hf.2 g j]

theorem functionsQ_chart_contDiff_of_local_extension (C : ModelData F ζ hζ) (s : ℂ)
    (f : InducedFunctions F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s))
    (r : KPGlobalTorusPeriodizationInverse.AveragingRepresentatives F ζ hζ C)
    (g : G F ζ hζ)
    (hlocal : ∀ z ∈ groupArchDomain F,
      ∃ U : Set (GroupArch F), IsOpen U ∧ z ∈ U ∧ U ⊆ groupArchDomain F ∧
        ∃ A : GroupArch F → KPGlobalTorusPeriodizationInverse.CompactIndex F ζ hζ C → ℂ,
          (∀ x, ContDiff ℝ (⊤ : ℕ∞) (fun y => A y x)) ∧
          (∀ n : ℕ, Continuous
            (fun p : GroupArch F × KPGlobalTorusPeriodizationInverse.CompactIndex F ζ hζ C =>
              iteratedFDeriv ℝ n (fun y => A y p.2) p.1)) ∧
          ∀ y ∈ U, ∀ x, A y x = twistedIntegrand F ζ hζ C s r
            (f.val (groupArchChart F ζ hζ y * g)) 1 x) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => ((functionsQ F ζ hζ C s f).val (groupArchChart F ζ hζ z * g)).val.val 1)
      (groupArchDomain F) := by
  refine contDiffOn_of_locally_contDiffOn ?_
  intro z hz
  obtain ⟨U, hU, hzU, _hUD, A, hA, hAj, hEq⟩ := hlocal z hz
  refine ⟨U, hU, hzU, ?_⟩
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => ∫ x, A y x ∂KPGlobalTorusPeriodizationInverse.probabilityHaar F ζ hζ C)
      Set.univ := by
    refine (integral_contDiffOn_of_locally_dominated_jets
      (KPGlobalTorusPeriodizationInverse.probabilityHaar F ζ hζ C) A Set.univ isOpen_univ
      (fun x => (hA x).contDiffOn) ?_ ?_).1
    · intro n y _
      simpa only [iteratedFDerivWithin_univ, Function.comp_def, id_eq] using
        ((hAj n).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable_of_compactSpace
    · intro n y _
      obtain ⟨B, hB⟩ := ((isCompact_closedBall y 1).prod (isCompact_univ : IsCompact
        (Set.univ : Set (KPGlobalTorusPeriodizationInverse.CompactIndex F ζ hζ C)))).exists_bound_of_continuousOn
          (hAj n).continuousOn
      refine ⟨Metric.closedBall y 1, (fun _ => B), Metric.closedBall_mem_nhds _ zero_lt_one,
        Set.subset_univ _, integrable_const B, Filter.Eventually.of_forall ?_⟩
      intro x v hv
      simpa only [iteratedFDerivWithin_univ] using hB (v, x) ⟨hv, Set.mem_univ x⟩
  apply (hsm.mono (Set.subset_univ _)).congr
  intro y hy
  rw [functionsQ_chart_integral F ζ hζ C s r f g y]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => (hEq y hy.2 x).symm)

theorem functionsQ_preserves_level (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (f : InducedFunctions F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s))
    (hf : f ∈ InducedLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J) :
    functionsQ F ζ hζ C s f ∈
      InducedLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J := by
  constructor
  · intro g
    let r := Classical.choice
      (KPGlobalTorusPeriodizationInverse.averaging_representatives_exist F ζ hζ C)
    apply functionsQ_chart_contDiff_of_local_extension F ζ hζ C s f r g
    intro z hz
    obtain ⟨U, hU, hzU, hUD, A, hA, hAj, hEq⟩ :=
      TorusChartTransport.weightedChart_local_extension F ζ hζ C s J f hf r g z hz
    refine ⟨U, hU, hzU, hUD, A, hA, hAj, ?_⟩
    intro y hy x
    rw [hEq y hy x, TorusChartTransport.weightedChartIntegrand_eq F ζ hζ C s r f g y]
  · exact functionsQ_right_level F ζ hζ C s J f hf

end
end DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibilityBorelInduction

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.TwistedFiberPeriodization
section






open scoped NumberField Classical NNReal BigOperators
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.TorusChartTransport
open KPGlobalTorusBorelNormTwistTransport
open KPGlobalTorusBorelTwistCompatibilityBorelInduction
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 800000

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def rationalRep (C : ModelData F ζ hζ) :
    KPGlobalTorusPeriodizationInverse.PeriodizationRepresentatives F ζ hζ C :=
  Classical.choose (KPGlobalTorusPeriodizationInverse.rational_representatives_exist F ζ hζ C)

theorem rationalRep_rational (C : ModelData F ζ hζ) :
    ∀ a, ∃ y : Fˣ, (rationalRep F ζ hζ C).lift a =
      KPGlobalTorusPeriodizationInverse.rationalLift F ζ hζ y :=
  Classical.choose_spec
    (KPGlobalTorusPeriodizationInverse.rational_representatives_exist F ζ hζ C)

def chartTerm (C : ModelData F ζ hζ) (s : ℂ)
    (f : InducedFunctions F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s))
    (g : G F ζ hζ)
    (a : KPGlobalTorusPeriodizationInverse.PeriodizationIndex F ζ hζ C) :
    GroupArch F → ℂ :=
  fun z => (f.val (groupArchChart F ζ hζ z * g)).val.val ((rationalRep F ζ hζ C).lift a).val

end
end DedekindZetaZeroFree.TorusChartTransport

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.RankOne.NormalizedCasimir
section






section
noncomputable section
open scoped BigOperators Classical Matrix.Norms.Elementwise
namespace DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergyHessianCovariance.PauliContraction
open DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.InfinitesimalAction

 abbrev M := Matrix (Fin 2) (Fin 2) ℂ
 abbrev Idx := Fin 2 × Fin 2 × Bool
 def e (p : Idx) : M := Matrix.single p.1 p.2.1 (if p.2.2 then Complex.I else 1)
 def c (x : M) (p : Idx) : ℝ := if p.2.2 then (x p.1 p.2.1).im else (x p.1 p.2.1).re
private lemma expansion (x : M) : x = ∑ p : Idx, c x p • e p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e, c, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.single, Matrix.sum_apply, Finset.sum_apply, Matrix.smul_apply, Complex.real_smul] <;>
    apply Complex.ext <;> simp

private lemma bilinear_expand (B : M →L[ℝ] M →L[ℝ] ℂ) (x y : M) :
    B x y = ∑ p : Idx, ∑ q : Idx, (c x p * c y q) • B (e p) (e q) := by
  conv_lhs => rw [expansion x, expansion y]
  simp only [map_sum, ContinuousLinearMap.sum_apply, map_smul, ContinuousLinearMap.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]
set_option maxHeartbeats 2000000 in
private lemma tensor (m : M) (p q : Idx) :
    (∑ j : Fin 3, c (m * noncompactMatrix j) p * c (m * noncompactMatrix j) q) -
    (∑ j : Fin 3, c (m * compactMatrix j) p * c (m * compactMatrix j) q) =
    (∑ j : Fin 3, c (noncompactMatrix j * m) p * c (noncompactMatrix j * m) q) -
    (∑ j : Fin 3, c (compactMatrix j * m) p * c (compactMatrix j * m) q) := by
  rcases p with ⟨a,b,s⟩
  rcases q with ⟨d,f,t⟩
  fin_cases a <;> fin_cases b <;> cases s <;>
    fin_cases d <;> fin_cases f <;> cases t <;>
    simp [c, noncompactMatrix, compactMatrix, Fin.sum_univ_three,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im] <;> ring
private lemma contraction_expand (B : M →L[ℝ] M →L[ℝ] ℂ) (X : Fin 3 → M) :
    (∑ j, B (X j) (X j)) =
    ∑ p : Idx, ∑ q : Idx, (∑ j, c (X j) p * c (X j) q) • B (e p) (e q) := by
  simp only [bilinear_expand B (X _) (X _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_smul]

theorem pauli_contraction_left_right
    (B : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ]
      Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ)
    (g : KPCplxCharacterHaar.ComplexGL2) :
    (∑ j : Fin 3, B ((g : Matrix (Fin 2) (Fin 2) ℂ) * noncompactMatrix j)
      ((g : Matrix (Fin 2) (Fin 2) ℂ) * noncompactMatrix j)) -
    (∑ j : Fin 3, B ((g : Matrix (Fin 2) (Fin 2) ℂ) * compactMatrix j)
      ((g : Matrix (Fin 2) (Fin 2) ℂ) * compactMatrix j)) =
    (∑ j : Fin 3, B (noncompactMatrix j * (g : Matrix (Fin 2) (Fin 2) ℂ))
      (noncompactMatrix j * (g : Matrix (Fin 2) (Fin 2) ℂ))) -
    (∑ j : Fin 3, B (compactMatrix j * (g : Matrix (Fin 2) (Fin 2) ℂ))
      (compactMatrix j * (g : Matrix (Fin 2) (Fin 2) ℂ))) := by
  rw [contraction_expand B (fun j => (g : M) * noncompactMatrix j),
    contraction_expand B (fun j => (g : M) * compactMatrix j),
    contraction_expand B (fun j => noncompactMatrix j * (g : M)),
    contraction_expand B (fun j => compactMatrix j * (g : M))]
  simp only [← Finset.sum_sub_distrib, ← sub_smul]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, tensor]

end DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergyHessianCovariance.PauliContraction

end

end

section
noncomputable section
open scoped BigOperators Classical Matrix.Norms.Elementwise
namespace DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergyHessianCovariance.Diagonal
open DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.InfinitesimalAction
open KPCplxPrincipalSeriesCharts

 abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

 def diagFlow (c : ℂ) (t : ℝ) : KPCplxCharacterHaar.ComplexGL2 :=
  upperTriangular (Units.mk0 (Complex.exp (t * c)) (Complex.exp_ne_zero _))
    (Units.mk0 (Complex.exp (-(t * c))) (Complex.exp_ne_zero _)) 0

 def diagPath (c : ℂ) (m : Mat) (t : ℝ) : Mat :=
  !![Complex.exp (t * c), 0; 0, Complex.exp (-(t * c))] * m

 def diagVel (c : ℂ) (m : Mat) (t : ℝ) : Mat :=
  !![c * Complex.exp (t * c), 0; 0, -c * Complex.exp (-(t * c))] * m

private theorem diagPath_zero (c : ℂ) (m : Mat) : diagPath c m 0 = m := by
  simp [diagPath, Matrix.mul_apply, Fin.sum_univ_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private theorem diagPath_deriv (c : ℂ) (m : Mat) (t : ℝ) :
    HasDerivAt (diagPath c m) (diagVel c m t) t := by
  have h := ((Complex.hasDerivAt_exp (t * c)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
    (Complex.ofRealCLM.hasDerivAt.mul_const c)
  have hn := ((Complex.hasDerivAt_exp (-(t * c))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
    (Complex.ofRealCLM.hasDerivAt.mul_const c).neg
  simp only [Complex.ofRealCLM_apply, mul_one, one_mul,
    ContinuousLinearMap.coe_restrictScalars, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul] at h hn
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i
  · simpa [diagPath, diagVel, Matrix.mul_apply, Fin.sum_univ_two, mul_comm, mul_left_comm, mul_assoc] using h.mul_const (m 0 j)
  · simpa [diagPath, diagVel, Matrix.mul_apply, Fin.sum_univ_two, mul_comm, mul_left_comm, mul_assoc] using hn.mul_const (m 1 j)

private theorem diagVel_deriv (c : ℂ) (m : Mat) :
    HasDerivAt (diagVel c m) ((c ^ 2) • m) 0 := by
  have h := ((Complex.hasDerivAt_exp (0 * c)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0
    (Complex.ofRealCLM.hasDerivAt.mul_const c)
  have hn := ((Complex.hasDerivAt_exp (-(0 * c))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0
    (Complex.ofRealCLM.hasDerivAt.mul_const c).neg
  simp only [Complex.ofRealCLM_apply, mul_one, one_mul,
    ContinuousLinearMap.coe_restrictScalars, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, zero_mul, neg_zero, Complex.exp_zero] at h hn
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i
  · simpa [diagVel, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul, pow_two, mul_assoc] using (h.const_mul c).mul_const (m 0 j)
  · simpa [diagVel, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul, pow_two, mul_assoc] using (hn.const_mul (-c)).mul_const (m 1 j)

private theorem diag_weight (s : ℝ) (c : ℂ) (t : ℝ) :
    inductionWeight s (Units.mk0 (Complex.exp (t * c)) (Complex.exp_ne_zero _))
      (Units.mk0 (Complex.exp (-(t * c))) (Complex.exp_ne_zero _)) =
      Real.exp ((2 * (1 + 2 * s) * c.re) * t) := by
  unfold inductionWeight complexAbs
  simp only [Units.val_mk0, norm_div, Complex.norm_exp, Complex.neg_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [← Real.exp_sub, ← Real.exp_nat_mul]
  change (Real.exp (2 * (t * c.re - -(t * c.re)))) ^ (1 / 2 + s) = _
  rw [← Real.exp_mul]
  congr 1
  ring

private theorem diag_covariance (s : ℝ) (f : PrincipalSeries s)
    (g : KPCplxCharacterHaar.ComplexGL2) (c : ℂ) (t : ℝ) :
    matrixFunction f.val (diagPath c (g : Mat) t) =
      (Real.exp ((2 * (1 + 2 * s) * c.re) * t) : ℂ) * f g := by
  have he : diagPath c (g : Mat) t = ((diagFlow c t * g) : Mat) := by
    rfl
  rw [he]
  unfold matrixFunction
  rw [dif_pos (show ((diagFlow c t : Mat) * (g : Mat)).det ≠ 0 from Matrix.GeneralLinearGroup.det_ne_zero (diagFlow c t * g))]
  have hh : Matrix.GeneralLinearGroup.mkOfDetNeZero
      ((diagFlow c t * g) : Mat) (show ((diagFlow c t : Mat) * (g : Mat)).det ≠ 0 from Matrix.GeneralLinearGroup.det_ne_zero (diagFlow c t * g)) = diagFlow c t * g := by
    apply Units.ext
    rfl
  rw [hh]
  have hc := (principalSeries_mem_iff s f.val).mp f.property
  unfold diagFlow
  rw [hc.1]
  rw [diag_weight]

private theorem diag_hessian (s : ℝ) (f : PrincipalSeries s)
    (g : KPCplxCharacterHaar.ComplexGL2) (c : ℂ) :
    fderiv ℝ (fderiv ℝ (matrixFunction f.val)) (g : Mat)
      (diagVel c (g : Mat) 0) (diagVel c (g : Mat) 0) +
    fderiv ℝ (matrixFunction f.val) (g : Mat) ((c ^ 2) • (g : Mat)) =
      (((2 * (1 + 2 * s) * c.re) ^ 2 : ℝ) : ℂ) * f g := by
  letI : NormedAddCommGroup (Mat →L[ℝ] ℂ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Mat →L[ℝ] ℂ) := ContinuousLinearMap.toNormedSpace
  let F := matrixFunction f.val
  let m : Mat := g
  let k : ℝ := 2 * (1 + 2 * s) * c.re
  have ho : IsOpen {m : Mat | m.det ≠ 0} := by
    exact isOpen_ne.preimage (by fun_prop)
  have hf := ((principalSeries_mem_iff s f.val).mp f.property).2
  have hd := hf.fderiv_of_isOpen ho (m := (⊤ : ℕ∞)) (by simp)
  have hpdet (t : ℝ) : (diagPath c m t).det ≠ 0 :=
    Matrix.GeneralLinearGroup.det_ne_zero (diagFlow c t * g)
  have hF (t : ℝ) : DifferentiableAt ℝ F (diagPath c m t) :=
    (hf.differentiableOn (by simp)).differentiableAt (ho.mem_nhds (hpdet t))
  have hD : DifferentiableAt ℝ (fderiv ℝ F) m :=
    (hd.differentiableOn (by simp)).differentiableAt (ho.mem_nhds (Matrix.GeneralLinearGroup.det_ne_zero g))
  have he (t : ℝ) : fderiv ℝ F (diagPath c m t) (diagVel c m t) =
      (k : ℂ) * (Real.exp (k * t) : ℂ) * f g := by
    have hh := (hF t).hasFDerivAt.comp_hasDerivAt t (diagPath_deriv c m t)
    have heq : (fun t : ℝ => F (diagPath c m t)) =
        (fun t : ℝ => (Real.exp (k * t) : ℂ) * f g) := by
      funext t
      exact diag_covariance s f g c t
    have hx := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((Real.hasDerivAt_exp (k * t)).comp t ((hasDerivAt_id t).const_mul k))).mul_const (f g)
    dsimp only [Function.comp_def] at hh hx
    rw [heq] at hh
    convert hh.unique hx using 1 <;> simp [mul_comm, mul_left_comm, mul_assoc]
  have hD0 : DifferentiableAt ℝ (fderiv ℝ F) (diagPath c m 0) := by
    rw [diagPath_zero]; exact hD
  have hchain := HasFDerivAt.comp_hasDerivAt (E := Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ) 0 hD0.hasFDerivAt (diagPath_deriv c m 0)
  have ha := hchain.clm_apply (diagVel_deriv c m)
  have heq : (fun t : ℝ => fderiv ℝ F (diagPath c m t) (diagVel c m t)) =
      (fun t : ℝ => (k : ℂ) * (Real.exp (k * t) : ℂ) * f g) := funext he
  dsimp only [Function.comp_def] at ha
  erw [heq] at ha
  have hx := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
    ((Real.hasDerivAt_exp (k * 0)).comp 0 ((hasDerivAt_id 0).const_mul k))).const_mul (k : ℂ)).mul_const (f g)
  convert ha.unique hx using 1 <;> simp [F, m, k, diagPath_zero, pow_two, mul_assoc]
  all_goals rfl

theorem diagonal_hessian_covariance (s : ℝ)
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s)
    (g : KPCplxCharacterHaar.ComplexGL2) :
    fderiv ℝ (fderiv ℝ (KPCplxPrincipalSeriesCharts.matrixFunction f.val))
      (g : Matrix (Fin 2) (Fin 2) ℂ)
      (noncompactMatrix 0 * (g : Matrix (Fin 2) (Fin 2) ℂ))
      (noncompactMatrix 0 * (g : Matrix (Fin 2) (Fin 2) ℂ)) -
    fderiv ℝ (fderiv ℝ (KPCplxPrincipalSeriesCharts.matrixFunction f.val))
      (g : Matrix (Fin 2) (Fin 2) ℂ)
      (compactMatrix 0 * (g : Matrix (Fin 2) (Fin 2) ℂ))
      (compactMatrix 0 * (g : Matrix (Fin 2) (Fin 2) ℂ)) =
    ((2 * (1 + 2 * s) ^ 2 : ℝ) : ℂ) * f g -
      fderiv ℝ (KPCplxPrincipalSeriesCharts.matrixFunction f.val)
        (g : Matrix (Fin 2) (Fin 2) ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ) := by
  let r : ℝ := 1 / Real.sqrt 2
  have hr : r ^ 2 = 1 / 2 := by
    dsimp [r]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hv : diagVel (r : ℂ) (g : Mat) 0 = noncompactMatrix 0 * (g : Mat) := by
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagVel, noncompactMatrix, r, Matrix.smul_apply, smul_eq_mul]
  have hvi : diagVel (Complex.I * r) (g : Mat) 0 = compactMatrix 0 * (g : Mat) := by
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagVel, compactMatrix, noncompactMatrix, r, Matrix.smul_apply, smul_eq_mul]
  have hc : (r : ℂ) ^ 2 = ((1 / 2 : ℝ) : ℂ) := by exact_mod_cast hr
  have hci : (Complex.I * (r : ℂ)) ^ 2 = ((-(1 / 2) : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq, hc]
    push_cast
    ring
  have hk : (2 * (1 + 2 * s) * r) ^ 2 = 2 * (1 + 2 * s) ^ 2 := by
    rw [mul_pow, hr]
    ring
  have h1 := diag_hessian s f g (r : ℂ)
  have h2 := diag_hessian s f g (Complex.I * r)
  rw [hv, hc] at h1
  rw [hvi, hci] at h2
  simp only [Complex.ofReal_re, hk] at h1
  have hi : (Complex.I * (r : ℂ)).re = 0 := by simp
  rw [hi] at h2
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), Complex.ofReal_zero, zero_mul] at h2
  have hs1 : (((1 / 2 : ℝ) : ℂ) • (g : Mat)) = (1 / 2 : ℝ) • (g : Mat) := by
    ext i j
    simp [smul_eq_mul]
  have hs2 : (((-(1 / 2) : ℝ) : ℂ) • (g : Mat)) = (-(1 / 2) : ℝ) • (g : Mat) := by
    ext i j
    simp [smul_eq_mul]
  rw [hs1, map_smul] at h1
  rw [hs2, map_smul] at h2
  simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at h1 h2
  linear_combination h1 - h2

end DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergyHessianCovariance.Diagonal

end

end

section
noncomputable section
open scoped BigOperators Classical Matrix.Norms.Elementwise
namespace DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergyHessianCovariance.RootDirections
open DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.InfinitesimalAction

def upperRoot : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

def lowerRoot : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

theorem offdiagonal_pauli_contraction
    (B : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ]
      Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ)
    (m : Matrix (Fin 2) (Fin 2) ℂ) :
    B (noncompactMatrix 1 * m) (noncompactMatrix 1 * m) +
      B (noncompactMatrix 2 * m) (noncompactMatrix 2 * m) -
      (B (compactMatrix 1 * m) (compactMatrix 1 * m) +
        B (compactMatrix 2 * m) (compactMatrix 2 * m)) =
    (B (upperRoot * m) (lowerRoot * m) + B (lowerRoot * m) (upperRoot * m)) -
      (B ((Complex.I • upperRoot) * m) ((Complex.I • lowerRoot) * m) +
        B ((Complex.I • lowerRoot) * m) ((Complex.I • upperRoot) * m)) := by
  let a : ℝ := (Real.sqrt 2)⁻¹
  have h1 : noncompactMatrix 1 = a • (upperRoot + lowerRoot) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [noncompactMatrix, upperRoot, lowerRoot, a, Complex.real_smul]
  have h2 : noncompactMatrix 2 = a • (Complex.I • upperRoot - Complex.I • lowerRoot) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [noncompactMatrix, upperRoot, lowerRoot, a, Complex.real_smul]
  have k1 : compactMatrix 1 = a • (Complex.I • upperRoot + Complex.I • lowerRoot) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [compactMatrix, noncompactMatrix, upperRoot, lowerRoot, a, Complex.real_smul]
    <;> ring
  have k2 : compactMatrix 2 = a • (-upperRoot + lowerRoot) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [compactMatrix, noncompactMatrix, upperRoot, lowerRoot, a, Complex.real_smul]
    <;> simp [mul_left_comm Complex.I, ← mul_assoc, Complex.I_mul_I]
  rw [h1, h2, k1, k2]
  simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul,
    map_smul, map_add, map_sub, map_neg, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply, Complex.real_smul]
  have ha : (a : ℂ) * a = 1 / 2 := by
    have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      norm_cast
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    dsimp [a]
    rw [Complex.ofReal_inv, ← mul_inv, hs]
    norm_num
  ring_nf
  rw [pow_two, ha]
  ring

end DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergyHessianCovariance.RootDirections

end

end

section
noncomputable section
open scoped BigOperators Classical Matrix.Norms.Elementwise
namespace DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergyHessianCovariance.RootProducts
open DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergyHessianCovariance.RootDirections
open KPCplxPrincipalSeriesCharts

 def a (t : ℝ) : ℂˣ := Units.mk0 (Real.exp t : ℂ) (by exact_mod_cast Real.exp_ne_zero t)
private lemma weight (t s : ℝ) : inductionWeight s (a t) 1 = Real.exp ((1 + 2*s)*t) := by
  simp only [inductionWeight, complexAbs, a, Units.val_mk0, Units.val_one, div_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
  rw [Real.rpow_eq_pow, Real.rpow_def_of_pos (by positivity), Real.log_pow, Real.log_exp]
  congr 1
  ring
private lemma path (g : KPCplxCharacterHaar.ComplexGL2) :
    HasDerivAt (fun t : ℝ => !![(Real.exp t : ℂ), 0; 0, 1] * (g : Matrix (Fin 2) (Fin 2) ℂ))
      (upperRoot * (lowerRoot * (g : Matrix (Fin 2) (Fin 2) ℂ))) 0 := by
  have h : HasDerivAt (fun t : ℝ => (Real.exp t : ℂ)) 1 0 := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Real.exp_zero,
      Complex.ofReal_one, one_smul] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (Real.hasDerivAt_exp 0)
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    simp only [upperRoot, lowerRoot, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ', Matrix.cons_val_zero', Matrix.head_cons,
      zero_mul, one_mul, add_zero, zero_add]
  · simpa using h.mul_const ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
  · simpa using h.mul_const ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _

private lemma cov (s t : ℝ) (f : PrincipalSeries s) (g : KPCplxCharacterHaar.ComplexGL2) :
    matrixFunction f.val (!![(Real.exp t : ℂ), 0; 0, 1] * (g : Matrix (Fin 2) (Fin 2) ℂ)) =
      (Real.exp ((1+2*s)*t) : ℂ) * f g := by
  have hc := ((principalSeries_mem_iff s f.val).mp f.property).1 (a t) 1 0 g
  rw [weight] at hc
  convert hc using 1
  have hdet : (!![(Real.exp t : ℂ), 0; 0, 1] * (g : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0 := by
    rw [Matrix.det_mul]
    apply mul_ne_zero
    · simpa [Matrix.det_fin_two] using (a t).ne_zero
    · exact Matrix.GeneralLinearGroup.det_ne_zero g
  rw [matrixFunction, dif_pos hdet]
  apply congrArg f.val
  apply Units.ext
  rfl

private lemma firstDerivative (s : ℝ) (f : PrincipalSeries s) (g : KPCplxCharacterHaar.ComplexGL2) :
    fderiv ℝ (matrixFunction f.val) (g : Matrix (Fin 2) (Fin 2) ℂ)
      (upperRoot * (lowerRoot * (g : Matrix (Fin 2) (Fin 2) ℂ))) =
      ((1+2*s : ℝ) : ℂ) * f g := by
  have hf := ((principalSeries_mem_iff s f.val).mp f.property).2
  have hcont : Continuous (fun m : Matrix (Fin 2) (Fin 2) ℂ => m.det) := by fun_prop
  have hd := (hf.differentiableOn (by simp)).differentiableAt
    ((isOpen_ne.preimage hcont).mem_nhds (Matrix.GeneralLinearGroup.det_ne_zero g))
  have hp := path g
  have hz : !![(Real.exp (0 : ℝ) : ℂ), 0; 0, 1] * (g : Matrix (Fin 2) (Fin 2) ℂ) = g := by
    have h1 : !![(Real.exp (0 : ℝ) : ℂ), 0; 0, 1] = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
    rw [h1, one_mul]
  have hdf : HasFDerivAt (matrixFunction f.val)
      (fderiv ℝ (matrixFunction f.val) (g : Matrix (Fin 2) (Fin 2) ℂ))
      (!![(Real.exp (0 : ℝ) : ℂ), 0; 0, 1] * (g : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [hz]
    exact hd.hasFDerivAt
  have hc := hdf.comp_hasDerivAt 0 hp
  have he : HasDerivAt (fun t : ℝ => (Real.exp ((1+2*s)*t) : ℂ) * f g)
      (((1+2*s : ℝ) : ℂ) * f g) 0 := by
    have h := (Real.hasDerivAt_exp ((1+2*s) * (0 : ℝ))).comp 0 ((hasDerivAt_id 0).const_mul (1+2*s))
    have h' := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Real.exp_zero,
      mul_zero, mul_one, one_mul, Complex.ofReal_mul, Complex.ofReal_one, ContinuousLinearMap.coe_coe] using
      h'.mul_const (f g)
  have hh : (matrixFunction f.val ∘ (fun t : ℝ => !![(Real.exp t : ℂ), 0; 0, 1] * (g : Matrix (Fin 2) (Fin 2) ℂ))) =
      (fun t : ℝ => (Real.exp ((1+2*s)*t) : ℂ) * f g) := by
    funext t
    exact cov s t f g
  rw [hh] at hc
  exact hc.unique he

theorem root_product_fderiv_covariance (s : ℝ)
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s)
    (g : KPCplxCharacterHaar.ComplexGL2) :
    fderiv ℝ (KPCplxPrincipalSeriesCharts.matrixFunction f.val)
      (g : Matrix (Fin 2) (Fin 2) ℂ)
      (upperRoot * (lowerRoot * (g : Matrix (Fin 2) (Fin 2) ℂ))) -
    fderiv ℝ (KPCplxPrincipalSeriesCharts.matrixFunction f.val)
      (g : Matrix (Fin 2) (Fin 2) ℂ)
      ((Complex.I • upperRoot) *
        ((Complex.I • lowerRoot) * (g : Matrix (Fin 2) (Fin 2) ℂ))) =
    ((2 * (1 + 2 * s) : ℝ) : ℂ) * f g := by
  have hi : (Complex.I • upperRoot) *
      ((Complex.I • lowerRoot) * (g : Matrix (Fin 2) (Fin 2) ℂ)) =
      -(upperRoot * (lowerRoot * (g : Matrix (Fin 2) (Fin 2) ℂ))) := by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.I_mul_I, neg_one_smul]
  rw [hi, map_neg, firstDerivative]
  push_cast
  ring

end DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergyHessianCovariance.RootProducts

end

end

section
noncomputable section
open scoped BigOperators Classical Matrix.Norms.Elementwise
namespace DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergyHessianCovariance.UpperUnipotent
open DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergyHessianCovariance.RootDirections
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

private theorem invertible_open : IsOpen {m : Mat | m.det ≠ 0} := by
  have hc : Continuous (fun m : Mat => m.det) := by
    simp only [Matrix.det_fin_two]; fun_prop
  exact isOpen_ne_fun hc continuous_const

private theorem matrixFunction_coe (f : ComplexGL2 → ℂ) (g : ComplexGL2) :
    matrixFunction f (g : Mat) = f g := by
  unfold matrixFunction
  rw [dif_pos (Matrix.GeneralLinearGroup.det_ne_zero g)]
  congr 1
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rfl

private theorem affine_upper (z : ℂ) (t : ℝ) :
    (upperUnipotent ((t : ℂ) * z) : Mat) = 1 + t • (z • upperRoot) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperUnipotent, upperRoot, Matrix.one_apply, Complex.real_smul,
      Matrix.smul_apply]

private theorem upper_invariant (s : ℝ) (f : PrincipalSeries s)
    (g : ComplexGL2) (x : ℂ) : f.val (upperUnipotent x * g) = f.val g := by
  have hc := ((principalSeries_mem_iff s f.val).mp f.property).1 (1 : ℂˣ) 1 x g
  have he : upperTriangular (1 : ℂˣ) 1 x = upperUnipotent x := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    rfl
  simpa [he, inductionWeight, complexAbs] using hc

private theorem upper_differential_zero (s : ℝ) (f : PrincipalSeries s)
    (g : ComplexGL2) (z : ℂ) :
    fderiv ℝ (matrixFunction f.val) (g : Mat) ((z • upperRoot) * (g : Mat)) = 0 := by
  let X := (z • upperRoot) * (g : Mat)
  have hf := ((principalSeries_mem_iff s f.val).mp f.property).2
  have hsm := hf.contDiffAt (invertible_open.mem_nhds (Matrix.GeneralLinearGroup.det_ne_zero g))
  have hd := hsm.differentiableAt (by simp)
  have hp : HasDerivAt (fun t : ℝ => (g : Mat) + t • X) X 0 := by
    convert (hasDerivAt_const (0 : ℝ) (g : Mat)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const X) using 1 <;>
      first | rfl | simp only [one_smul, zero_add]
  have hc := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  have he : (fun t : ℝ => matrixFunction f.val ((g : Mat) + t • X)) =
      (fun _ : ℝ => f.val g) := by
    funext t
    have hm : (g : Mat) + t • X =
        (upperUnipotent ((t : ℂ) * z) * g : ComplexGL2) := by
      rw [Matrix.GeneralLinearGroup.coe_mul, affine_upper, Matrix.add_mul,
        Matrix.one_mul, Matrix.smul_mul]
    rw [hm, matrixFunction_coe, upper_invariant]
  dsimp only [Function.comp_def] at hc
  rw [he] at hc
  exact hc.unique (hasDerivAt_const 0 (f.val g))

theorem upper_unipotent_hessian_covariance (s : ℝ)
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s)
    (g : KPCplxCharacterHaar.ComplexGL2)
    (z : ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) :
    fderiv ℝ (fderiv ℝ (KPCplxPrincipalSeriesCharts.matrixFunction f.val))
      (g : Matrix (Fin 2) (Fin 2) ℂ)
      ((z • upperRoot) * (g : Matrix (Fin 2) (Fin 2) ℂ)) V +
    fderiv ℝ (fderiv ℝ (KPCplxPrincipalSeriesCharts.matrixFunction f.val))
      (g : Matrix (Fin 2) (Fin 2) ℂ)
      V ((z • upperRoot) * (g : Matrix (Fin 2) (Fin 2) ℂ)) =
    -(2 : ℂ) * fderiv ℝ (KPCplxPrincipalSeriesCharts.matrixFunction f.val)
      (g : Matrix (Fin 2) (Fin 2) ℂ) ((z • upperRoot) * V) := by
  let m : Mat := g
  let F : Mat → ℂ := matrixFunction f.val
  let L : Mat →L[ℝ] Mat := (LinearMap.mulLeft ℝ (z • upperRoot)).toContinuousLinearMap
  have hL (a : Mat) : L a = (z • upperRoot) * a := rfl
  have hsm : ContDiffAt ℝ (⊤ : ℕ∞) F m :=
    ((principalSeries_mem_iff s f.val).mp f.property).2.contDiffAt
      (invertible_open.mem_nhds (Matrix.GeneralLinearGroup.det_ne_zero g))
  have hD : DifferentiableAt ℝ (fderiv ℝ F) m :=
    (hsm.fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)
  have he : (fun a : Mat => fderiv ℝ F a (L a)) =ᶠ[nhds m] (fun _ => (0 : ℂ)) := by
    filter_upwards [invertible_open.mem_nhds (Matrix.GeneralLinearGroup.det_ne_zero g)] with a ha
    let ga : ComplexGL2 := Matrix.GeneralLinearGroup.mkOfDetNeZero a ha
    exact upper_differential_zero s f ga z
  have hh := hD.hasFDerivAt.clm_apply (L.hasFDerivAt (x := m))
  have hzero : fderiv ℝ (fun a : Mat => fderiv ℝ F a (L a)) m = 0 := by
    rw [he.fderiv_eq]
    exact (hasFDerivAt_const (0 : ℂ) m).fderiv
  have hv := congrArg (fun A : Mat →L[ℝ] ℂ => A V) (hh.fderiv.symm.trans hzero)
  have hsum : fderiv ℝ F m (L V) + fderiv ℝ (fderiv ℝ F) m V (L m) = 0 := by
    convert hv using 1 <;> rfl
  have hsym := hsm.isSymmSndFDerivAt (by simp) (L m) V
  change fderiv ℝ (fderiv ℝ F) m (L m) V +
    fderiv ℝ (fderiv ℝ F) m V (L m) = -(2 : ℂ) * fderiv ℝ F m (L V)
  have hsym' : fderiv ℝ (fderiv ℝ F) m (L m) V =
      fderiv ℝ (fderiv ℝ F) m V (L m) := by
    convert hsym using 1 <;> rfl
  rw [hsym']
  linear_combination (2 : ℂ) * hsum

end DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergyHessianCovariance.UpperUnipotent

end

end

section
noncomputable section
open scoped BigOperators Classical
namespace DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.CasimirHessian
open InfinitesimalAction

theorem pauli_square_sum :
    (∑ j : Fin 3, noncompactMatrix j * noncompactMatrix j) -
      (∑ j : Fin 3, compactMatrix j * compactMatrix j) =
        (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h
    rw [h] at hsq
    norm_num at hsq
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_succ, noncompactMatrix, compactMatrix, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.one_apply] <;> field_simp <;>
    simp [Complex.I_sq, hsq] <;> norm_num

open scoped Matrix.Norms.Operator in
private theorem casimir_path_hasDeriv_components (g : KPCplxCharacterHaar.ComplexGL2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ i j, HasDerivAt (fun t : ℝ => ((g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M)) i j) (((g : Matrix (Fin 2) (Fin 2) ℂ) * M) i j) 0 := by
  have h := ((hasDerivAt_exp_smul_const (𝕂 := ℂ) M ((0 : ℝ) : ℂ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (f := fun t : ℝ => (t : ℂ)) 0 Complex.ofRealCLM.hasDerivAt
  have hmat := h.const_mul (g : Matrix (Fin 2) (Fin 2) ℂ)
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, ContinuousLinearMap.coe_restrictScalars, ContinuousLinearMap.toSpanSingleton_apply, one_smul, zero_smul, NormedSpace.exp_zero, mul_one, one_mul] at hmat
  intro i j
  have hi := (ContinuousLinearMap.proj i : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Fin 2 → ℂ).hasFDerivAt.comp_hasDerivAt 0 hmat
  have hj := (ContinuousLinearMap.proj j : (Fin 2 → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt 0 hi
  change HasDerivAt (fun t : ℝ => ((g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M)) i j)
    (((g : Matrix (Fin 2) (Fin 2) ℂ) *
      (ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ (NormedSpace.exp (((0 : ℝ) : ℂ) • M) * M))) 1) i j) 0 at hj
  simpa using hj

open scoped Matrix.Norms.Elementwise in
theorem rightDerivative_fderiv (s : ℝ) (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s)
    (g : KPCplxCharacterHaar.ComplexGL2) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    deriv (fun t : ℝ => f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M))) 0 =
      fderiv ℝ (KPCplxPrincipalSeriesCharts.matrixFunction f.val) (g : Matrix (Fin 2) (Fin 2) ℂ)
        ((g : Matrix (Fin 2) (Fin 2) ℂ) * M) := by
  have hf := ((KPCplxPrincipalSeriesCharts.principalSeries_mem_iff s f.val).mp f.property).2
  have hmat : HasDerivAt (fun t : ℝ => (g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M))
      ((g : Matrix (Fin 2) (Fin 2) ℂ) * M) 0 :=
    hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (casimir_path_hasDeriv_components g M i))
  have hcont : Continuous (fun m : Matrix (Fin 2) (Fin 2) ℂ => m.det) := by fun_prop
  have hh := (hf.differentiableOn (by simp)).differentiableAt
    ((isOpen_ne.preimage hcont).mem_nhds (Matrix.GeneralLinearGroup.det_ne_zero g))
  have hc := hh.hasFDerivAt.comp_hasDerivAt_of_eq 0 hmat (by simp)
  have heq : (fun t : ℝ => f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M))) =
      KPCplxPrincipalSeriesCharts.matrixFunction f.val ∘ (fun t : ℝ => (g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M)) := by
    funext t
    have hu := Matrix.GeneralLinearGroup.det_ne_zero (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M))
    have he : ((g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M)) : Matrix (Fin 2) (Fin 2) ℂ) =
        (g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M) := by congr 1
    dsimp only [Function.comp_def]
    rw [← he]
    unfold KPCplxPrincipalSeriesCharts.matrixFunction
    rw [dif_pos (show ((g : Matrix (Fin 2) (Fin 2) ℂ) *
      (KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M) : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0 from by
        simpa only [Units.val_mul] using hu)]
    apply congrArg f.val
    apply Units.ext
    rfl
  rw [heq]
  exact hc.deriv

open scoped Matrix.Norms.Elementwise in

open scoped Matrix.Norms.Elementwise in

theorem localDerivative_fderiv (s : ℝ) (b : LocalBasis)
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s)
    (g : KPCplxCharacterHaar.ComplexGL2) :
    localDerivative s b f g =
      fderiv ℝ (KPCplxPrincipalSeriesCharts.matrixFunction f.val)
        (g : Matrix (Fin 2) (Fin 2) ℂ)
        ((g : Matrix (Fin 2) (Fin 2) ℂ) * cartanMatrix b) := by
  exact rightDerivative_fderiv s f g (cartanMatrix b)

open scoped Matrix.Norms.Elementwise in

theorem localDerivative_twice_fderiv (s : ℝ) (b : LocalBasis)
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s)
    (g : KPCplxCharacterHaar.ComplexGL2) :
    localDerivative s b (localDerivative s b f) g =
      fderiv ℝ (fderiv ℝ (KPCplxPrincipalSeriesCharts.matrixFunction f.val))
        (g : Matrix (Fin 2) (Fin 2) ℂ)
        ((g : Matrix (Fin 2) (Fin 2) ℂ) * cartanMatrix b)
        ((g : Matrix (Fin 2) (Fin 2) ℂ) * cartanMatrix b) +
      fderiv ℝ (KPCplxPrincipalSeriesCharts.matrixFunction f.val)
        (g : Matrix (Fin 2) (Fin 2) ℂ)
        ((g : Matrix (Fin 2) (Fin 2) ℂ) * (cartanMatrix b * cartanMatrix b)) := by
  let m : Matrix (Fin 2) (Fin 2) ℂ := g
  let F := KPCplxPrincipalSeriesCharts.matrixFunction f.val
  let X := cartanMatrix b
  have hcont : Continuous (fun m : Matrix (Fin 2) (Fin 2) ℂ => m.det) := by fun_prop
  have hopen : IsOpen {m : Matrix (Fin 2) (Fin 2) ℂ | m.det ≠ 0} :=
    isOpen_ne.preimage hcont
  have hmem : {m : Matrix (Fin 2) (Fin 2) ℂ | m.det ≠ 0} ∈ nhds m :=
    hopen.mem_nhds (Matrix.GeneralLinearGroup.det_ne_zero g)
  have hf := ((KPCplxPrincipalSeriesCharts.principalSeries_mem_iff s f.val).mp f.property).2
  have hd : DifferentiableAt ℝ (fderiv ℝ F) m :=
    ((hf.fderiv_of_isOpen hopen (m := (⊤ : ℕ∞)) (by simp)).differentiableOn
      (by simp)).differentiableAt hmem
  let R : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y => y * X
        map_add' := fun y z => Matrix.add_mul y z X
        map_smul' := fun a y => Matrix.smul_mul a y X }
  have hmul : HasFDerivAt (fun y : Matrix (Fin 2) (Fin 2) ℂ => y * X) R m :=
    R.hasFDerivAt
  have he : KPCplxPrincipalSeriesCharts.matrixFunction (localDerivative s b f).val =ᶠ[nhds m]
      (fun y : Matrix (Fin 2) (Fin 2) ℂ => fderiv ℝ F y (y * X)) := by
    filter_upwards [hmem] with y hy
    unfold KPCplxPrincipalSeriesCharts.matrixFunction
    rw [dif_pos hy]
    exact localDerivative_fderiv s b f (Matrix.GeneralLinearGroup.mkOfDetNeZero y hy)
  rw [localDerivative_fderiv, he.fderiv_eq]
  have hh := (hd.hasFDerivAt.clm_apply hmul).fderiv
  have hh' := congrArg (fun D : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ => D (m * X)) hh
  change (fderiv ℝ (fun y => fderiv ℝ F y (y * X)) m) (m * X) =
    fderiv ℝ (fderiv ℝ F) m (m * X) (m * X) + fderiv ℝ F m (m * (X * X))
  exact hh'.trans (by
    change fderiv ℝ F m ((m * X) * X) + fderiv ℝ (fderiv ℝ F) m (m * X) (m * X) = _
    rw [Matrix.mul_assoc, add_comm])

open scoped Matrix.Norms.Elementwise in

theorem radial_fderiv_zero (s : ℝ)
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s)
    (g : KPCplxCharacterHaar.ComplexGL2) :
    fderiv ℝ (KPCplxPrincipalSeriesCharts.matrixFunction f.val)
      (g : Matrix (Fin 2) (Fin 2) ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  let m : Matrix (Fin 2) (Fin 2) ℂ := g
  let F := KPCplxPrincipalSeriesCharts.matrixFunction f.val
  have hcont : Continuous (fun m : Matrix (Fin 2) (Fin 2) ℂ => m.det) := by fun_prop
  have hmem : {m : Matrix (Fin 2) (Fin 2) ℂ | m.det ≠ 0} ∈ nhds m :=
    (isOpen_ne.preimage hcont).mem_nhds (Matrix.GeneralLinearGroup.det_ne_zero g)
  have hf := ((KPCplxPrincipalSeriesCharts.principalSeries_mem_iff s f.val).mp f.property).2
  have hd : DifferentiableAt ℝ F m :=
    (hf.differentiableOn (by simp)).differentiableAt hmem
  have hp : HasDerivAt (fun t : ℝ => (t + 1) • m) m 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    simpa using ((hasDerivAt_id (0 : ℝ)).add_const 1).smul_const (m i j)
  have hh := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  have hn : ∀ᶠ t : ℝ in nhds 0, t + 1 ≠ 0 := by
    exact (isOpen_ne.preimage (by fun_prop : Continuous (fun t : ℝ => t + 1))).mem_nhds (by norm_num)
  have he : F ∘ (fun t : ℝ => (t + 1) • m) =ᶠ[nhds 0] (fun _ => f g) := by
    filter_upwards [hn] with t ht
    let c : ℂˣ := Units.mk0 ((t + 1 : ℝ) : ℂ) (by exact_mod_cast ht)
    have hc : ((Matrix.GeneralLinearGroup.scalar (Fin 2) c * g) : Matrix (Fin 2) (Fin 2) ℂ) =
        (t + 1) • m := by
      simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, c, Units.val_mk0]
      rw [Matrix.scalar_apply]
      ext i j
      simp [Matrix.diagonal_mul, m, Complex.real_smul]
    have hdet : ((t + 1) • m).det ≠ 0 := by
      rw [← hc]
      exact Matrix.GeneralLinearGroup.det_ne_zero (Matrix.GeneralLinearGroup.scalar (Fin 2) c * g)
    change KPCplxPrincipalSeriesCharts.matrixFunction f.val ((t + 1) • m) = f g
    unfold KPCplxPrincipalSeriesCharts.matrixFunction
    rw [dif_pos hdet]
    have hg : Matrix.GeneralLinearGroup.mkOfDetNeZero ((t + 1) • m) hdet =
        Matrix.GeneralLinearGroup.scalar (Fin 2) c * g := by
      apply Units.ext
      exact hc.symm
    rw [hg]
    exact KPCplxPrincipalSeriesCharts.central_invariance s f c g
  have hh' := hh.congr_of_eventuallyEq he.symm
  exact hh'.unique (hasDerivAt_const (0 : ℝ) (f g))

open scoped Matrix.Norms.Elementwise in

theorem casimir_hessian (s : ℝ)
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s)
    (g : KPCplxCharacterHaar.ComplexGL2) :
    ((∑ j : Fin 3, localDerivative s (false, j) (localDerivative s (false, j) f)) -
      (∑ j : Fin 3, localDerivative s (true, j) (localDerivative s (true, j) f))) g =
    (∑ j : Fin 3,
      fderiv ℝ (fderiv ℝ (KPCplxPrincipalSeriesCharts.matrixFunction f.val))
        (g : Matrix (Fin 2) (Fin 2) ℂ)
        ((g : Matrix (Fin 2) (Fin 2) ℂ) * noncompactMatrix j)
        ((g : Matrix (Fin 2) (Fin 2) ℂ) * noncompactMatrix j)) -
    (∑ j : Fin 3,
      fderiv ℝ (fderiv ℝ (KPCplxPrincipalSeriesCharts.matrixFunction f.val))
        (g : Matrix (Fin 2) (Fin 2) ℂ)
        ((g : Matrix (Fin 2) (Fin 2) ℂ) * compactMatrix j)
        ((g : Matrix (Fin 2) (Fin 2) ℂ) * compactMatrix j)) := by
  let m : Matrix (Fin 2) (Fin 2) ℂ := g
  let D := fderiv ℝ (KPCplxPrincipalSeriesCharts.matrixFunction f.val) m
  have hz :
      (∑ j : Fin 3, D (m * (noncompactMatrix j * noncompactMatrix j))) -
      (∑ j : Fin 3, D (m * (compactMatrix j * compactMatrix j))) = 0 := by
    rw [← map_sum, ← map_sum, ← map_sub]
    rw [← Matrix.mul_sum, ← Matrix.mul_sum, ← Matrix.mul_sub, pauli_square_sum]
    rw [Matrix.mul_smul, Matrix.mul_one]
    change D ((3 : ℝ) • m) = 0
    rw [map_smul]
    have hd : D m = 0 := radial_fderiv_zero s f g
    rw [hd, smul_zero]
  change (∑ j : Fin 3, localDerivative s (false, j) (localDerivative s (false, j) f) g) -
    (∑ j : Fin 3, localDerivative s (true, j) (localDerivative s (true, j) f) g) = _
  simp only [localDerivative_twice_fderiv, cartanMatrix, Bool.false_eq_true,
    ↓reduceIte, Finset.sum_add_distrib]
  linear_combination hz

theorem normalized_casimir (s : ℝ)
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s) :
    (∑ j : Fin 3, localDerivative s (false, j) (localDerivative s (false, j) f)) -
      (∑ j : Fin 3, localDerivative s (true, j) (localDerivative s (true, j) f)) =
        ((8 * s ^ 2 - 2 : ℝ) : ℂ) • f := by
  apply Subtype.ext
  funext g
  let m : Matrix (Fin 2) (Fin 2) ℂ := g
  let F := KPCplxPrincipalSeriesCharts.matrixFunction f.val
  let D := fderiv ℝ F m
  let B := fderiv ℝ (fderiv ℝ F) m
  let E := KPSmoothCoreCasimirEnergyHessianCovariance.RootDirections.upperRoot
  let L := KPSmoothCoreCasimirEnergyHessianCovariance.RootDirections.lowerRoot
  change ((∑ j : Fin 3, localDerivative s (false, j) (localDerivative s (false, j) f)) -
    (∑ j : Fin 3, localDerivative s (true, j) (localDerivative s (true, j) f))) g =
    ((8 * s ^ 2 - 2 : ℝ) : ℂ) * f g
  rw [casimir_hessian]
  rw [KPSmoothCoreCasimirEnergyHessianCovariance.PauliContraction.pauli_contraction_left_right B g]
  have hd : B (noncompactMatrix 0 * m) (noncompactMatrix 0 * m) -
      B (compactMatrix 0 * m) (compactMatrix 0 * m) =
      ((2 * (1 + 2 * s) ^ 2 : ℝ) : ℂ) * f g := by
    have h := KPSmoothCoreCasimirEnergyHessianCovariance.Diagonal.diagonal_hessian_covariance s f g
    have hz := radial_fderiv_zero s f g
    simpa only [hz, sub_zero] using h
  have he : B (E * m) (L * m) + B (L * m) (E * m) =
      -(2 : ℂ) * D (E * (L * m)) := by
    simpa only [one_smul] using
      KPSmoothCoreCasimirEnergyHessianCovariance.UpperUnipotent.upper_unipotent_hessian_covariance s f g 1 (L * m)
  have hi : B ((Complex.I • E) * m) ((Complex.I • L) * m) +
      B ((Complex.I • L) * m) ((Complex.I • E) * m) =
      -(2 : ℂ) * D ((Complex.I • E) * ((Complex.I • L) * m)) :=
    KPSmoothCoreCasimirEnergyHessianCovariance.UpperUnipotent.upper_unipotent_hessian_covariance s f g
      Complex.I ((Complex.I • L) * m)
  have hr : D (E * (L * m)) - D ((Complex.I • E) * ((Complex.I • L) * m)) =
      ((2 * (1 + 2 * s) : ℝ) : ℂ) * f g :=
    KPSmoothCoreCasimirEnergyHessianCovariance.RootProducts.root_product_fderiv_covariance s f g
  have ho : B (noncompactMatrix 1 * m) (noncompactMatrix 1 * m) +
      B (noncompactMatrix 2 * m) (noncompactMatrix 2 * m) -
      (B (compactMatrix 1 * m) (compactMatrix 1 * m) +
        B (compactMatrix 2 * m) (compactMatrix 2 * m)) =
      -((4 * (1 + 2 * s) : ℝ) : ℂ) * f g := by
    rw [KPSmoothCoreCasimirEnergyHessianCovariance.RootDirections.offdiagonal_pauli_contraction B m,
      he, hi]
    calc
      _ = -(2 : ℂ) *
          (D (E * (L * m)) - D ((Complex.I • E) * ((Complex.I • L) * m))) := by ring
      _ = _ := by rw [hr]; push_cast; ring
  change (∑ j : Fin 3, B (noncompactMatrix j * m) (noncompactMatrix j * m)) -
    (∑ j : Fin 3, B (compactMatrix j * m) (compactMatrix j * m)) = _
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  calc
    _ = (B (noncompactMatrix 0 * m) (noncompactMatrix 0 * m) -
        B (compactMatrix 0 * m) (compactMatrix 0 * m)) +
        (B (noncompactMatrix 1 * m) (noncompactMatrix 1 * m) +
          B (noncompactMatrix 2 * m) (noncompactMatrix 2 * m) -
          (B (compactMatrix 1 * m) (compactMatrix 1 * m) +
            B (compactMatrix 2 * m) (compactMatrix 2 * m))) := by ring
    _ = _ := by rw [hd, ho]; push_cast; ring

end DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.CasimirHessian

end

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.Casimir.CompactHarmonicEigenvalues
section






noncomputable section
open scoped BigOperators Classical
namespace DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.CompactDerivativeTransport
open InfinitesimalAction

open KPCplxIntertwinerEigenvalues MvPolynomial

def polynomialRotation (i : Fin 3) (p : MvPolynomial (Fin 3) ℂ) :=
  X (i + 1) * pderiv (i + 2) p - X (i + 2) * pderiv (i + 1) p

 def compactAxis (j : Fin 3) : Fin 3 := ![2, 0, 1] j
 def compactCoefficient (j : Fin 3) : ℂ := ![(Real.sqrt 2 : ℂ), (Real.sqrt 2 : ℂ), -(Real.sqrt 2 : ℂ)] j

def compactPolynomialDerivative (j : Fin 3) (p : MvPolynomial (Fin 3) ℂ) :=
  compactCoefficient j • polynomialRotation (compactAxis j) p

open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar

open scoped Matrix.Norms.Operator in
private theorem exp_path_components (g : ComplexGL2) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ i j, HasDerivAt (fun t : ℝ => ((g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M)) i j)
      (((g : Matrix (Fin 2) (Fin 2) ℂ) * M) i j) 0 := by
  have h := ((hasDerivAt_exp_smul_const (𝕂 := ℂ) M ((0 : ℝ) : ℂ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (f := fun t : ℝ => (t : ℂ)) 0 Complex.ofRealCLM.hasDerivAt
  have hmat := h.const_mul (g : Matrix (Fin 2) (Fin 2) ℂ)
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, ContinuousLinearMap.coe_restrictScalars, ContinuousLinearMap.toSpanSingleton_apply, one_smul, zero_smul, NormedSpace.exp_zero, mul_one, one_mul] at hmat
  intro i j
  have hi := (ContinuousLinearMap.proj i : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Fin 2 → ℂ).hasFDerivAt.comp_hasDerivAt 0 hmat
  have hj := (ContinuousLinearMap.proj j : (Fin 2 → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt 0 hi
  change HasDerivAt (fun t : ℝ => ((g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M)) i j)
    (((g : Matrix (Fin 2) (Fin 2) ℂ) * (ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ (NormedSpace.exp (((0 : ℝ) : ℂ) • M) * M))) 1) i j) 0 at hj
  simpa using hj

open scoped Matrix.Norms.Elementwise in
private theorem curve_derivative (s : ℝ) (j : Fin 3) (f : PrincipalSeries s)
    (k : ComplexSU2) (c : ℝ → ComplexSU2) (hc : c 0 = k)
    (hd : ∀ a b, HasDerivAt (fun t => (c t : Matrix (Fin 2) (Fin 2) ℂ) a b)
      (((k : Matrix (Fin 2) (Fin 2) ℂ) * compactMatrix j) a b) 0) :
    deriv (fun t => f (complexSU2Embedding (c t))) 0 =
      localDerivative s (true, j) f (complexSU2Embedding k) := by
  have hf := ((principalSeries_mem_iff s f.val).mp f.property).2
  have hcont : Continuous (fun m : Matrix (Fin 2) (Fin 2) ℂ => m.det) := by fun_prop
  have hh := (hf.differentiableOn (by simp)).differentiableAt
    ((isOpen_ne.preimage hcont).mem_nhds (Matrix.GeneralLinearGroup.det_ne_zero (complexSU2Embedding k)))
  have h1 := hh.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (hasDerivAt_pi.mpr (fun a => hasDerivAt_pi.mpr (hd a))) (by simp [hc]; rfl)
  have h2 := hh.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (hasDerivAt_pi.mpr (fun a => hasDerivAt_pi.mpr (exp_path_components (complexSU2Embedding k) (compactMatrix j) a))) (by simp)
  have eq1 : (fun t => f (complexSU2Embedding (c t))) =
      matrixFunction f.val ∘ (fun t => (c t : Matrix (Fin 2) (Fin 2) ℂ)) := by
    funext t
    dsimp only [Function.comp_def]
    unfold matrixFunction
    rw [dif_pos (show (c t : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 from by rw [(Matrix.mem_specialUnitaryGroup_iff.mp (c t).property).2]; exact one_ne_zero)]
    rfl
  have eq2 : (fun t : ℝ => f (complexSU2Embedding k * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • compactMatrix j))) =
      matrixFunction f.val ∘ (fun t : ℝ => ((complexSU2Embedding k : ComplexGL2) : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • compactMatrix j)) := by
    funext t
    have he : ((complexSU2Embedding k * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • compactMatrix j)) : Matrix (Fin 2) (Fin 2) ℂ) =
        ((complexSU2Embedding k : ComplexGL2) : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • compactMatrix j) := by congr 1
    dsimp only [Function.comp_def]
    rw [← he]
    unfold matrixFunction
    rw [dif_pos (show (((complexSU2Embedding k : ComplexGL2) : Matrix (Fin 2) (Fin 2) ℂ) *
      (KPSmoothActualFlowData.matrixExponential ((t : ℂ) • compactMatrix j) : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0 from by
      simpa only [Units.val_mul] using Matrix.GeneralLinearGroup.det_ne_zero (complexSU2Embedding k * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • compactMatrix j)))]
    apply congrArg f.val
    apply Units.ext
    rfl
  change _ = deriv (fun t : ℝ => f (complexSU2Embedding k * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • cartanMatrix (true, j)))) 0
  simp only [cartanMatrix, Bool.true_eq, ↓reduceIte]
  rw [eq1, eq2, h1.deriv, h2.deriv]
  rfl

private theorem polynomial_eval_curve (j : Fin 3) (p : MvPolynomial (Fin 3) ℂ)
    (k : ComplexSU2) (c : ℝ → ComplexSU2) (hc : c 0 = k)
    (hd : ∀ i, HasDerivAt (fun t => compactSphereCoordinate (c t) i)
      (MvPolynomial.eval (compactSphereCoordinate k) (compactPolynomialDerivative j (MvPolynomial.X i))) 0) :
    HasDerivAt (fun t => MvPolynomial.eval (compactSphereCoordinate (c t)) p)
      (MvPolynomial.eval (compactSphereCoordinate k) (compactPolynomialDerivative j p)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [compactPolynomialDerivative, polynomialRotation] using hasDerivAt_const (0 : ℝ) a
  | add p q hp hq =>
    convert hp.add hq using 1
    · simp only [map_add]; rfl
    · simp [compactPolynomialDerivative, polynomialRotation, mul_add, mul_sub, sub_mul, smul_add]
      ring
  | mul_X p i hp =>
    convert hp.mul (hd i) using 1
    · simp only [map_mul, MvPolynomial.eval_X]; rfl
    · simp only [hc, compactPolynomialDerivative, polynomialRotation, MvPolynomial.pderiv_mul,
        MvPolynomial.smul_eq_C_mul, map_mul, map_add, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      ring

theorem compact_derivative_transport_of_curves (s : ℝ)
    (hcurve : ∀ (j : Fin 3) (k : ComplexSU2), ∃ c : ℝ → ComplexSU2,
      c 0 = k ∧
      (∀ a b, HasDerivAt (fun t => (c t : Matrix (Fin 2) (Fin 2) ℂ) a b)
        (((k : Matrix (Fin 2) (Fin 2) ℂ) * compactMatrix j) a b) 0) ∧
      (∀ i, HasDerivAt (fun t => compactSphereCoordinate (c t) i)
        (MvPolynomial.eval (compactSphereCoordinate k) (compactPolynomialDerivative j (MvPolynomial.X i))) 0))
    (j : Fin 3) (p : MvPolynomial (Fin 3) ℂ) (f : PrincipalSeries s)
    (hpf : compactRestriction s f = polynomialCompactRestriction p) :
    compactRestriction s (localDerivative s (true, j) f) =
      polynomialCompactRestriction (compactPolynomialDerivative j p) := by
  funext k
  obtain ⟨c, hc, hm, hd⟩ := hcurve j k
  have hh := polynomial_eval_curve j p k c hc hd
  have he : (fun t => f (complexSU2Embedding (c t))) =
      (fun t => MvPolynomial.eval (compactSphereCoordinate (c t)) p) := by
    funext t
    exact congrFun hpf (c t)
  change localDerivative s (true, j) f (complexSU2Embedding k) = _
  rw [← curve_derivative s j f k c hc hm, he, hh.deriv]
  rfl

section TrigCurves
attribute [-simp] Complex.ofReal_cos Complex.ofReal_sin
 def trigMatrix (j : Fin 3) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let a : ℂ := Real.cos (t / Real.sqrt 2)
  let b : ℂ := Real.sin (t / Real.sqrt 2)
  ![!![a + Complex.I*b, 0; 0, a - Complex.I*b],
    !![a, Complex.I*b; Complex.I*b, a], !![a, -b; b, a]] j
 theorem trig_mem (j : Fin 3) (t : ℝ) :
    trigMatrix j t ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hs : (Real.cos (t / Real.sqrt 2) : ℂ)^2 + (Real.sin (t / Real.sqrt 2) : ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (t / Real.sqrt 2)
  simp only [div_eq_mul_inv] at hs
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext a b
    fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [trigMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
        Complex.star_def, Matrix.one_apply] <;> ring_nf <;> (try simp only [Complex.I_sq]) <;> linear_combination hs
  · fin_cases j <;> simp [trigMatrix, Matrix.det_fin_two] <;>
      ring_nf <;> (try simp only [Complex.I_sq]) <;> linear_combination hs
 def trigSU2 (j : Fin 3) (t : ℝ) : ComplexSU2 := ⟨trigMatrix j t, trig_mem j t⟩
private theorem trig_zero (j : Fin 3) : trigSU2 j 0 = 1 := by
  apply Subtype.ext
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [trigSU2, trigMatrix, Matrix.one_apply]
private theorem trig_derivative (j : Fin 3) :
    ∀ a b, HasDerivAt (fun t => (trigSU2 j t : Matrix (Fin 2) (Fin 2) ℂ) a b)
      (compactMatrix j a b) 0 := by
  have h := (hasDerivAt_id (0 : ℝ)).div_const (Real.sqrt 2)
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h.cos
  have hs := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h.sin
  simp only [Function.comp_def, Complex.ofRealCLM_apply, id_eq, zero_div, Real.sin_zero, Real.cos_zero, neg_zero, zero_mul, one_mul] at hc hs
  intro a b
  fin_cases j <;> fin_cases a <;> fin_cases b
  all_goals simp only [trigSU2, trigMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    compactMatrix, noncompactMatrix, Matrix.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  · convert hc.add (hs.const_mul Complex.I) using 1 <;> simp [Complex.I_sq, mul_assoc] <;> (first | rfl | (funext t; simp [mul_comm]) | (ring_nf; simp [Complex.I_sq]))
  · simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  · simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  · convert hc.sub (hs.const_mul Complex.I) using 1 <;> simp [Complex.I_sq, mul_assoc] <;> (first | rfl | (funext t; simp [mul_comm]) | (ring_nf; simp [Complex.I_sq]))
  · simpa using hc
  · convert hs.const_mul Complex.I using 1 <;> simp [Complex.I_sq, mul_assoc] <;> (first | rfl | (funext t; simp [mul_comm]) | (ring_nf; simp [Complex.I_sq]))
  · convert hs.const_mul Complex.I using 1 <;> simp [Complex.I_sq, mul_assoc] <;> (first | rfl | (funext t; simp [mul_comm]) | (ring_nf; simp [Complex.I_sq]))
  · simpa using hc
  · simpa using hc
  · convert hs.neg using 1 <;> simp [Complex.I_sq, mul_assoc] <;> (first | rfl | (funext t; simp [mul_comm]) | (ring_nf; simp [Complex.I_sq]))
  · convert hs using 1 <;> simp [Complex.I_sq, mul_assoc] <;> (first | rfl | (funext t; simp [mul_comm]) | (ring_nf; simp [Complex.I_sq]))
  · simpa using hc

theorem compact_trig_curve_exists (j : Fin 3) (k : ComplexSU2) :
    ∃ c : ℝ → ComplexSU2, c 0 = k ∧
      ∀ a b, HasDerivAt (fun t => (c t : Matrix (Fin 2) (Fin 2) ℂ) a b)
        (((k : Matrix (Fin 2) (Fin 2) ℂ) * compactMatrix j) a b) 0 := by
  refine ⟨fun t => k * trigSU2 j t, by simp [trig_zero], ?_⟩
  intro a b
  change HasDerivAt (fun t => ∑ l : Fin 2, (k : Matrix (Fin 2) (Fin 2) ℂ) a l *
    (trigSU2 j t : Matrix (Fin 2) (Fin 2) ℂ) l b) _ 0
  simpa [Matrix.mul_apply] using HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => (trig_derivative j l b).const_mul ((k : Matrix (Fin 2) (Fin 2) ℂ) a l))

end TrigCurves

theorem hopf_derivative_of_matrix_tangent (j : Fin 3) (k : ComplexSU2)
    (c : ℝ → ComplexSU2) (hc : c 0 = k)
    (hd : ∀ a b, HasDerivAt (fun t => (c t : Matrix (Fin 2) (Fin 2) ℂ) a b)
      (((k : Matrix (Fin 2) (Fin 2) ℂ) * compactMatrix j) a b) 0) :
    ∀ i, HasDerivAt (fun t => compactSphereCoordinate (c t) i)
      (MvPolynomial.eval (compactSphereCoordinate k) (compactPolynomialDerivative j (MvPolynomial.X i))) 0 := by
  have ha := hd 1 0
  have hb := hd 1 1
  have hab := ha.mul hb.star
  have habr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hab
  have habi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hab
  have haar := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (ha.mul ha.star)
  have hbbr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hb.mul hb.star)
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := by
    intro z
    simp [Complex.mul_re, Complex.sq_norm, Complex.normSq_apply, Complex.star_def]
  intro i
  fin_cases i
  · convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (habr.const_mul 2) using 1
    · funext t
      simp [compactSphereCoordinate, Function.comp_def, Complex.ofReal_mul, Complex.ofReal_add]
    · fin_cases j <;>
        simp [hc, compactPolynomialDerivative, compactCoefficient, polynomialRotation,
          compactAxis, compactMatrix, noncompactMatrix, Matrix.mul_apply, Fin.sum_univ_two,
          compactSphereCoordinate, hnorm, MvPolynomial.smul_eq_C_mul,
          Complex.star_def, Complex.mul_re, Complex.mul_im] <;>
        push_cast <;> ring
  · convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (habi.const_mul 2) using 1
    · funext t
      simp [compactSphereCoordinate, Function.comp_def, Complex.ofReal_mul, Complex.ofReal_add]
    · fin_cases j <;>
        simp [hc, compactPolynomialDerivative, compactCoefficient, polynomialRotation,
          compactAxis, compactMatrix, noncompactMatrix, Matrix.mul_apply, Fin.sum_univ_two,
          compactSphereCoordinate, hnorm, MvPolynomial.smul_eq_C_mul,
          Complex.star_def, Complex.mul_re, Complex.mul_im] <;>
        push_cast <;> ring
  · convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (haar.sub hbbr) using 1
    · funext t
      simp [compactSphereCoordinate, hnorm, Function.comp_def]
    · fin_cases j <;>
        simp [hc, compactPolynomialDerivative, compactCoefficient, polynomialRotation,
          compactAxis, compactMatrix, noncompactMatrix, Matrix.mul_apply, Fin.sum_univ_two,
          compactSphereCoordinate, hnorm, MvPolynomial.smul_eq_C_mul,
          Complex.star_def, Complex.mul_re, Complex.mul_im] <;>
        push_cast <;> ring

end DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.CompactDerivativeTransport

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.CompactNormalizedWeightBound
section






open scoped NumberField Classical NNReal BigOperators
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.RepresentationTheory.torus_weighted_chart_quantitative_prove
open KPGlobalTorusBorelNormTwistTransport
noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem delta_real_continuous : Continuous (fun t : E F ζ hζ =>
    (((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ))) := by
  have hc := NNReal.continuous_coe.comp
    (Units.continuous_val.comp (KPGlobalCenterRationalCharacter.nu_continuous F ζ hζ))
  have he : (fun t : E F ζ hζ => (((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ))) =
      (fun t : E F ζ hζ => (((KPGlobalCenterRationalCharacter.nu F ζ hζ t : ℝ≥0) : ℝ)) ^ (6 : ℕ)) := by
    funext t
    rw [KPGlobalCenterRationalCharacter.nu_formula, ← Real.rpow_natCast, ← Real.rpow_mul]
    · norm_num [KPGlobalTorusFunctionData.delta]
    · exact NNReal.coe_nonneg _
  rw [he]
  exact hc.pow 6

theorem normalized_weight_continuous (C : ModelData F ζ hζ) (s : ℂ) :
    Continuous (fun b : KPGlobalTorusPeriodizationInverse.B F ζ hζ C =>
      ‖(((((twist F ζ hζ (productModel F ζ hζ C) s).character b)⁻¹ : ℂˣ) : ℂ) *
        (KPGlobalTorusFunctionData.deltaHalf F ζ hζ b.val)⁻¹)‖) := by
  have hh : Continuous (fun b : KPGlobalTorusPeriodizationInverse.B F ζ hζ C =>
      KPGlobalTorusFunctionData.deltaHalf F ζ hζ b.val) :=
    Complex.continuous_ofReal.comp
      ((delta_real_continuous F ζ hζ).sqrt.comp continuous_subtype_val)
  have hn : ∀ b : KPGlobalTorusPeriodizationInverse.B F ζ hζ C,
      KPGlobalTorusFunctionData.deltaHalf F ζ hζ b.val ≠ 0 := by
    intro b
    unfold KPGlobalTorusFunctionData.deltaHalf
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2
      (NNReal.coe_pos.2 (pos_iff_ne_zero.2
        (Units.ne_zero (KPGlobalTorusFunctionData.delta F ζ hζ b.val))))))
  exact ((Units.continuous_val.comp
    (Continuous.inv (twist F ζ hζ (productModel F ζ hζ C) s).character.continuous)).mul
      (hh.inv₀ hn)).norm

theorem compact_normalized_weight_bound (C : ModelData F ζ hζ) (s : ℂ)
    (L : Set (KPGlobalTorusPeriodizationInverse.B F ζ hζ C)) (hL : IsCompact L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ b ∈ L,
      ‖(((((twist F ζ hζ (productModel F ζ hζ C) s).character b)⁻¹ : ℂˣ) : ℂ) *
        (KPGlobalTorusFunctionData.deltaHalf F ζ hζ b.val)⁻¹)‖ ≤ B := by
  obtain ⟨B, hB⟩ := hL.bddAbove_image
    (normalized_weight_continuous F ζ hζ C s).continuousOn
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro b hb
  exact (hB (Set.mem_image_of_mem _ hb)).trans (le_max_right _ _)

end
end DedekindZetaZeroFree.RepresentationTheory.torus_weighted_chart_quantitative_prove

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.Charts.WeightedJetEstimates
section








open scoped NumberField Classical NNReal BigOperators Topology
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.TorusChartTransport
open KPGlobalTorusBorelNormTwistTransport KPGlobalTorusFiniteStagesCofinality
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 800000

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem inducedFunctions_fiber_eval (P : Polarization F ζ hζ)
    (f : InducedFunctions F ζ hζ P) (g₀ : G F ζ hζ) (t : E F ζ hζ) :
    (f.val g₀).val.val t = (KPGlobalTorusFunctionData.deltaHalf F ζ hζ t)⁻¹ *
      (f.val (t.val * g₀)).val.val 1 := by
  have hc := f.property t 0 g₀
  have he := congrArg (fun v : Smooth F ζ hζ P => v.val.val 1) hc
  have hd : KPGlobalTorusFunctionData.deltaHalf F ζ hζ t ≠ 0 := by
    unfold KPGlobalTorusFunctionData.deltaHalf
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2
      (NNReal.coe_pos.2 (pos_iff_ne_zero.2
        (Units.ne_zero (KPGlobalTorusFunctionData.delta F ζ hζ t))))))
  have hn : KPGlobalTorusFunctionData.N F ζ hζ (0 : KPGlobalTorusFunctionData.Adeles F) = 1 :=
    (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  simp only [hn, mul_one, KPGlobalTorusPeriodizationInverse.rightAction_formula,
    Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, one_mul] at he
  calc (f.val g₀).val.val t
      = (KPGlobalTorusFunctionData.deltaHalf F ζ hζ t)⁻¹ *
          (KPGlobalTorusFunctionData.deltaHalf F ζ hζ t * (f.val g₀).val.val t) := by
        rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
    _ = _ := congrArg (fun z : ℂ => (KPGlobalTorusFunctionData.deltaHalf F ζ hζ t)⁻¹ * z)
        he.symm

theorem groupArchChart_commutes_finite (a : G F ζ hζ)
    (ha : a ∈ KPGlobalTorusFunctionData.finitePart F ζ hζ) (z : GroupArch F) :
    Commute (groupArchChart F ζ hζ z) a := by
  obtain ⟨b, hb, rfl⟩ := ha
  have hc : Commute (groupArchTuple F ζ hζ z) b := by
    show (groupArchTuple F ζ hζ z) * b = b * (groupArchTuple F ζ hζ z)
    apply RestrictedProduct.ext
    intro v
    cases v with
    | inl w =>
      have hw : b (Sum.inl w) = 1 := (Subgroup.mem_iInf.mp hb) w
      simp [hw]
    | inr q =>
      change 1 * b (Sum.inr q) = b (Sum.inr q) * 1
      simp
  exact hc.map ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ))

theorem complex_diagonal_chart_absorption (w : InfinitePlace F)
    (a y : (KPHilbert.Completion F (Sum.inl w))ˣ)
    (l u : KPHilbert.Completion F (Sum.inl w)) :
    KPStandardLocalRootLifts.A F ζ hζ (Sum.inl w) a *
        (KPStandardLocalRootLifts.LowerN F ζ hζ (Sum.inl w) l *
          KPStandardLocalRootLifts.A F ζ hζ (Sum.inl w) y *
          KPStandardLocalRootLifts.N F ζ hζ (Sum.inl w) u) =
      KPStandardLocalRootLifts.LowerN F ζ hζ (Sum.inl w) (l / (a : KPHilbert.Completion F (Sum.inl w))) *
        KPStandardLocalRootLifts.A F ζ hζ (Sum.inl w) (a * y) *
        KPStandardLocalRootLifts.N F ζ hζ (Sum.inl w) u := by
  unfold KPStandardLocalRootLifts.A KPStandardLocalRootLifts.LowerN KPStandardLocalRootLifts.N
  simp only [KPLocalCover.sectionMap_mul, KPLocalChartTopology.complex_sigmaTwo_eq_one,
    map_one, one_mul]
  congr 1
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [KPStandardLocalRootLifts.lowerN, KubotaRankTwo.coe_d, KubotaRankTwo.coe_n,
      Matrix.mul_apply, Fin.sum_univ_two]
  · ring
  · field_simp
  · left; field_simp

def groupArchDiagonalTransport (a : InfinitePlace F → ℂˣ) (z : GroupArch F) :
    GroupArch F := fun w i =>
  if i = 0 then z w i / (a w : ℂ) else
  if i = 1 then (a w : ℂ) * z w i else z w i

theorem groupArchDiagonalTransport_contDiff (a : InfinitePlace F → ℂˣ) :
    ContDiff ℝ (⊤ : ℕ∞) (groupArchDiagonalTransport F a) := by
  apply contDiff_pi.mpr
  intro w
  apply contDiff_pi.mpr
  intro i
  by_cases hi0 : i = 0
  · simp only [groupArchDiagonalTransport, hi0, ↓reduceIte]
    exact ((contDiff_apply ℝ _ 0).comp (contDiff_apply ℝ _ w)).div_const _
  · by_cases hi1 : i = 1
    · simp only [groupArchDiagonalTransport, hi0, hi1, ↓reduceIte]
      exact contDiff_const.mul ((contDiff_apply ℝ _ 1).comp (contDiff_apply ℝ _ w))
    · simp only [groupArchDiagonalTransport, hi0, hi1, ↓reduceIte]
      exact (contDiff_apply ℝ _ i).comp (contDiff_apply ℝ _ w)

theorem groupArchDiagonalTransport_domain (a : InfinitePlace F → ℂˣ)
    (z : GroupArch F) :
    groupArchDiagonalTransport F a z ∈ groupArchDomain F ↔
      z ∈ groupArchDomain F := by
  simp [groupArchDomain, groupArchDiagonalTransport, Units.ne_zero]

def groupArchDiagonalTransport_compact (a : InfinitePlace F → ℂˣ)
    (K : KPGlobalTorusFunctionData.JetCompact (groupArchDomain F)) :
    KPGlobalTorusFunctionData.JetCompact (groupArchDomain F) where
  set := groupArchDiagonalTransport F a '' K.set
  compact := K.compact.image (groupArchDiagonalTransport_contDiff F a).continuous
  inside := by
    rintro _ ⟨z, hz, rfl⟩
    exact (groupArchDiagonalTransport_domain F a z).2 (K.inside hz)

theorem groupArchDiagonalTransport_absorption (a : InfinitePlace F → ℂˣ)
    (z : GroupArch F) (hz : z ∈ groupArchDomain F) :
    KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (fun w => (a w : ℂ)) *
      groupArchChart F ζ hζ z =
      groupArchChart F ζ hζ (groupArchDiagonalTransport F a z) := by
  unfold KPGlobalTorusFunctionData.archDiagonalLift groupArchChart
  rw [← map_mul]
  apply congrArg
  rw [← map_mul]
  apply congrArg
  apply DFunLike.coe_injective
  funext v
  change KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ (fun w => (a w : ℂ)) v *
    groupArchTuple F ζ hζ z v =
    groupArchTuple F ζ hζ (groupArchDiagonalTransport F a z) v
  cases v with
  | inr q => simp [KPGlobalTorusFunctionData.archDiagonalTuple, groupArchTuple]
  | inl w =>
    have hz0 := hz w
    have haz0 : (a w : ℂ) * z w 1 ≠ 0 := mul_ne_zero (Units.ne_zero _) hz0
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)
    change KPStandardLocalRootLifts.A F ζ hζ (Sum.inl w)
        (if h : (a w : ℂ) = 0 then 1 else Units.mk0 (e.symm (a w)) _) *
        (KPStandardLocalRootLifts.LowerN F ζ hζ (Sum.inl w) (e.symm (z w 0)) *
          KPStandardLocalRootLifts.A F ζ hζ (Sum.inl w)
            (if h : z w 1 = 0 then 1 else Units.mk0 (e.symm (z w 1)) _) *
          KPStandardLocalRootLifts.N F ζ hζ (Sum.inl w) (e.symm (z w 2))) =
      KPStandardLocalRootLifts.LowerN F ζ hζ (Sum.inl w) (e.symm (z w 0 / (a w : ℂ))) *
        KPStandardLocalRootLifts.A F ζ hζ (Sum.inl w)
          (if h : (a w : ℂ) * z w 1 = 0 then 1 else Units.mk0 (e.symm ((a w : ℂ) * z w 1)) _) *
        KPStandardLocalRootLifts.N F ζ hζ (Sum.inl w) (e.symm (z w 2))
    simp only [hz0, haz0, Units.ne_zero, ↓reduceDIte]
    rw [complex_diagonal_chart_absorption F ζ hζ]
    congr 2
    · apply congrArg
      simp only [map_div₀, Units.val_mk0]
    · apply congrArg
      apply Units.ext
      simp only [Units.val_mul, Units.val_mk0, map_mul]

def groupArchDiagonalTransportCLM (a : InfinitePlace F → ℂˣ) :
    GroupArch F →L[ℝ] GroupArch F where
  toFun := groupArchDiagonalTransport F a
  map_add' := by
    intro z y
    funext w i
    simp only [groupArchDiagonalTransport, Pi.add_apply]
    split_ifs <;> ring
  map_smul' := by
    intro c z
    funext w i
    simp only [groupArchDiagonalTransport, Pi.smul_apply, Complex.real_smul, RingHom.id_apply]
    split_ifs <;> ring
  cont := (groupArchDiagonalTransport_contDiff F a).continuous

theorem inducedJet_pointwise (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (g : G F ζ hζ) (n : ℕ)
    (K : KPGlobalTorusFunctionData.JetCompact (groupArchDomain F))
    (f : InducedLevel F ζ hζ P J) (z : GroupArch F) (hz : z ∈ K.set) :
    ‖iteratedFDerivWithin ℝ n
      (fun y => (f.val.val (groupArchChart F ζ hζ y * g)).val.val 1)
      (groupArchDomain F) z‖ ≤ inducedJet F ζ hζ P J g n K f := by
  change _ ≤ inducedJetBound F ζ hζ P J g n K f
  apply le_csSup _ (Set.mem_image_of_mem _ hz)
  apply K.compact.bddAbove_image
  apply ContinuousOn.mono _ K.inside
  exact ((f.property.1 g).continuousOn_iteratedFDerivWithin (by simp)
    (groupArchDomain_open F).uniqueDiffOn).norm

set_option maxHeartbeats 4000000 in

theorem groupArchDiagonalTransport_jet_bound (a : InfinitePlace F → ℂˣ)
    (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (g : G F ζ hζ) (n : ℕ)
    (K : KPGlobalTorusFunctionData.JetCompact (groupArchDomain F))
    (f : InducedLevel F ζ hζ P J) (z : GroupArch F) (hz : z ∈ K.set) :
    ‖iteratedFDerivWithin ℝ n
      (fun y => (f.val.val (groupArchChart F ζ hζ
        (groupArchDiagonalTransport F a y) * g)).val.val 1)
      (groupArchDomain F) z‖ ≤
      ‖groupArchDiagonalTransportCLM F a‖ ^ n *
        inducedJet F ζ hζ P J g n (groupArchDiagonalTransport_compact F a K) f := by
  let L := groupArchDiagonalTransportCLM F a
  let H := fun y => (f.val.val (groupArchChart F ζ hζ y * g)).val.val 1
  have hpre : L ⁻¹' groupArchDomain F = groupArchDomain F := by
    ext y
    exact groupArchDiagonalTransport_domain F a y
  have hx : L z ∈ groupArchDomain F :=
    (groupArchDiagonalTransport_domain F a z).2 (K.inside hz)
  have hpreDiff : UniqueDiffOn ℝ (L ⁻¹' groupArchDomain F) := by
    rw [hpre]
    exact (groupArchDomain_open F).uniqueDiffOn
  have hid := L.iteratedFDerivWithin_comp_right (f.property.1 g)
    (groupArchDomain_open F).uniqueDiffOn hpreDiff hx (i := n) (by simp)
  change ‖iteratedFDerivWithin ℝ n (H ∘ L) (groupArchDomain F) z‖ ≤ _
  rw [hpre] at hid
  rw [hid]
  have hm := (iteratedFDerivWithin ℝ n H (groupArchDomain F) (L z)).norm_compContinuousLinearMap_le
    (fun _ : Fin n => L)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hm
  rw [mul_comm] at hm
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) n))
  exact inducedJet_pointwise F ζ hζ P J g n
    (groupArchDiagonalTransport_compact F a K) f (L z) (Set.mem_image_of_mem _ hz)

theorem weightedChartIntegrand_representative (C : ModelData F ζ hζ) (s : ℂ)
    (r : KPGlobalTorusPeriodizationInverse.AveragingRepresentatives F ζ hζ C)
    (f : InducedFunctions F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s))
    (g : G F ζ hζ) (z : GroupArch F)
    (x : KPGlobalTorusPeriodizationInverse.CompactIndex F ζ hζ C)
    (b : KPGlobalTorusPeriodizationInverse.B F ζ hζ C)
    (hb : KPGlobalTorusPeriodizationInverse.averagingClass F ζ hζ C b = x) :
    weightedChartIntegrand F ζ hζ C s r f g z x =
      (((twist F ζ hζ (productModel F ζ hζ C) s).character b)⁻¹ : ℂˣ) *
      (f.val (groupArchChart F ζ hζ z * g)).val.val b.val := by
  let r' : KPGlobalTorusPeriodizationInverse.AveragingRepresentatives F ζ hζ C :=
    { lift := fun y => if y = x then b else r.lift y
      projects := fun y => by split_ifs with h; exact hb.trans h.symm; exact r.projects y }
  have h := congrFun (weightedChartIntegrand_independent F ζ hζ C s r r' f g z) x
  simpa only [weightedChartIntegrand, r', ↓reduceIte] using h

theorem finite_representative_level_formula (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (r : KPGlobalTorusPeriodizationInverse.AveragingRepresentatives F ζ hζ C)
    (f : InducedLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J)
    (g a : G F ζ hζ)
    (x : KPGlobalTorusPeriodizationInverse.CompactIndex F ζ hζ C)
    (b : KPGlobalTorusPeriodizationInverse.B F ζ hζ C)
    (hb : KPGlobalTorusPeriodizationInverse.averagingClass F ζ hζ C b = x)
    (hbfin : b.val.val ∈ KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J)
    (hj : b.val.val * g = a * j.val) (z : GroupArch F) :
    weightedChartIntegrand F ζ hζ C s r f.val g z x =
      (((twist F ζ hζ (productModel F ζ hζ C) s).character b)⁻¹ : ℂˣ) *
      (KPGlobalTorusFunctionData.deltaHalf F ζ hζ b.val)⁻¹ *
      (f.val.val (groupArchChart F ζ hζ z * a)).val.val 1 := by
  rw [weightedChartIntegrand_representative F ζ hζ C s r f.val g z x b hb,
    inducedFunctions_fiber_eval F ζ hζ _ f.val _ b.val]
  have hm : b.val.val * (groupArchChart F ζ hζ z * g) =
      (groupArchChart F ζ hζ z * a) * j.val := by
    calc
      _ = (b.val.val * groupArchChart F ζ hζ z) * g := (mul_assoc _ _ _).symm
      _ = (groupArchChart F ζ hζ z * b.val.val) * g :=
        congrArg (fun t : G F ζ hζ => t * g)
          (groupArchChart_commutes_finite F ζ hζ _ hbfin z).symm.eq
      _ = groupArchChart F ζ hζ z * (b.val.val * g) := mul_assoc _ _ _
      _ = _ := by rw [hj, mul_assoc]
  rw [hm, f.property.2 _ j]
  ring

theorem inducedJet_le_finite_sup (P : Polarization F ζ hζ) (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
 (A : Finset (G F ζ hζ)) (n : ℕ) (K : KPGlobalTorusFunctionData.JetCompact (groupArchDomain F))
 (a : G F ζ hζ) (ha : a ∈ A) (f : InducedLevel F ζ hζ P J) :
 inducedJet F ζ hζ P J a n K f ≤
 ((A.image (fun a => (a,n,K))).sup (fun i => inducedJet F ζ hζ P J i.1 i.2.1 i.2.2)) f := by
  exact Finset.le_sup (s := A.image (fun a => (a,n,K))) (f := fun i => inducedJet F ζ hζ P J i.1 i.2.1 i.2.2)
    (Finset.mem_image.mpr ⟨a,ha,rfl⟩) f
theorem finite_representative_jet_estimate (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (r : KPGlobalTorusPeriodizationInverse.AveragingRepresentatives F ζ hζ C)
    (f : InducedLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J)
    (g a : G F ζ hζ) (n : ℕ)
    (K : KPGlobalTorusFunctionData.JetCompact (groupArchDomain F))
    (x : KPGlobalTorusPeriodizationInverse.CompactIndex F ζ hζ C)
    (b : KPGlobalTorusPeriodizationInverse.B F ζ hζ C)
    (hb : KPGlobalTorusPeriodizationInverse.averagingClass F ζ hζ C b = x)
    (hbfin : b.val.val ∈ KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J)
    (hj : b.val.val * g = a * j.val) (z : GroupArch F) (hz : z ∈ K.set) :
    ‖iteratedFDerivWithin ℝ n
      (fun y => weightedChartIntegrand F ζ hζ C s r f.val g y x)
      (groupArchDomain F) z‖ ≤
    ‖(((((twist F ζ hζ (productModel F ζ hζ C) s).character b)⁻¹ : ℂˣ) : ℂ) *
      (KPGlobalTorusFunctionData.deltaHalf F ζ hζ b.val)⁻¹)‖ *
      inducedJet F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J a n K f := by
  let c : ℂ := (((twist F ζ hζ (productModel F ζ hζ C) s).character b)⁻¹ : ℂˣ) *
      (KPGlobalTorusFunctionData.deltaHalf F ζ hζ b.val)⁻¹
  have he : (fun y => weightedChartIntegrand F ζ hζ C s r f.val g y x) =
      c • (fun y => (f.val.val (groupArchChart F ζ hζ y * a)).val.val 1) := by
    funext y
    exact finite_representative_level_formula F ζ hζ C s J r f g a x b hb hbfin j hj y
  have hf : ContDiffWithinAt ℝ n
      (fun y => (f.val.val (groupArchChart F ζ hζ y * a)).val.val 1)
      (groupArchDomain F) z := (f.property.1 a z (K.inside hz)).of_le (by simp)
  calc
    _ = ‖iteratedFDerivWithin ℝ n
        (c • (fun y => (f.val.val (groupArchChart F ζ hζ y * a)).val.val 1))
        (groupArchDomain F) z‖ := congrArg
          (fun q : GroupArch F → ℂ => ‖iteratedFDerivWithin ℝ n q (groupArchDomain F) z‖) he
    _ = ‖c‖ * ‖iteratedFDerivWithin ℝ n
        (fun y => (f.val.val (groupArchChart F ζ hζ y * a)).val.val 1)
        (groupArchDomain F) z‖ := by
      rw [iteratedFDerivWithin_const_smul_apply (R := ℂ) hf
        (groupArchDomain_open F).uniqueDiffOn (K.inside hz), norm_smul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (inducedJet_pointwise F ζ hζ _ J a n K f z hz) (norm_nonneg c)

theorem compact_finite_conjugated_level_partition
    (C : ModelData F ζ hζ) (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (g : G F ζ hζ) (T : Set (KPGlobalTorusPeriodizationInverse.B F ζ hζ C))
    (hT : IsCompact T)
    (hfin : ∀ b ∈ T, b.val.val ∈ KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    ∃ A : Finset (G F ζ hζ), ∀ b ∈ T, ∃ a ∈ A,
      ∃ j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J,
        b.val.val * g = a * j.val := by
  have hn : (KPGlobalTorusFunctionData.finitePart F ζ hζ).Normal := by
    rw [KPGlobalTorusFiniteStagesCofinality.finitePart_eq_closure F ζ hζ]
    exact ActualFiniteFactor.finiteSubgroup_normal F ζ hζ
  let e : KPGlobalTorusFunctionData.finitePart F ζ hζ ≃ₜ*
      KPGlobalTorusFunctionData.finitePart F ζ hζ :=
    { toFun := fun u => ⟨g⁻¹ * u.val * g, by
        have h := hn.conj_mem u.val u.property g⁻¹
        simpa only [inv_inv, mul_assoc] using h⟩
      invFun := fun u => ⟨g * u.val * g⁻¹, hn.conj_mem u.val u.property g⟩
      left_inv := by intro u; apply Subtype.ext; dsimp; group
      right_inv := by intro u; apply Subtype.ext; dsimp; group
      map_mul' := by intro u v; apply Subtype.ext; dsimp; group
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have he (u : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
      (e u).val = g⁻¹ * u.val * g := rfl
  let q : T → KPGlobalTorusFunctionData.finitePart F ζ hζ :=
    fun b => ⟨b.val.val.val, hfin b.val b.property⟩
  have hq : Continuous q := by
    exact (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  let U : T → Set T := fun b =>
    {c | e ((q b)⁻¹ * q c) ∈ J.toOpenSubgroup}
  have hU (b : T) : IsOpen (U b) :=
    J.toOpenSubgroup.isOpen.preimage (e.continuous.comp (continuous_const.mul hq))
  have hbU (b : T) : b ∈ U b := by
    change e ((q b)⁻¹ * q b) ∈ J.toOpenSubgroup
    simp
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU (by
    intro b _
    exact Set.mem_iUnion.mpr ⟨b, hbU b⟩)
  refine ⟨t.image (fun b => b.val.val.val * g), ?_⟩
  intro b hb
  obtain ⟨c, hc, hbc⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (⟨b, hb⟩ : T)))
  let u := e ((q c)⁻¹ * q ⟨b, hb⟩)
  let j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J :=
    ⟨u.val, ⟨u, hbc, rfl⟩⟩
  refine ⟨c.val.val.val * g, Finset.mem_image.mpr ⟨c, hc, rfl⟩, j, ?_⟩
  have hj : j.val = g⁻¹ * (c.val.val.val)⁻¹ * b.val.val * g := by
    change u.val = _
    rw [he]
    change g⁻¹ * ((c.val.val.val)⁻¹ * b.val.val) * g = _
    simp only [mul_assoc]
  rw [hj]
  group

theorem weightedChart_source_jet_bound (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (r : KPGlobalTorusPeriodizationInverse.AveragingRepresentatives F ζ hζ C)
    (g : G F ζ hζ) (n : ℕ)
    (K : KPGlobalTorusFunctionData.JetCompact (groupArchDomain F)) :
    ∃ S : Finset (G F ζ hζ × ℕ ×
        KPGlobalTorusFunctionData.JetCompact (groupArchDomain F)),
      ∃ B : ℝ, 0 ≤ B ∧
        ∀ f : InducedLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J,
          ∀ z ∈ K.set,
            ∀ x : KPGlobalTorusPeriodizationInverse.CompactIndex F ζ hζ C,
              ‖iteratedFDerivWithin ℝ n
                (fun y => weightedChartIntegrand F ζ hζ C s r f.val g y x)
                (groupArchDomain F) z‖ ≤
              B * (S.sup (fun i =>
                inducedJet F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s)
                  J i.1 i.2.1 i.2.2)) f := by
  have hh : ∃ T : Set (KPGlobalTorusPeriodizationInverse.B F ζ hζ C), IsCompact T ∧
      (∀ b ∈ T, b.val.val ∈ KPGlobalTorusFunctionData.finitePart F ζ hζ) ∧
      KPGlobalTorusPeriodizationInverse.averagingClass F ζ hζ C '' T = Set.univ :=
    actual_finite_compact_averaging_representatives F ζ hζ C
  obtain ⟨T, hTc, hTf, hTx⟩ := hh
  have hhA : ∃ A : Finset (G F ζ hζ), ∀ b ∈ T, ∃ a ∈ A,
      ∃ j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J,
        b.val.val * g = a * j.val :=
    compact_finite_conjugated_level_partition F ζ hζ C J g T hTc hTf
  obtain ⟨A, hA⟩ := hhA
  have hhB : ∃ B : ℝ, 0 ≤ B ∧ ∀ b ∈ T,
      ‖(((((twist F ζ hζ (productModel F ζ hζ C) s).character b)⁻¹ : ℂˣ) : ℂ) *
        (KPGlobalTorusFunctionData.deltaHalf F ζ hζ b.val)⁻¹)‖ ≤ B :=
    RepresentationTheory.torus_weighted_chart_quantitative_prove.compact_normalized_weight_bound
      F ζ hζ C s T hTc
  obtain ⟨B, hB, hBw⟩ := hhB
  refine ⟨A.image (fun a => (a, n, K)), B, hB, ?_⟩
  intro f z hz x
  have hx : x ∈ KPGlobalTorusPeriodizationInverse.averagingClass F ζ hζ C '' T := by
    rw [hTx]
    exact Set.mem_univ x
  obtain ⟨b, hb, hbx⟩ := hx
  have hAa : ∃ a : G F ζ hζ, a ∈ A ∧
      ∃ j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J,
        b.val.val * g = a * j.val := hA b hb
  obtain ⟨a, ha, j, hj⟩ := hAa
  have hjb := finite_representative_jet_estimate F ζ hζ C s J r f g a n K
    x b hbx (hTf b hb) j hj z hz
  have hjs := inducedJet_le_finite_sup F ζ hζ
    (twist F ζ hζ (rationalModel F ζ hζ) s) J A n K a ha f
  have hp := inducedJet_pointwise F ζ hζ
    (twist F ζ hζ (rationalModel F ζ hζ) s) J a n K f z hz
  have hnonneg : 0 ≤ inducedJet F ζ hζ
      (twist F ζ hζ (rationalModel F ζ hζ) s) J a n K f :=
    (norm_nonneg _).trans hp
  exact hjb.trans (mul_le_mul (hBw b hb) hjs hnonneg hB)

end
end DedekindZetaZeroFree.TorusChartTransport

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.UniformConjugateTorusFiberLevels
section






section

open scoped NumberField Classical NNReal BigOperators
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibilityBorelInduction.UniformFiberLevel
open KPGlobalTorusBorelNormTwistTransport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2000

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem exists_conjugate_finite_level
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (g : G F ζ hζ) :
    ∃ U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      ∀ t : KPGlobalTorusFunctionData.globalLevel F ζ hζ U,
        g⁻¹ * t.val * g ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ J := by
  have hn : (KPGlobalTorusFunctionData.finitePart F ζ hζ).Normal := by
    rw [KPGlobalTorusFiniteStagesCofinality.finitePart_eq_closure F ζ hζ]
    exact ActualFiniteFactor.finiteSubgroup_normal F ζ hζ
  let e : KPGlobalTorusFunctionData.finitePart F ζ hζ ≃ₜ*
      KPGlobalTorusFunctionData.finitePart F ζ hζ :=
    { toFun := fun u => ⟨g⁻¹ * u.val * g, by
        simpa only [inv_inv, mul_assoc] using hn.conj_mem u.val u.property g⁻¹⟩
      invFun := fun u => ⟨g * u.val * g⁻¹, hn.conj_mem u.val u.property g⟩
      left_inv := by intro u; apply Subtype.ext; dsimp; group
      right_inv := by intro u; apply Subtype.ext; dsimp; group
      map_mul' := by intro u v; apply Subtype.ext; dsimp; group
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ :=
    ⟨J.toOpenSubgroup.comap e.toMonoidHom e.continuous,
      e.toHomeomorph.isCompact_preimage.mpr J.isCompact⟩
  refine ⟨U, ?_⟩
  intro t
  obtain ⟨u, hu, he⟩ := t.property
  refine ⟨e u, hu, ?_⟩
  change g⁻¹ * u.val * g = g⁻¹ * t.val * g
  change u.val = t.val at he
  rw [he]

end
end DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibilityBorelInduction.UniformFiberLevel

end

section

open scoped NumberField Classical NNReal BigOperators
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibilityBorelInduction.UniformFiberLevel
open KPGlobalTorusBorelNormTwistTransport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2000

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem ordinaryTorus_isClosed :
    IsClosed (KPGlobalTorusFunctionData.ordinaryTorus F :
      Set (KPAdelicCoverRestrictedProduct.AdelicPGL2 F)) := by
  let q := QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
  apply (QuotientGroup.isQuotientMap_mk
    (KPAdelicCoverRestrictedProduct.scalarSubgroup F)).isClosed_preimage.mp
  have he : q ⁻¹' (KPGlobalTorusFunctionData.ordinaryTorus F : Set _) =
      {A : KPGlobalTorusFunctionData.AdelicMatrixGroup F | A 1 0 = 0 ∧ A 0 1 = 0} := by
    ext A
    constructor
    · intro h
      obtain ⟨B, hB, h10, h01⟩ := h
      rw [QuotientGroup.mk'_eq_mk'] at hB
      obtain ⟨z, hz, he⟩ := hB
      obtain ⟨u, rfl⟩ := hz
      rw [← he]
      simp [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.mul_apply, Matrix.scalar, Fin.sum_univ_two, h01, h10]
    · intro h
      exact ⟨A, rfl, h⟩
  change IsClosed (q ⁻¹' (KPGlobalTorusFunctionData.ordinaryTorus F : Set _))
  rw [he]
  have hc (i j : Fin 2) : Continuous
      (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp
      (Units.continuous_val : Continuous
        (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A.val)))
  exact (isClosed_eq (hc 1 0) continuous_const).inter
    (isClosed_eq (hc 0 1) continuous_const)

theorem actualTorus_isClosed :
    IsClosed ((KPGlobalTorusFunctionData.torus F ζ hζ) : Set (G F ζ hζ)) :=
  (ordinaryTorus_isClosed F).preimage
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.2.continuous

theorem exists_compact_conjugate_torus_level
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (g : G F ζ hζ) :
    ∃ U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      IsCompact (((KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap
        (KPGlobalTorusFunctionData.torus F ζ hζ).subtype) : Set (E F ζ hζ)) ∧
      ∀ t : (KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap
          (KPGlobalTorusFunctionData.torus F ζ hζ).subtype,
        g⁻¹ * t.val.val * g ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ J := by
  obtain ⟨U, hU⟩ := exists_conjugate_finite_level F ζ hζ J g
  refine ⟨U, ?_, ?_⟩
  · exact (actualTorus_isClosed F ζ hζ).isClosedEmbedding_subtypeVal.isCompact_preimage
      (globalLevel_isCompact F ζ hζ U)
  · intro t
    exact hU ⟨t.val.val, t.property⟩

end
end DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibilityBorelInduction.UniformFiberLevel

end

section

open scoped NumberField Classical NNReal BigOperators
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibilityBorelInduction.UniformFiberLevel
open KPGlobalTorusBorelNormTwistTransport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2000

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem fiber_rightAction_of_conjugate_mem (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (f : InducedLevel F ζ hζ P J) (g : G F ζ hζ) (t : E F ζ hζ)
    (hδ : KPGlobalTorusFunctionData.delta F ζ hζ t = 1)
    (ht : g⁻¹ * t.val * g ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ J) :
    KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ P t (f.val.val g) =
      f.val.val g := by
  have hc := f.val.property t 0 g
  have hn : KPGlobalTorusFunctionData.N F ζ hζ
      (0 : KPGlobalTorusFunctionData.Adeles F) = 1 :=
    (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  have hhalf : KPGlobalTorusFunctionData.deltaHalf F ζ hζ t = 1 := by
    simp [KPGlobalTorusFunctionData.deltaHalf, hδ]
  have hm : t.val * g = g * (g⁻¹ * t.val * g) := by group
  simp only [hn, mul_one, hhalf, one_smul] at hc
  rw [hm, f.property.2 g ⟨_, ht⟩] at hc
  exact hc.symm

theorem chart_fiber_rightLevel_of_compact_conjugate (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (g : G F ζ hζ) (H : Subgroup (E F ζ hζ))
    (hc : IsCompact (H : Set (E F ζ hζ)))
    (hfin : ∀ t : H, t.val.val ∈ KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (hconj : ∀ t : H,
      g⁻¹ * t.val.val * g ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ J)
    (f : InducedLevel F ζ hζ P J) (z : GroupArch F) :
    ∀ (t : H) (x : E F ζ hζ),
      (f.val.val (groupArchChart F ζ hζ z * g)).val.val (x * t.val) =
        (f.val.val (groupArchChart F ζ hζ z * g)).val.val x := by
  intro t x
  have hcomm := TorusChartTransport.groupArchChart_commutes_finite
    F ζ hζ t.val.val (hfin t) z
  have hm : (groupArchChart F ζ hζ z * g)⁻¹ * t.val.val *
      (groupArchChart F ζ hζ z * g) = g⁻¹ * t.val.val * g := by
    have he : t.val.val * groupArchChart F ζ hζ z =
        groupArchChart F ζ hζ z * t.val.val := hcomm.symm.eq
    calc
      _ = g⁻¹ * (groupArchChart F ζ hζ z)⁻¹ *
          (t.val.val * groupArchChart F ζ hζ z) * g := by group
      _ = _ := by rw [he]; group
  have hi := fiber_rightAction_of_conjugate_mem F ζ hζ P J f
    (groupArchChart F ζ hζ z * g) t.val
    (delta_compact_subgroup F ζ hζ H hc t) (hm ▸ hconj t)
  exact congrArg (fun v : Smooth F ζ hζ P => v.val.val x) hi

theorem chart_fiber_mem_torusSmoothLevel (P : Polarization F ζ hζ)
    (J U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (g : G F ζ hζ)
    (hc : IsCompact (((KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap
      (KPGlobalTorusFunctionData.torus F ζ hζ).subtype) : Set (E F ζ hζ)))
    (hconj : ∀ t : (KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap
        (KPGlobalTorusFunctionData.torus F ζ hζ).subtype,
      g⁻¹ * t.val.val * g ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ J)
    (f : InducedLevel F ζ hζ P J) (z : GroupArch F) :
    (f.val.val (groupArchChart F ζ hζ z * g)).val ∈
      KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ P U := by
  constructor
  · have hle : KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ P ≤
        KPGlobalTorusFunctionData.ArchSmooth P.H P.character.toMonoidHom
          (KPGlobalTorusFunctionData.torusArchChart F ζ hζ)
          (KPGlobalTorusFunctionData.torusArchDomain F) :=
      iSup_le fun _ => inf_le_left
    exact hle (f.val.val (groupArchChart F ζ hζ z * g)).property
  · intro t
    apply Subtype.ext
    funext x
    have hfin : ∀ t : (KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap
        (KPGlobalTorusFunctionData.torus F ζ hζ).subtype,
        t.val.val ∈ KPGlobalTorusFunctionData.finitePart F ζ hζ := by
      intro t
      rcases t.property with ⟨a, ha, he⟩
      change a.val = t.val.val at he
      rw [← he]
      exact a.property
    exact chart_fiber_rightLevel_of_compact_conjugate F ζ hζ P J g _ hc hfin hconj
      f z t x

theorem exists_uniform_chart_fiber_level
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (g : G F ζ hζ) :
    ∃ U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      ∀ (P : Polarization F ζ hζ) (f : InducedLevel F ζ hζ P J) (z : GroupArch F),
        (f.val.val (groupArchChart F ζ hζ z * g)).val ∈
          KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ P U := by
  obtain ⟨U, hc, hconj⟩ := exists_compact_conjugate_torus_level F ζ hζ J g
  exact ⟨U, fun P f z =>
    chart_fiber_mem_torusSmoothLevel F ζ hζ P J U g hc hconj f z⟩

end
end DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibilityBorelInduction.UniformFiberLevel

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.RationalDiagonalSmoothness
section






open scoped NumberField Classical NNReal BigOperators
open NumberField IsDedekindDomain MeasureTheory
namespace DedekindZetaZeroFree.RationalDiagonalSectionSmoothness
open KPGlobalTorusBorelNormTwistTransport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2000
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def rationalArchUnits (y : Fˣ) (w : InfinitePlace F) : ℂˣ :=
  Units.map ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom.comp
      (algebraMap F (KPHilbert.Completion F (Sum.inl w)))) y

theorem rationalLift_split (y : Fˣ) :
    ∃ b : G F ζ hζ, b ∈ KPGlobalTorusFunctionData.finitePart F ζ hζ ∧
      (KPGlobalTorusPeriodizationInverse.rationalLift F ζ hζ y).val.val =
        KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ
          (fun w => (rationalArchUnits F ζ hζ y w : ℂ)) * b := by
  let r := KPAdelicCoverRestrictedProduct.rationalTuple F ζ hζ (KubotaRankTwo.d F y 1)
  let a := KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ
    (fun w => (rationalArchUnits F ζ hζ y w : ℂ))
  let q := (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ)
  refine ⟨q (a⁻¹ * r), ?_, ?_⟩
  · refine ⟨a⁻¹ * r, ?_, rfl⟩
    apply Subgroup.mem_iInf.mpr
    intro w
    change (a (Sum.inl w))⁻¹ * r (Sum.inl w) = 1
    have he : a (Sum.inl w) = r (Sum.inl w) := by
      change KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ _ (Sum.inl w) =
        KPAdelicCoverRestrictedProduct.rationalCoordinates F ζ hζ _ (Sum.inl w)
      rw [KPAdelicCoverRestrictedProduct.rationalCoordinates_A]
      change KPStandardLocalRootLifts.A F ζ hζ (Sum.inl w)
        (if h : (rationalArchUnits F ζ hζ y w : ℂ) = 0 then 1 else
          Units.mk0 ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (KPHilbert.infinite_isComplex F ζ hζ w)).symm (rationalArchUnits F ζ hζ y w)) _) = _
      simp only [Units.ne_zero, ↓reduceDIte]
      congr 1
      apply Units.ext
      change (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).symm
          ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (KPHilbert.infinite_isComplex F ζ hζ w))
              (algebraMap F (KPHilbert.Completion F (Sum.inl w)) y.val)) = _
      exact RingEquiv.symm_apply_apply _ _
    change (a (Sum.inl w))⁻¹ * r (Sum.inl w) = 1
    rw [he, inv_mul_cancel]
  · change q r = q a * q (a⁻¹ * r)
    simp

theorem rational_eval_contDiffOn (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (f : InducedFunctions F ζ hζ P)
    (hf : f ∈ InducedLevel F ζ hζ P J) (g : G F ζ hζ) (y : Fˣ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => (f.val (groupArchChart F ζ hζ z * g)).val.val
        (KPGlobalTorusPeriodizationInverse.rationalLift F ζ hζ y).val)
      (groupArchDomain F) := by
  obtain ⟨b, hb, he⟩ := rationalLift_split F ζ hζ y
  have hc := (hf.1 (b * g)).comp
    (TorusChartTransport.groupArchDiagonalTransport_contDiff F
      (rationalArchUnits F ζ hζ y)).contDiffOn
    (fun z hz => (TorusChartTransport.groupArchDiagonalTransport_domain F
      (rationalArchUnits F ζ hζ y) z).2 hz)
  apply hc.congr
  intro z hz
  rw [TorusChartTransport.inducedFunctions_fiber_eval]
  have hhalf : KPGlobalTorusFunctionData.deltaHalf F ζ hζ
      (KPGlobalTorusPeriodizationInverse.rationalLift F ζ hζ y).val = 1 := by
    simp [KPGlobalTorusFunctionData.deltaHalf,
      KPGlobalTorusPeriodizationInverse.rationalLift, delta_rational]
  rw [hhalf, inv_one, one_mul, he]
  have hcomm := (TorusChartTransport.groupArchChart_commutes_finite F ζ hζ b hb z).eq
  have hm : (KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ
        (fun w => (rationalArchUnits F ζ hζ y w : ℂ)) * b) *
        (groupArchChart F ζ hζ z * g) =
      (KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ
        (fun w => (rationalArchUnits F ζ hζ y w : ℂ)) * groupArchChart F ζ hζ z) * (b * g) := by
    rw [mul_assoc, ← mul_assoc b, ← hcomm]
    group
  rw [hm, TorusChartTransport.groupArchDiagonalTransport_absorption F ζ hζ _ z hz]
  rfl

end
end DedekindZetaZeroFree.RationalDiagonalSectionSmoothness

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Torus.UniformPeriodizationSupport
section







open scoped NumberField Classical NNReal BigOperators
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibilityBorelInduction.UniformFiberLevel
open KPGlobalTorusBorelNormTwistTransport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2000

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

local instance fiberSupportSmoothTopology (P : Polarization F ζ hζ) :
    TopologicalSpace (Smooth F ζ hζ P) :=
  KPGlobalTorusFunctionData.torusSmoothTopology F ζ hζ P

local instance fiberSupportLevelAddGroup (P : Polarization F ζ hζ)
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    AddCommGroup (KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ P U) :=
  @Submodule.addCommGroup ℂ (KPGlobalTorusFunctionData.TorusFunctions F ζ hζ P)
    inferInstance inferInstance inferInstance _

local instance fiberSupportStageAddGroup (C : ModelData F ζ hζ)
    (L : KPGlobalTorusFiniteStages.Level F ζ hζ C) (P : Polarization F ζ hζ) :
    AddCommGroup (KPGlobalTorusFiniteStages.Stage F ζ hζ C L P) :=
  @Submodule.addCommGroup ℂ (KPGlobalTorusFunctionData.TorusFunctions F ζ hζ P)
    inferInstance inferInstance inferInstance _

theorem unitary_torus_level_finite (C : ModelData F ζ hζ)
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    Module.Finite ℂ (KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ
      (KPGlobalTorusFiniteStages.productModel F ζ hζ C) U) := by
  obtain ⟨L, hL⟩ := KPGlobalTorusFiniteStages.smooth_level_in_stage F ζ hζ C U _ (Or.inr rfl)
  letI := KPGlobalTorusFiniteStages.stage_module_finite F ζ hζ C L _ (Or.inr rfl)
  exact Module.Finite.of_injective (Submodule.inclusion hL) (Submodule.inclusion_injective hL)

theorem untwist_fiber_mem_unitary_level (C : ModelData F ζ hζ) (s : ℂ)
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (v : Smooth F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s))
    (hv : v.val ∈ KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ
      (twist F ζ hζ (productModel F ζ hζ C) s) U) :
    (KPGlobalTorusPeriodizationInverse.untwistProduct F ζ hζ C
      ((normTwist F ζ hζ (productModel F ζ hζ C) s).symm v)).val ∈
        KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ
          (KPGlobalTorusFiniteStages.productModel F ζ hζ C) U := by
  let H := (KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap
    (KPGlobalTorusFunctionData.torus F ζ hζ).subtype
  have hc : IsCompact (H : Set (E F ζ hζ)) :=
    (actualTorus_isClosed F ζ hζ).isClosedEmbedding_subtypeVal.isCompact_preimage
      (globalLevel_isCompact F ζ hζ U)
  let w := KPGlobalTorusPeriodizationInverse.untwistProduct F ζ hζ C
    ((normTwist F ζ hζ (productModel F ζ hζ C) s).symm v)
  constructor
  · have hle : KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ
        (KPGlobalTorusFiniteStages.productModel F ζ hζ C) ≤
        KPGlobalTorusFunctionData.ArchSmooth
          (KPGlobalTorusFiniteStages.productModel F ζ hζ C).H
          (KPGlobalTorusFiniteStages.productModel F ζ hζ C).character.toMonoidHom
          (KPGlobalTorusFunctionData.torusArchChart F ζ hζ)
          (KPGlobalTorusFunctionData.torusArchDomain F) :=
      iSup_le fun _ => inf_le_left
    exact hle w.property
  · intro j
    apply Subtype.ext
    funext t
    change w.val.val (t * j.val) = w.val.val t
    dsimp only [w]
    rw [KPGlobalTorusPeriodizationInverse.untwistProduct_formula,
      KPGlobalTorusPeriodizationInverse.untwistProduct_formula,
      normTwist_inverse_formula, normTwist_inverse_formula]
    have hδ := delta_compact_subgroup F ζ hζ H hc j
    have hν : KPGlobalCenterRationalCharacter.nu F ζ hζ j.val = 1 := by
      simp [KPGlobalCenterRationalCharacter.nu, hδ]
    have hnp : normPower F ζ hζ (-s) (t * j.val) = normPower F ζ hζ (-s) t := by
      simp [normPower, map_mul, hδ]
    rw [hnp, map_mul, hν, mul_one]
    rw [KPGlobalTorusFunctionData.rightLevel_covariance _ _ _ ⟨v.val, hv.2⟩ t j.val j.property]

theorem twisted_torus_level_finite (C : ModelData F ζ hζ) (s : ℂ)
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    Module.Finite ℂ (KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ
      (twist F ζ hζ (productModel F ζ hζ C) s) U) := by
  let hle : KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ
      (twist F ζ hζ (productModel F ζ hζ C) s) U ≤
      Smooth F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) := le_iSup _ U
  let incl := Submodule.inclusion hle
  let A := (KPGlobalTorusPeriodizationInverse.untwistProduct F ζ hζ C).toLinearMap.comp
    (((normTwist F ζ hζ (productModel F ζ hζ C) s).symm.toLinearMap).comp incl)
  have hA : ∀ v, (A v).val ∈ KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ
      (KPGlobalTorusFiniteStages.productModel F ζ hζ C) U := by
    intro v
    exact untwist_fiber_mem_unitary_level F ζ hζ C s U (incl v) v.property
  let B : KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ
      (twist F ζ hζ (productModel F ζ hζ C) s) U →ₗ[ℂ]
      KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ
        (KPGlobalTorusFiniteStages.productModel F ζ hζ C) U :=
    { toFun := fun v => ⟨(A v).val, hA v⟩
      map_add' := by
        intro v w
        apply Subtype.ext
        change (A (v + w)).val = (A v).val + (A w).val
        exact congrArg (fun x : KPGlobalTorusPeriodizationInverse.ProductUnitary F ζ hζ C => x.val)
          (A.map_add v w)
      map_smul' := by
        intro c v
        apply Subtype.ext
        change (A (c • v)).val = c • (A v).val
        exact congrArg (fun x : KPGlobalTorusPeriodizationInverse.ProductUnitary F ζ hζ C => x.val)
          (A.map_smul c v) }
  letI := unitary_torus_level_finite F ζ hζ C U
  apply Module.Finite.of_injective B
  intro v w h
  have he : A v = A w := by
    apply Subtype.ext
    exact congrArg (fun x : KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ
      (KPGlobalTorusFiniteStages.productModel F ζ hζ C) U => x.val) h
  exact (Submodule.inclusion_injective hle)
    ((normTwist F ζ hζ (productModel F ζ hζ C) s).symm.injective
      ((KPGlobalTorusPeriodizationInverse.untwistProduct F ζ hζ C).injective he))

theorem finite_support_at_twisted_level (C : ModelData F ζ hζ) (s : ℂ)
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    ∃ S : Finset (KPGlobalTorusPeriodizationInverse.PeriodizationIndex F ζ hζ C),
      ∀ v : KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ
          (twist F ζ hζ (productModel F ζ hζ C) s) U,
        ∀ a ∉ S, v.val.val ((TorusChartTransport.rationalRep F ζ hζ C).lift a).val = 0 := by
  let V := KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ
    (twist F ζ hζ (productModel F ζ hζ C) s) U
  let hle : V ≤ Smooth F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) :=
    le_iSup (KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ
      (twist F ζ hζ (productModel F ζ hζ C) s)) U
  let incl := Submodule.inclusion hle
  letI := twisted_torus_level_finite F ζ hζ C s U
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := ℂ) (M := V)
  have hex (i : Fin n) :
      ∃ S : Finset (KPGlobalTorusPeriodizationInverse.PeriodizationIndex F ζ hζ C),
        ∀ a ∉ S, (b i).val.val ((TorusChartTransport.rationalRep F ζ hζ C).lift a).val = 0 := by
    let w := (normTwist F ζ hζ (productModel F ζ hζ C) s).symm (incl (b i))
    obtain ⟨W, hW, S, hS⟩ := KPGlobalTorusPeriodizationInverse.periodization_locally_finite
      F ζ hζ C (TorusChartTransport.rationalRep F ζ hζ C) w 1
    refine ⟨S, ?_⟩
    intro a ha
    have h := hS 1 (mem_of_mem_nhds hW) a ha
    obtain ⟨y, hy⟩ := TorusChartTransport.rationalRep_rational F ζ hζ C a
    have hnp : normPower F ζ hζ (-s)
        ((TorusChartTransport.rationalRep F ζ hζ C).lift a).val = 1 := by
      rw [hy]
      simp [normPower, KPGlobalTorusPeriodizationInverse.rationalLift, delta_rational]
    change ((KPGlobalCenterRationalCharacter.lambdaR F ζ hζ
      ((TorusChartTransport.rationalRep F ζ hζ C).lift a))⁻¹ : ℂˣ) *
      w.val.val (((TorusChartTransport.rationalRep F ζ hζ C).lift a).val * 1) = 0 at h
    rw [mul_one, normTwist_inverse_formula, hnp, one_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (Units.ne_zero _)
  choose S hS using hex
  refine ⟨Finset.univ.biUnion S, ?_⟩
  intro v a ha
  let ev : V →ₗ[ℂ] ℂ :=
    (KPGlobalTorusFunctionData.evaluation
      (twist F ζ hζ (productModel F ζ hζ C) s).H
      (twist F ζ hζ (productModel F ζ hζ C) s).character.toMonoidHom
      ((TorusChartTransport.rationalRep F ζ hζ C).lift a).val).comp V.subtype
  have he : ev = 0 := (Submodule.linearMap_eq_zero_iff_of_span_eq_top ev hb).mpr (by
    rintro ⟨_, ⟨i, rfl⟩⟩
    exact hS i a (fun hai => ha (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hai⟩)))
  exact congrArg (fun L : V →ₗ[ℂ] ℂ => L v) he

theorem exists_uniform_chart_support (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (g : G F ζ hζ) :
    ∃ S : Finset (KPGlobalTorusPeriodizationInverse.PeriodizationIndex F ζ hζ C),
      ∀ (f : InducedLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J)
        (z : GroupArch F), ∀ a ∉ S,
          TorusChartTransport.chartTerm F ζ hζ C s f.val g a z = 0 := by
  obtain ⟨U, hU⟩ := exists_uniform_chart_fiber_level F ζ hζ J g
  obtain ⟨S, hS⟩ := finite_support_at_twisted_level F ζ hζ C s U
  refine ⟨S, ?_⟩
  intro f z a ha
  exact hS ⟨(f.val.val (groupArchChart F ζ hζ z * g)).val, hU _ f z⟩ a ha

end
end DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibilityBorelInduction.UniformFiberLevel

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.Charts.TwistedPeriodization
section







open scoped NumberField Classical NNReal BigOperators
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.TorusChartTransport
open KPGlobalTorusBorelNormTwistTransport
open KPGlobalTorusBorelTwistCompatibilityBorelInduction
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 800000

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem chartTerm_contDiffOn (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (f : InducedFunctions F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s))
    (hf : f ∈ InducedLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J)
    (g : G F ζ hζ)
    (a : KPGlobalTorusPeriodizationInverse.PeriodizationIndex F ζ hζ C) :
    ContDiffOn ℝ (⊤ : ℕ∞) (chartTerm F ζ hζ C s f g a) (groupArchDomain F) := by
  obtain ⟨y, hy⟩ := rationalRep_rational F ζ hζ C a
  unfold chartTerm
  rw [hy]
  exact RationalDiagonalSectionSmoothness.rational_eval_contDiffOn F ζ hζ _ J f hf g y

theorem chartTerm_eventually_zero (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (f : InducedFunctions F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s))
    (hf : f ∈ InducedLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J)
    (g : G F ζ hζ) (K : Set (GroupArch F)) (hK : IsCompact K)
    (hKU : K ⊆ groupArchDomain F) :
    ∃ S : Finset (KPGlobalTorusPeriodizationInverse.PeriodizationIndex F ζ hζ C),
      ∀ z ∈ K, ∀ a ∉ S, chartTerm F ζ hζ C s f g a z = 0 := by
  obtain ⟨S, hS⟩ := UniformFiberLevel.exists_uniform_chart_support F ζ hζ C s J g
  exact ⟨S, fun z _ a ha => hS ⟨f, hf⟩ z a ha⟩

theorem functionsP_chart_tsum (C : ModelData F ζ hζ) (s : ℂ)
    (f : InducedFunctions F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s))
    (g : G F ζ hζ) (z : GroupArch F) :
    ((functionsP F ζ hζ C s f).val (groupArchChart F ζ hζ z * g)).val.val 1
      = ∑' a, chartTerm F ζ hζ C s f g a z := by
  rw [show (functionsP F ζ hζ C s f).val (groupArchChart F ζ hζ z * g)
      = twistedP F ζ hζ C s (f.val (groupArchChart F ζ hζ z * g)) from rfl]
  rw [twistedP_rational_formula F ζ hζ C s (rationalRep F ζ hζ C)
    (rationalRep_rational F ζ hζ C) (f.val (groupArchChart F ζ hζ z * g)) 1]
  simp [chartTerm, mul_one]

end
end DedekindZetaZeroFree.TorusChartTransport

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.HolomorphicTorusMapsAndCompactRestriction
section






section

open scoped NumberField Classical NNReal BigOperators Pointwise
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

local instance smoothTopology4 (P : Polarization F ζ hζ) :
    TopologicalSpace (Smooth F ζ hζ P) :=
  KPGlobalTorusFunctionData.torusSmoothTopology F ζ hζ P

local instance inducedTop4 (P : Polarization F ζ hζ) : TopologicalSpace (Induced F ζ hζ P) :=
  inducedTopology F ζ hζ P

private theorem induced_smooth (P : Polarization F ζ hζ)
    (f : Induced F ζ hζ P) (g : G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => (f.val.val (groupArchChart F ζ hζ z * g)).val.val 1)
      (groupArchDomain F) := by
  have hf := f.property
  change f.val ∈ ⨆ J, InducedLevel F ζ hζ P J at hf
  exact Submodule.iSup_induction (motive := fun x : InducedFunctions F ζ hζ P =>
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => (x.val (groupArchChart F ζ hζ z * g)).val.val 1)
      (groupArchDomain F)) (fun J => InducedLevel F ζ hζ P J) hf
      (fun J x hx => hx.1 g) contDiffOn_const (fun x y hx hy => hx.add hy)

 theorem induced_mem_level (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (f : Induced F ζ hζ P)
    (hf : ∀ (g : G F ζ hζ) (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J),
      f.val.val (g * j.val) = f.val.val g) :
    f.val ∈ InducedLevel F ζ hζ P J :=
  ⟨induced_smooth F ζ hζ P f, hf⟩

 def inducedLevelMap (P Q : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (m : Induced F ζ hζ P →ₗ[ℂ] Induced F ζ hζ Q)
    (hm : ∀ f : InducedLevel F ζ hζ P J, ∀ (g : G F ζ hζ)
      (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J),
      (m (inducedStageInclusion F ζ hζ P J f)).val.val (g * j.val) =
      (m (inducedStageInclusion F ζ hζ P J f)).val.val g) :
    InducedLevel F ζ hζ P J →ₗ[ℂ] InducedLevel F ζ hζ Q J :=
  ((Induced F ζ hζ Q).subtype.comp (m.comp (inducedStageInclusion F ζ hζ P J))).codRestrict
    (InducedLevel F ζ hζ Q J) (fun f =>
      induced_mem_level F ζ hζ Q J (m (inducedStageInclusion F ζ hζ P J f)) (hm f))

local instance inducedFunctionsAddGroup4 (P : Polarization F ζ hζ) :
    AddCommGroup (InducedFunctions F ζ hζ P) := @Submodule.addCommGroup ℂ (G F ζ hζ → Smooth F ζ hζ P)
      inferInstance inferInstance inferInstance (InducedFunctions F ζ hζ P)

local instance inducedLevelAddGroup4 (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    AddCommGroup (InducedLevel F ζ hζ P J) := @Submodule.addCommGroup ℂ (InducedFunctions F ζ hζ P)
      inferInstance inferInstance inferInstance (InducedLevel F ζ hζ P J)

local instance inducedAddGroup4 (P : Polarization F ζ hζ) :
    AddCommGroup (Induced F ζ hζ P) := @Submodule.addCommGroup ℂ (InducedFunctions F ζ hζ P)
      inferInstance inferInstance inferInstance (Induced F ζ hζ P)

def levelRestriction (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (K : Subgroup (G F ζ hζ)) :
    InducedLevel F ζ hζ P J →ₗ[ℂ] (K → Smooth F ζ hζ P) where
  toFun f k := f.val.val k.val
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def CompactLevel (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (K : Subgroup (G F ζ hζ)) :
    Submodule ℂ (K → Smooth F ζ hζ P) := (levelRestriction F ζ hζ P J K).range

def restrictLevel (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (K : Subgroup (G F ζ hζ)) :
    InducedLevel F ζ hζ P J →ₗ[ℂ] CompactLevel F ζ hζ P J K :=
  (levelRestriction F ζ hζ P J K).rangeRestrict

def compactLevelTopology (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (K : Subgroup (G F ζ hζ)) :
    TopologicalSpace (CompactLevel F ζ hζ P J K) :=
  TopologicalSpace.coinduced (restrictLevel F ζ hζ P J K) (inducedLevelTopology F ζ hζ P J)

end
end DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.RationalPeriodizationJetEstimates
section






section

open scoped NumberField Classical NNReal BigOperators
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibilityBorelInduction
open KPGlobalTorusBorelNormTwistTransport
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 800000

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem contDiffOn_tsum_of_chart_locally_finite
    (C : ModelData F ζ hζ)
    (φ : GroupArch F → ℂ)
    (T : KPGlobalTorusPeriodizationInverse.PeriodizationIndex F ζ hζ C → GroupArch F → ℂ)
    (hφ : ∀ z, φ z = ∑' a, T a z)
    (hsmooth : ∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (T a) (groupArchDomain F))
    (hfin : ∀ K : Set (GroupArch F), IsCompact K → K ⊆ groupArchDomain F →
      ∃ S : Finset (KPGlobalTorusPeriodizationInverse.PeriodizationIndex F ζ hζ C),
        ∀ z ∈ K, ∀ a ∉ S, T a z = 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) φ (groupArchDomain F) := by
  refine contDiffOn_of_locally_contDiffOn ?_
  intro x hx
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp (groupArchDomain_open F) x hx
  have hr2 : (0 : ℝ) < r / 2 := by linarith
  refine ⟨interior (Metric.closedBall x (r / 2)), isOpen_interior, ?_, ?_⟩
  · exact Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr2)
  · obtain ⟨S, hS⟩ := hfin (Metric.closedBall x (r / 2)) (isCompact_closedBall x (r / 2))
      ((Metric.closedBall_subset_ball (by linarith)).trans hrsub)
    have hsum : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => ∑ a ∈ S, T a z) (groupArchDomain F) :=
      ContDiffOn.sum (fun a _ => hsmooth a)
    refine (hsum.mono Set.inter_subset_left).congr ?_
    intro z hz
    have hzK : z ∈ Metric.closedBall x (r / 2) := interior_subset hz.2
    rw [hφ z, tsum_eq_sum (fun a ha => hS z hzK a ha)]

theorem functionsP_chart_contDiff (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (f : InducedFunctions F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s))
    (hf : f ∈ InducedLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J)
    (g : G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => ((functionsP F ζ hζ C s f).val (groupArchChart F ζ hζ z * g)).val.val 1)
      (groupArchDomain F) := by
  refine contDiffOn_tsum_of_chart_locally_finite F ζ hζ C
    (fun z => ((functionsP F ζ hζ C s f).val (groupArchChart F ζ hζ z * g)).val.val 1)
    (TorusChartTransport.chartTerm F ζ hζ C s f g)
    (fun z => TorusChartTransport.functionsP_chart_tsum F ζ hζ C s f g z)
    (fun a => TorusChartTransport.chartTerm_contDiffOn F ζ hζ C s J f hf g a)
    (fun K hK hKU => TorusChartTransport.chartTerm_eventually_zero F ζ hζ C s J f hf g K hK hKU)

theorem functionsP_preserves_level (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (f : InducedFunctions F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s))
    (hf : f ∈ InducedLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J) :
    functionsP F ζ hζ C s f ∈
      InducedLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J := by
  constructor
  · intro g
    exact functionsP_chart_contDiff F ζ hζ C s J f hf g
  · intro g j
    change twistedP F ζ hζ C s (f.val (g * j.val)) = twistedP F ζ hζ C s (f.val g)
    rw [hf.2 g j]

end
end DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibilityBorelInduction

end

section

open scoped NumberField Classical NNReal BigOperators
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibilityBorelInduction.Continuity
open KPGlobalTorusBorelNormTwistTransport
noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

local instance inducedFunctionsAddGroup (P : Polarization F ζ hζ) :
    AddCommGroup (InducedFunctions F ζ hζ P) :=
  @Submodule.addCommGroup ℂ (G F ζ hζ → Smooth F ζ hζ P)
    inferInstance inferInstance inferInstance (InducedFunctions F ζ hζ P)

local instance inducedLevelAddGroup (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    AddCommGroup (InducedLevel F ζ hζ P J) :=
  @Submodule.addCommGroup ℂ (InducedFunctions F ζ hζ P)
    inferInstance inferInstance inferInstance (InducedLevel F ζ hζ P J)

theorem inducedLevelTopology_withSeminorms (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    letI := inducedLevelTopology F ζ hζ P J
    WithSeminorms (fun i : G F ζ hζ × ℕ ×
      KPGlobalTorusFunctionData.JetCompact (groupArchDomain F) =>
      inducedJet F ζ hζ P J i.1 i.2.1 i.2.2) := by
  exact WithSeminorms.mk (topology := inducedLevelTopology F ζ hζ P J) rfl

end
end DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibilityBorelInduction.Continuity

end

section

open scoped NumberField Classical NNReal BigOperators
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibilityBorelInduction.Continuity
open KPGlobalTorusBorelNormTwistTransport
noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

local instance criterionFunctionsAddGroup (P : Polarization F ζ hζ) :
    AddCommGroup (InducedFunctions F ζ hζ P) :=
  @Submodule.addCommGroup ℂ (G F ζ hζ → Smooth F ζ hζ P)
    inferInstance inferInstance inferInstance (InducedFunctions F ζ hζ P)

local instance criterionLevelAddGroup (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    AddCommGroup (InducedLevel F ζ hζ P J) :=
  @Submodule.addCommGroup ℂ (InducedFunctions F ζ hζ P)
    inferInstance inferInstance inferInstance (InducedLevel F ζ hζ P J)

theorem continuous_of_inducedJet_isBounded
    (P Q : Polarization F ζ hζ)
    (J J' : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (T : InducedLevel F ζ hζ P J →ₗ[ℂ] InducedLevel F ζ hζ Q J')
    (hp : letI := inducedLevelTopology F ζ hζ P J
      WithSeminorms (fun i : G F ζ hζ × ℕ ×
        KPGlobalTorusFunctionData.JetCompact (groupArchDomain F) =>
        inducedJet F ζ hζ P J i.1 i.2.1 i.2.2))
    (hq : letI := inducedLevelTopology F ζ hζ Q J'
      WithSeminorms (fun i : G F ζ hζ × ℕ ×
        KPGlobalTorusFunctionData.JetCompact (groupArchDomain F) =>
        inducedJet F ζ hζ Q J' i.1 i.2.1 i.2.2))
    (hT : Seminorm.IsBounded
      (fun i : G F ζ hζ × ℕ ×
        KPGlobalTorusFunctionData.JetCompact (groupArchDomain F) =>
        inducedJet F ζ hζ P J i.1 i.2.1 i.2.2)
      (fun i : G F ζ hζ × ℕ ×
        KPGlobalTorusFunctionData.JetCompact (groupArchDomain F) =>
        inducedJet F ζ hζ Q J' i.1 i.2.1 i.2.2) T) :
    @Continuous (InducedLevel F ζ hζ P J) (InducedLevel F ζ hζ Q J')
      (inducedLevelTopology F ζ hζ P J) (inducedLevelTopology F ζ hζ Q J') T := by
  letI := inducedLevelTopology F ζ hζ P J
  letI := inducedLevelTopology F ζ hζ Q J'
  exact WithSeminorms.continuous_of_isBounded hp hq T hT

end
end DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibilityBorelInduction.Continuity

end

section

open scoped NumberField Classical NNReal BigOperators
open NumberField IsDedekindDomain MeasureTheory
namespace DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibilityBorelInduction.UniformFiberLevel
open KPGlobalTorusBorelNormTwistTransport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 2000
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def rationalArchUnits (y : Fˣ) (w : InfinitePlace F) : ℂˣ :=
  Units.map ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom.comp
      (algebraMap F (KPHilbert.Completion F (Sum.inl w)))) y

theorem rationalLift_split (y : Fˣ) :
    ∃ b : G F ζ hζ, b ∈ KPGlobalTorusFunctionData.finitePart F ζ hζ ∧
      (KPGlobalTorusPeriodizationInverse.rationalLift F ζ hζ y).val.val =
        KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ
          (fun w => (rationalArchUnits F ζ hζ y w : ℂ)) * b := by
  let r := KPAdelicCoverRestrictedProduct.rationalTuple F ζ hζ (KubotaRankTwo.d F y 1)
  let a := KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ
    (fun w => (rationalArchUnits F ζ hζ y w : ℂ))
  let q := (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ)
  refine ⟨q (a⁻¹ * r), ?_, ?_⟩
  · refine ⟨a⁻¹ * r, ?_, rfl⟩
    apply Subgroup.mem_iInf.mpr
    intro w
    change (a (Sum.inl w))⁻¹ * r (Sum.inl w) = 1
    have he : a (Sum.inl w) = r (Sum.inl w) := by
      change KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ _ (Sum.inl w) =
        KPAdelicCoverRestrictedProduct.rationalCoordinates F ζ hζ _ (Sum.inl w)
      rw [KPAdelicCoverRestrictedProduct.rationalCoordinates_A]
      change KPStandardLocalRootLifts.A F ζ hζ (Sum.inl w)
        (if h : (rationalArchUnits F ζ hζ y w : ℂ) = 0 then 1 else
          Units.mk0 ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (KPHilbert.infinite_isComplex F ζ hζ w)).symm (rationalArchUnits F ζ hζ y w)) _) = _
      simp only [Units.ne_zero, ↓reduceDIte]
      congr 1
      apply Units.ext
      change (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).symm
          ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (KPHilbert.infinite_isComplex F ζ hζ w))
              (algebraMap F (KPHilbert.Completion F (Sum.inl w)) y.val)) = _
      exact RingEquiv.symm_apply_apply _ _
    change (a (Sum.inl w))⁻¹ * r (Sum.inl w) = 1
    rw [he, inv_mul_cancel]
  · change q r = q a * q (a⁻¹ * r)
    simp

theorem chartTerm_transport (C : ModelData F ζ hζ) (s : ℂ)
    (g : G F ζ hζ) (a : KPGlobalTorusPeriodizationInverse.PeriodizationIndex F ζ hζ C) :
    ∃ (u : InfinitePlace F → ℂˣ) (b : G F ζ hζ),
      ∀ (f : InducedFunctions F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s))
        (z : GroupArch F), z ∈ groupArchDomain F →
        TorusChartTransport.chartTerm F ζ hζ C s f g a z =
          (f.val (groupArchChart F ζ hζ (TorusChartTransport.groupArchDiagonalTransport F u z) * b)).val.val 1 := by
  obtain ⟨y, hy⟩ := TorusChartTransport.rationalRep_rational F ζ hζ C a
  obtain ⟨b, hb, he⟩ := rationalLift_split F ζ hζ y
  refine ⟨rationalArchUnits F ζ hζ y, b * g, ?_⟩
  intro f z hz
  unfold TorusChartTransport.chartTerm
  rw [TorusChartTransport.inducedFunctions_fiber_eval, hy]
  have hhalf : KPGlobalTorusFunctionData.deltaHalf F ζ hζ
      (KPGlobalTorusPeriodizationInverse.rationalLift F ζ hζ y).val = 1 := by
    simp [KPGlobalTorusFunctionData.deltaHalf,
      KPGlobalTorusPeriodizationInverse.rationalLift, delta_rational]
  rw [hhalf, inv_one, one_mul, he]
  have hc := (TorusChartTransport.groupArchChart_commutes_finite F ζ hζ b hb z).eq
  have hm : (KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ
        (fun w => (rationalArchUnits F ζ hζ y w : ℂ)) * b) *
        (groupArchChart F ζ hζ z * g) =
      (KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ
        (fun w => (rationalArchUnits F ζ hζ y w : ℂ)) * groupArchChart F ζ hζ z) * (b * g) := by
    rw [mul_assoc, ← mul_assoc b, ← hc]
    group
  rw [hm, TorusChartTransport.groupArchDiagonalTransport_absorption F ζ hζ _ z hz]

theorem chartTerm_contDiffOn_from_transport (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (f : InducedLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J)
    (g : G F ζ hζ) (a : KPGlobalTorusPeriodizationInverse.PeriodizationIndex F ζ hζ C) :
    ContDiffOn ℝ (⊤ : ℕ∞) (TorusChartTransport.chartTerm F ζ hζ C s f.val g a)
      (groupArchDomain F) := by
  obtain ⟨u, b, he⟩ := chartTerm_transport F ζ hζ C s g a
  have hc := (f.property.1 b).comp
    (TorusChartTransport.groupArchDiagonalTransport_contDiff F u).contDiffOn
    (fun z hz => (TorusChartTransport.groupArchDiagonalTransport_domain F u z).2 hz)
  exact hc.congr (fun z hz => he f.val z hz)

theorem chartTerm_jet_bound (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (g : G F ζ hζ) (n : ℕ)
    (K : KPGlobalTorusFunctionData.JetCompact (groupArchDomain F))
    (a : KPGlobalTorusPeriodizationInverse.PeriodizationIndex F ζ hζ C) :
    ∃ (b : G F ζ hζ) (L : KPGlobalTorusFunctionData.JetCompact (groupArchDomain F))
      (B : ℝ), 0 ≤ B ∧
      ∀ (f : InducedLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J)
        (z : GroupArch F), z ∈ K.set →
        ‖iteratedFDerivWithin ℝ n (TorusChartTransport.chartTerm F ζ hζ C s f.val g a)
          (groupArchDomain F) z‖ ≤
          B * inducedJet F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J b n L f := by
  obtain ⟨u, b, he⟩ := chartTerm_transport F ζ hζ C s g a
  refine ⟨b, TorusChartTransport.groupArchDiagonalTransport_compact F u K,
    ‖TorusChartTransport.groupArchDiagonalTransportCLM F u‖ ^ n,
    pow_nonneg (norm_nonneg _) n, ?_⟩
  intro f z hz
  have he' : (TorusChartTransport.chartTerm F ζ hζ C s f.val g a) =ᶠ[nhdsWithin z (groupArchDomain F)]
      (fun y => (f.val.val (groupArchChart F ζ hζ
        (TorusChartTransport.groupArchDiagonalTransport F u y) * b)).val.val 1) :=
    Filter.mem_of_superset self_mem_nhdsWithin (fun y hy => he f.val y hy)
  rw [he'.iteratedFDerivWithin_eq (he f.val z (K.inside hz)) n]
  exact TorusChartTransport.groupArchDiagonalTransport_jet_bound F ζ hζ u _ J b n K f z hz

end
end DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibilityBorelInduction.UniformFiberLevel

end

section

open scoped NumberField Classical NNReal BigOperators
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibilityBorelInduction
open KPGlobalTorusBorelNormTwistTransport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 2000

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

local instance functionsPLevelFunctionsAddGroup (P : Polarization F ζ hζ) :
    AddCommGroup (InducedFunctions F ζ hζ P) :=
  @Submodule.addCommGroup ℂ (G F ζ hζ → Smooth F ζ hζ P)
    inferInstance inferInstance inferInstance (InducedFunctions F ζ hζ P)

local instance functionsPLevelAddGroup (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    AddCommGroup (InducedLevel F ζ hζ P J) :=
  @Submodule.addCommGroup ℂ (InducedFunctions F ζ hζ P)
    inferInstance inferInstance inferInstance (InducedLevel F ζ hζ P J)

theorem functionsP_jet_le_of_finite_chart_terms (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (g : G F ζ hζ) (n : ℕ)
    (K : KPGlobalTorusFunctionData.JetCompact (groupArchDomain F))
    (f : InducedLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J)
    (S : Finset (KPGlobalTorusPeriodizationInverse.PeriodizationIndex F ζ hζ C))
    (B : ℝ) (hB : 0 ≤ B)
    (hfin : ∀ z ∈ K.set, ∀ᶠ y in nhdsWithin z (groupArchDomain F),
      ∀ a ∉ S, TorusChartTransport.chartTerm F ζ hζ C s f.val g a y = 0)
    (hsmooth : ∀ z ∈ K.set, ∀ a ∈ S, ContDiffWithinAt ℝ n
      (TorusChartTransport.chartTerm F ζ hζ C s f.val g a) (groupArchDomain F) z)
    (hbound : ∀ z ∈ K.set, ∀ a ∈ S,
      ‖iteratedFDerivWithin ℝ n (TorusChartTransport.chartTerm F ζ hζ C s f.val g a)
        (groupArchDomain F) z‖ ≤ B) :
    inducedJet F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J g n K
      (levelMap F ζ hζ _ _ (functionsP F ζ hζ C s)
        (functionsP_preserves_level F ζ hζ C s) J f) ≤ (S.card : ℝ) * B := by
  change inducedJetBound F ζ hζ _ J g n K _ ≤ _
  unfold inducedJetBound
  by_cases hK : K.set.Nonempty
  · apply csSup_le (hK.image _)
    rintro r ⟨z, hz, rfl⟩
    have hzU := K.inside hz
    have heq : (fun y => ((functionsP F ζ hζ C s f.val).val
        (groupArchChart F ζ hζ y * g)).val.val 1) =ᶠ[nhdsWithin z (groupArchDomain F)]
        (fun y => ∑ a ∈ S, TorusChartTransport.chartTerm F ζ hζ C s f.val g a y) := by
      filter_upwards [hfin z hz] with y hy
      rw [TorusChartTransport.functionsP_chart_tsum F ζ hζ C s f.val g y]
      exact tsum_eq_sum hy
    have heqz := heq.eq_of_nhdsWithin hzU
    change ‖iteratedFDerivWithin ℝ n
      (fun y => ((functionsP F ζ hζ C s f.val).val
        (groupArchChart F ζ hζ y * g)).val.val 1) (groupArchDomain F) z‖ ≤ _
    rw [heq.iteratedFDerivWithin_eq heqz n,
      iteratedFDerivWithin_fun_sum_apply (groupArchDomain_open F).uniqueDiffOn hzU
        (hsmooth z hz)]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (hbound z hz)).trans_eq
      (by simp))
  · have hE : K.set = ∅ := Set.not_nonempty_iff_eq_empty.mp hK
    simp only [hE, Set.image_empty, Real.sSup_empty]
    positivity

theorem functionsP_level_isBounded (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    Seminorm.IsBounded
      (fun i : G F ζ hζ × ℕ × KPGlobalTorusFunctionData.JetCompact (groupArchDomain F) =>
        inducedJet F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J i.1 i.2.1 i.2.2)
      (fun i : G F ζ hζ × ℕ × KPGlobalTorusFunctionData.JetCompact (groupArchDomain F) =>
        inducedJet F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J i.1 i.2.1 i.2.2)
      (levelMap F ζ hζ _ _ (functionsP F ζ hζ C s)
        (functionsP_preserves_level F ζ hζ C s) J) := by
  apply Seminorm.IsBounded.of_real
  rintro ⟨g, n, K⟩
  change ∃ (A : Finset (G F ζ hζ × ℕ × KPGlobalTorusFunctionData.JetCompact (groupArchDomain F)))
    (B : ℝ), ∀ f : InducedLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J,
      inducedJet F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J g n K
        (levelMap F ζ hζ _ _ (functionsP F ζ hζ C s)
          (functionsP_preserves_level F ζ hζ C s) J f) ≤
      B * (A.sup (fun i => inducedJet F ζ hζ
        (twist F ζ hζ (productModel F ζ hζ C) s) J i.1 i.2.1 i.2.2)) f
  obtain ⟨S, hS⟩ := UniformFiberLevel.exists_uniform_chart_support F ζ hζ C s J g
  choose b L B hB hb using (UniformFiberLevel.chartTerm_jet_bound F ζ hζ C s J g n K)
  let A := S.image (fun a => (b a, n, L a))
  let p := fun i : G F ζ hζ × ℕ × KPGlobalTorusFunctionData.JetCompact (groupArchDomain F) =>
    inducedJet F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J i.1 i.2.1 i.2.2
  let D := ∑ a ∈ S, B a
  have hD : 0 ≤ D := Finset.sum_nonneg (fun a _ => hB a)
  refine ⟨A, (S.card : ℝ) * D, ?_⟩
  intro f
  have hjet (a) (ha : a ∈ S) (z) (hz : z ∈ K.set) :
      ‖iteratedFDerivWithin ℝ n (TorusChartTransport.chartTerm F ζ hζ C s f.val g a)
        (groupArchDomain F) z‖ ≤ D * (A.sup p) f := by
    have hBa : B a ≤ D := Finset.single_le_sum (fun a _ => hB a) ha
    have hp : p (b a, n, L a) f ≤ (A.sup p) f :=
      Finset.le_sup (s := A) (f := p) (Finset.mem_image.mpr ⟨a, ha, rfl⟩) f
    exact (hb a f z hz).trans (mul_le_mul hBa hp (apply_nonneg _ _) hD)
  have ht := functionsP_jet_le_of_finite_chart_terms F ζ hζ C s J g n K f S
    (D * (A.sup p) f) (mul_nonneg hD (apply_nonneg _ _))
    (fun z _ => Filter.Eventually.of_forall (fun y a ha => hS f y a ha))
    (fun z hz a _ => (UniformFiberLevel.chartTerm_contDiffOn_from_transport F ζ hζ C s J
      f g a z (K.inside hz)).of_le (by simp))
    (fun z hz a ha => hjet a ha z hz)
  exact ht.trans_eq (by ring)

theorem functionsP_level_continuous (C : ModelData F ζ hζ) (s : ℂ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    @Continuous
      (InducedLevel F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J)
      (InducedLevel F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J)
      (inducedLevelTopology F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) J)
      (inducedLevelTopology F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) J)
      (levelMap F ζ hζ _ _ (functionsP F ζ hζ C s)
        (functionsP_preserves_level F ζ hζ C s) J) := by
  exact Continuity.continuous_of_inducedJet_isBounded F ζ hζ _ _ J J _
    (Continuity.inducedLevelTopology_withSeminorms F ζ hζ _ J)
    (Continuity.inducedLevelTopology_withSeminorms F ζ hζ _ J)
    (functionsP_level_isBounded F ζ hζ C s J)

end
end DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibilityBorelInduction

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.IwasawaNormTransport
section






open scoped NumberField Classical NNReal BigOperators Pointwise
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 100000

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

local instance smoothTopology6 (P : Polarization F ζ hζ) :
    TopologicalSpace (Smooth F ζ hζ P) :=
  KPGlobalTorusFunctionData.torusSmoothTopology F ζ hζ P

local instance inducedTop6 (P : Polarization F ζ hζ) : TopologicalSpace (Induced F ζ hζ P) :=
  inducedTopology F ζ hζ P

local instance compactTop6 (P : Polarization F ζ hζ)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) (K : Subgroup (G F ζ hζ)) :
    TopologicalSpace (CompactLevel F ζ hζ P J K) := compactLevelTopology F ζ hζ P J K

 def upperRoot (x : KPGlobalTorusFunctionData.Adeles F) :
    KPAdelicCoverRestrictedProduct.AdelicGL2 F :=
  Matrix.GeneralLinearGroup.transvection 0 1 (by decide) x
private theorem upperRoot_entries (x : KPGlobalTorusFunctionData.Adeles F) (i j : Fin 2) :
    upperRoot F x i j = (!![1, x; 0, 1]) i j := by
  fin_cases i <;> fin_cases j <;> simp [upperRoot, Matrix.transvection]
private theorem adele_ext (a b : KPGlobalTorusFunctionData.Adeles F)
    (h : ∀ v, KPAdelicCoverRestrictedProduct.adeleEval F v a = KPAdelicCoverRestrictedProduct.adeleEval F v b) : a = b := by
  apply Prod.ext
  · funext w
    exact h (Sum.inl w)
  · apply Subtype.ext
    funext q
    exact h (Sum.inr q)
private theorem projected_root (x : KPGlobalTorusFunctionData.Adeles F) :
    KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ (KPGlobalTorusFunctionData.N F ζ hζ x) =
      QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) (upperRoot F x) := by
  change QuotientGroup.mk' _ (KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ
    (KPGlobalTorusFunctionData.rootTuple F ζ hζ x)) = _
  congr 1
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  apply adele_ext F
  intro v
  have h := KPAdelicCoverRestrictedProduct.restrictedProjection_eval F ζ hζ
    (KPGlobalTorusFunctionData.rootTuple F ζ hζ x) v
  have he := congrArg (fun A : KPLocalCover.LocalGL2 F v => A i j) h
  change KPAdelicCoverRestrictedProduct.adeleEval F v
    ((KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ
      (KPGlobalTorusFunctionData.rootTuple F ζ hζ x)) i j) = _ at he
  rw [he]
  fin_cases i <;> fin_cases j <;>
    simp [KPGlobalTorusFunctionData.rootTuple, KPStandardLocalRootLifts.N,
      KPLocalCover.projection_apply, KPLocalCover.sectionMap, KubotaRankTwo.n,
      upperRoot_entries]
private theorem upper_unit {R : Type*} [CommRing R] (A : Matrix.GeneralLinearGroup (Fin 2) R) (h10 : A 1 0 = 0) :
    IsUnit (A 0 0) := by
  have h : IsUnit (Matrix.det (A : Matrix (Fin 2) (Fin 2) R)) :=
    (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := R) A).isUnit
  have hd : Matrix.det (A : Matrix (Fin 2) (Fin 2) R) = A 0 0 * A 1 1 := by
    simp only [Matrix.det_fin_two, h10, mul_zero, sub_zero]
  exact isUnit_of_mul_isUnit_left (hd ▸ h)
private theorem upper_diagonal {R : Type*} [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin 2) R) (h10 : A 1 0 = 0)
    (x : R) (hx : A 0 0 * x = A 0 1) :
    ((A * Matrix.GeneralLinearGroup.transvection (R := R) 0 1 (by decide) (-x) : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧
    ((A * Matrix.GeneralLinearGroup.transvection (R := R) 0 1 (by decide) (-x) : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := by
  constructor <;>
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transvection, h10, hx]

theorem iwasawaUpperUnits (A : KPAdelicCoverRestrictedProduct.AdelicGL2 F) (h10 : A 1 0 = 0) : IsUnit (A 0 0) ∧ IsUnit (A 1 1) := by
  have h : IsUnit (Matrix.det (A : Matrix (Fin 2) (Fin 2) (KPGlobalTorusFunctionData.Adeles F))) := (Matrix.GeneralLinearGroup.det A).isUnit
  have hd : Matrix.det (A : Matrix (Fin 2) (Fin 2) (KPGlobalTorusFunctionData.Adeles F)) = A 0 0 * A 1 1 := by simp [Matrix.det_fin_two, h10]
  exact ⟨isUnit_of_mul_isUnit_left (hd ▸ h), isUnit_of_mul_isUnit_right (hd ▸ h)⟩
def iwasawaUpperRatio (A : KPAdelicCoverRestrictedProduct.AdelicGL2 F) (h10 : A 1 0 = 0) : KPGlobalTorusFunctionData.Ideles F :=
  (iwasawaUpperUnits F A h10).1.unit * (iwasawaUpperUnits F A h10).2.unit⁻¹
theorem iwasawaUpperRatio_scalar (A B : KPAdelicCoverRestrictedProduct.AdelicGL2 F)
    (hA : A 1 0 = 0) (hB : B 1 0 = 0)
    (he : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A = QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) B) : iwasawaUpperRatio F A hA = iwasawaUpperRatio F B hB := by
  obtain ⟨C, hC, he⟩ := (QuotientGroup.mk'_eq_mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)).mp he
  obtain ⟨c, rfl⟩ := hC
  have he00 := congrArg (fun M : KPAdelicCoverRestrictedProduct.AdelicGL2 F => M 0 0) he
  have he11 := congrArg (fun M : KPAdelicCoverRestrictedProduct.AdelicGL2 F => M 1 1) he
  simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] at he00 he11
  have hu00 : (iwasawaUpperUnits F A hA).1.unit * c = (iwasawaUpperUnits F B hB).1.unit := by
    apply Units.ext
    simpa only [Units.val_mul, IsUnit.unit_spec] using he00
  have hu11 : (iwasawaUpperUnits F A hA).2.unit * c = (iwasawaUpperUnits F B hB).2.unit := by
    apply Units.ext
    simpa only [Units.val_mul, IsUnit.unit_spec] using he11
  unfold iwasawaUpperRatio
  rw [← hu00, ← hu11]
  group
theorem iwasawaUpperMul_zero (A B : KPAdelicCoverRestrictedProduct.AdelicGL2 F) (hA : A 1 0 = 0) (hB : B 1 0 = 0) : (A * B : KPAdelicCoverRestrictedProduct.AdelicGL2 F) 1 0 = 0 := by
  simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
theorem iwasawaUpperRatio_mul (A B : KPAdelicCoverRestrictedProduct.AdelicGL2 F) (hA : A 1 0 = 0) (hB : B 1 0 = 0) : iwasawaUpperRatio F (A * B) (iwasawaUpperMul_zero F A B hA hB) = iwasawaUpperRatio F A hA * iwasawaUpperRatio F B hB := by
  have hu00 : (iwasawaUpperUnits F (A * B) (iwasawaUpperMul_zero F A B hA hB)).1.unit = (iwasawaUpperUnits F A hA).1.unit * (iwasawaUpperUnits F B hB).1.unit := by
    apply Units.ext
    simp [IsUnit.unit_spec, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hB]
  have hu11 : (iwasawaUpperUnits F (A * B) (iwasawaUpperMul_zero F A B hA hB)).2.unit = (iwasawaUpperUnits F A hA).2.unit * (iwasawaUpperUnits F B hB).2.unit := by
    apply Units.ext
    simp [IsUnit.unit_spec, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hA]
  unfold iwasawaUpperRatio
  rw [hu00, hu11]
  simp only [mul_inv_rev]
  ac_rfl

private theorem upperRoot_zero (x : KPGlobalTorusFunctionData.Adeles F) :
    upperRoot F x 1 0 = 0 := by simp [upperRoot_entries]

private theorem upperRoot_ratio (x : KPGlobalTorusFunctionData.Adeles F) :
    iwasawaUpperRatio F (upperRoot F x) (upperRoot_zero F x) = 1 := by
  have h00 : (iwasawaUpperUnits F (upperRoot F x) (upperRoot_zero F x)).1.unit = 1 := by
    apply Units.ext
    simp [IsUnit.unit_spec, upperRoot_entries]
  have h11 : (iwasawaUpperUnits F (upperRoot F x) (upperRoot_zero F x)).2.unit = 1 := by
    apply Units.ext
    simp [IsUnit.unit_spec, upperRoot_entries]
  simp [iwasawaUpperRatio, h00, h11]

theorem iwasawaUpperRatio_torus (t : E F ζ hζ)
    (A : KPAdelicCoverRestrictedProduct.AdelicGL2 F) (h10 : A 1 0 = 0) (h01 : A 0 1 = 0)
    (hA : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A =
      KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ t.val) :
    iwasawaUpperRatio F A h10 = KPGlobalTorusFunctionData.p F ζ hζ t := by
  apply Units.ext
  change _ = (KPGlobalTorusFunctionData.torusRatio F
    ⟨KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ t.val, t.property⟩ : KPGlobalTorusFunctionData.Adeles F)
  rw [KPGlobalTorusFunctionData.ratio_formula F _ A hA h10 h01]
  rfl

theorem iwasawaUpperRatio_torus_root (t : E F ζ hζ)
    (x : KPGlobalTorusFunctionData.Adeles F)
    (B : KPAdelicCoverRestrictedProduct.AdelicGL2 F) (hB : B 1 0 = 0)
    (he : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) B =
      KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
        (t.val * KPGlobalTorusFunctionData.N F ζ hζ x)) :
    iwasawaUpperRatio F B hB = KPGlobalTorusFunctionData.p F ζ hζ t := by
  obtain ⟨A, hA, h10, h01⟩ := t.property
  have hrep : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
      (A * upperRoot F x) = QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) B := by
    rw [map_mul, hA, ← projected_root F ζ hζ x, ← map_mul, ← he]
  rw [← iwasawaUpperRatio_scalar F (A * upperRoot F x) B
    (iwasawaUpperMul_zero F A (upperRoot F x) h10 (upperRoot_zero F x)) hB hrep,
    iwasawaUpperRatio_mul F A (upperRoot F x) h10 (upperRoot_zero F x),
    upperRoot_ratio, mul_one]
  exact iwasawaUpperRatio_torus F ζ hζ t A h10 h01 hA

 theorem actual_borel_factorization (b : KPGlobalTorusFunctionData.borel F ζ hζ) :
    ∃ (t : E F ζ hζ) (x : KPGlobalTorusFunctionData.Adeles F),
      b.val = t.val * KPGlobalTorusFunctionData.N F ζ hζ x := by
  obtain ⟨A, hA, h10⟩ := b.property
  let u := (upper_unit A h10).unit
  let x : KPGlobalTorusFunctionData.Adeles F := ↑u⁻¹ * A 0 1
  have hx : A 0 0 * x = A 0 1 := by
    change A 0 0 * (↑u⁻¹ * A 0 1) = _
    have hu : (u : KPGlobalTorusFunctionData.Adeles F) = A 0 0 := (upper_unit A h10).unit_spec
    rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
  have ht : b.val * KPGlobalTorusFunctionData.N F ζ hζ (-x) ∈ E F ζ hζ := by
    change ∃ D : KPAdelicCoverRestrictedProduct.AdelicGL2 F,
      QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) D =
        KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
          (b.val * KPGlobalTorusFunctionData.N F ζ hζ (-x)) ∧ D 1 0 = 0 ∧ D 0 1 = 0
    refine ⟨A * upperRoot F (-x), ?_, upper_diagonal A h10 x hx⟩
    simp only [map_mul, projected_root, hA]
  refine ⟨⟨b.val * KPGlobalTorusFunctionData.N F ζ hζ (-x), ht⟩, x, ?_⟩
  have hn : KPGlobalTorusFunctionData.N F ζ hζ (-x) * KPGlobalTorusFunctionData.N F ζ hζ x = 1 := by
    rw [← KPGlobalTorusFunctionData.N_add, neg_add_cancel]
    exact (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  change b.val = (b.val * KPGlobalTorusFunctionData.N F ζ hζ (-x)) * KPGlobalTorusFunctionData.N F ζ hζ x
  rw [mul_assoc, hn, mul_one]

 theorem upper_units {R : Type*} [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin 2) R) (h10 : A 1 0 = 0) :
    IsUnit (A 0 0) ∧ IsUnit (A 1 1) := by
  have h : IsUnit (Matrix.det (A : Matrix (Fin 2) (Fin 2) R)) :=
    (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := R) A).isUnit
  have hd : Matrix.det (A : Matrix (Fin 2) (Fin 2) R) = A 0 0 * A 1 1 := by
    simp only [Matrix.det_fin_two, h10, mul_zero, sub_zero]
  exact ⟨isUnit_of_mul_isUnit_left (hd ▸ h), isUnit_of_mul_isUnit_right (hd ▸ h)⟩
 def ratio {R : Type*} [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin 2) R) (h10 : A 1 0 = 0) : Rˣ :=
  (upper_units A h10).1.unit * ((upper_units A h10).2.unit)⁻¹
private theorem upper_product {R : Type*} [CommRing R]
    (A B : Matrix.GeneralLinearGroup (Fin 2) R) (hA : A 1 0 = 0) (hB : B 1 0 = 0) :
    ((A * B : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by
  simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
private theorem ratio_mul {R : Type*} [CommRing R]
    (A B : Matrix.GeneralLinearGroup (Fin 2) R) (hA : A 1 0 = 0) (hB : B 1 0 = 0) :
    ratio (A * B) (upper_product A B hA hB) = ratio A hA * ratio B hB := by
  have h0 : (upper_units (A * B) (upper_product A B hA hB)).1.unit =
      (upper_units A hA).1.unit * (upper_units B hB).1.unit := by
    apply Units.ext
    simp [IsUnit.unit_spec, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hB]
  have h1 : (upper_units (A * B) (upper_product A B hA hB)).2.unit =
      (upper_units A hA).2.unit * (upper_units B hB).2.unit := by
    apply Units.ext
    simp [IsUnit.unit_spec, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hA]
  simp only [ratio, h0, h1]
  simp only [mul_inv_rev]; ac_rfl
private theorem ratio_eq (A B : KPAdelicCoverRestrictedProduct.AdelicGL2 F)
    (hA : A 1 0 = 0) (hB : B 1 0 = 0)
    (h : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A =
      QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) B) :
    ratio A hA = ratio B hB := by
  have hm := QuotientGroup.eq.mp h
  obtain ⟨z, hz⟩ := hm
  have he : B = A * Matrix.GeneralLinearGroup.scalar (Fin 2) z := by
    change Matrix.GeneralLinearGroup.scalar (Fin 2) z = A⁻¹ * B at hz
    rw [hz]
    group
  have h0 : (upper_units B hB).1.unit = (upper_units A hA).1.unit * z := by
    apply Units.ext
    simp only [IsUnit.unit_spec, Units.val_mul]
    rw [he]
    simp [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.scalar]
  have h1 : (upper_units B hB).2.unit = (upper_units A hA).2.unit * z := by
    apply Units.ext
    simp only [IsUnit.unit_spec, Units.val_mul]
    rw [he]
    simp [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.scalar]
  simp only [ratio, h0, h1]
  simp [mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]

private theorem root_upper (x : KPGlobalTorusFunctionData.Adeles F) :
    upperRoot F x 1 0 = 0 := by rw [upperRoot_entries]; rfl

 def borelRatio (b : KPGlobalTorusFunctionData.borel F ζ hζ) : KPGlobalTorusFunctionData.Ideles F :=
  ratio (Classical.choose b.property) (Classical.choose_spec b.property).2

private theorem borelRatio_formula (b : KPGlobalTorusFunctionData.borel F ζ hζ)
    (A : KPAdelicCoverRestrictedProduct.AdelicGL2 F)
    (hA : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A =
      KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ b.val) (h10 : A 1 0 = 0) :
    borelRatio F ζ hζ b = ratio A h10 := by
  apply ratio_eq F
  exact (Classical.choose_spec b.property).1.trans hA.symm

 theorem borelRatio_mul (b c : KPGlobalTorusFunctionData.borel F ζ hζ) :
    borelRatio F ζ hζ (b * c) = borelRatio F ζ hζ b * borelRatio F ζ hζ c := by
  let A := Classical.choose b.property
  let B := Classical.choose c.property
  have hA := Classical.choose_spec b.property
  have hB := Classical.choose_spec c.property
  rw [borelRatio_formula F ζ hζ (b * c) (A * B) (by
    change _ = KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ (b.val * c.val)
    exact (map_mul _ A B).trans ((congrArg₂ (fun a b => a * b) hA.1 hB.1).trans (map_mul _ b.val c.val).symm)) (upper_product A B hA.2 hB.2)]
  exact ratio_mul A B hA.2 hB.2

 theorem borel_torus (t : E F ζ hζ) : t.val ∈ KPGlobalTorusFunctionData.borel F ζ hζ := by
  obtain ⟨A, hA, h10, h01⟩ := t.property
  exact ⟨A, hA, h10⟩

 theorem borel_root (x : KPGlobalTorusFunctionData.Adeles F) :
    KPGlobalTorusFunctionData.N F ζ hζ x ∈ KPGlobalTorusFunctionData.borel F ζ hζ :=
  ⟨upperRoot F x, (projected_root F ζ hζ x).symm, root_upper F x⟩

 def borelElement (t : E F ζ hζ) (x : KPGlobalTorusFunctionData.Adeles F) :
    KPGlobalTorusFunctionData.borel F ζ hζ :=
  ⟨t.val * KPGlobalTorusFunctionData.N F ζ hζ x,
    Subgroup.mul_mem _ (borel_torus F ζ hζ t) (borel_root F ζ hζ x)⟩

 theorem borelRatio_torus (t : E F ζ hζ) :
    borelRatio F ζ hζ ⟨t.val, borel_torus F ζ hζ t⟩ = KPGlobalTorusFunctionData.p F ζ hζ t := by
  let A := Classical.choose t.property
  have hA := Classical.choose_spec t.property
  rw [borelRatio_formula F ζ hζ _ A hA.1 hA.2.1]
  apply Units.ext
  have hh := KPGlobalTorusFunctionData.ratio_formula F
    ⟨KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ t.val, t.property⟩ A hA.1 hA.2.1 hA.2.2
  change (ratio A hA.2.1 : KPGlobalTorusFunctionData.Adeles F) =
    ((KPGlobalTorusFunctionData.torusRatio F)
      ⟨KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ t.val, t.property⟩ : KPGlobalTorusFunctionData.Adeles F)
  rw [hh]
  unfold ratio
  simp only [Units.val_mul]

private theorem borelRatio_root (x : KPGlobalTorusFunctionData.Adeles F) :
    borelRatio F ζ hζ ⟨KPGlobalTorusFunctionData.N F ζ hζ x, borel_root F ζ hζ x⟩ = 1 := by
  rw [borelRatio_formula F ζ hζ _ (upperRoot F x) (projected_root F ζ hζ x).symm (root_upper F x)]
  have h0 : (upper_units (upperRoot F x) (root_upper F x)).1.unit = 1 := by
    apply Units.ext
    simp only [IsUnit.unit_spec, upperRoot_entries, Units.val_one]
    rfl
  have h1 : (upper_units (upperRoot F x) (root_upper F x)).2.unit = 1 := by
    apply Units.ext
    simp only [IsUnit.unit_spec, upperRoot_entries, Units.val_one]
    rfl
  simp only [ratio, h0, h1, inv_one, mul_one]

private theorem borelRatio_element (t : E F ζ hζ) (x : KPGlobalTorusFunctionData.Adeles F) :
    borelRatio F ζ hζ (borelElement F ζ hζ t x) = KPGlobalTorusFunctionData.p F ζ hζ t := by
  change borelRatio F ζ hζ (⟨t.val, borel_torus F ζ hζ t⟩ *
    ⟨KPGlobalTorusFunctionData.N F ζ hζ x, borel_root F ζ hζ x⟩) = _
  rw [borelRatio_mul, borelRatio_torus, borelRatio_root, mul_one]

 def borelRatioHom : KPGlobalTorusFunctionData.borel F ζ hζ →* KPGlobalTorusFunctionData.Ideles F where
  toFun := borelRatio F ζ hζ
  map_one' := by
    have h := borelRatio_torus F ζ hζ 1
    have he : (⟨(1 : E F ζ hζ).val, borel_torus F ζ hζ 1⟩ : KPGlobalTorusFunctionData.borel F ζ hζ) = 1 := Subtype.ext rfl
    rw [he, map_one] at h
    exact h
  map_mul' := borelRatio_mul F ζ hζ

 def borelDelta : KPGlobalTorusFunctionData.borel F ζ hζ →* (ℝ≥0)ˣ :=
  (KPGlobalTorusFunctionData.ideleAbs F).comp (borelRatioHom F ζ hζ)

private theorem borelDelta_element (t : E F ζ hζ) (x : KPGlobalTorusFunctionData.Adeles F) :
    borelDelta F ζ hζ (borelElement F ζ hζ t x) = KPGlobalTorusFunctionData.delta F ζ hζ t := by
  change KPGlobalTorusFunctionData.ideleAbs F (borelRatio F ζ hζ (borelElement F ζ hζ t x)) = _
  rw [borelRatio_element]
  rfl

structure IwasawaData where
  K : Subgroup (G F ζ hζ)
  compact : IsCompact (K : Set (G F ζ hζ))
  decomposition : ∀ g : G F ζ hζ,
    ∃ (t : E F ζ hζ) (x : KPGlobalTorusFunctionData.Adeles F) (k : K),
      g = (t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * k.val
  overlap : ∀ (t : E F ζ hζ) (x : KPGlobalTorusFunctionData.Adeles F),
    t.val * KPGlobalTorusFunctionData.N F ζ hζ x ∈ K →
      KPGlobalTorusFunctionData.delta F ζ hζ t = 1

def iwasawaNorm (D : IwasawaData F ζ hζ) (g : G F ζ hζ) : (ℝ≥0)ˣ :=
  KPGlobalTorusFunctionData.delta F ζ hζ (Classical.choose (D.decomposition g))

 theorem iwasawaNorm_formula (D : IwasawaData F ζ hζ)
    (t : E F ζ hζ) (x : KPGlobalTorusFunctionData.Adeles F) (k : D.K) :
    iwasawaNorm F ζ hζ D ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * k.val) =
      KPGlobalTorusFunctionData.delta F ζ hζ t := by
  let g := (t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * k.val
  let u := Classical.choose (D.decomposition g)
  let y := Classical.choose (Classical.choose_spec (D.decomposition g))
  let l := Classical.choose (Classical.choose_spec (Classical.choose_spec (D.decomposition g)))
  have hl : g = (u.val * KPGlobalTorusFunctionData.N F ζ hζ y) * l.val :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (D.decomposition g)))
  let b := borelElement F ζ hζ u y
  let c := borelElement F ζ hζ t x
  have he : (b⁻¹ * c).val = l.val * k.val⁻¹ := by
    have h : c.val * k.val = b.val * l.val := hl
    change b.val⁻¹ * c.val = _
    calc
      b.val⁻¹ * c.val = b.val⁻¹ * ((c.val * k.val) * k.val⁻¹) := by group
      _ = b.val⁻¹ * ((b.val * l.val) * k.val⁻¹) := by rw [h]
      _ = l.val * k.val⁻¹ := by group
  obtain ⟨v, z, hv⟩ := actual_borel_factorization F ζ hζ (b⁻¹ * c)
  have hK : v.val * KPGlobalTorusFunctionData.N F ζ hζ z ∈ D.K := by
    rw [← hv, he]
    exact D.K.mul_mem l.property (D.K.inv_mem k.property)
  have hd : borelDelta F ζ hζ (b⁻¹ * c) = 1 := by
    have hb : b⁻¹ * c = borelElement F ζ hζ v z := Subtype.ext hv
    rw [hb, borelDelta_element]
    exact D.overlap v z hK
  rw [map_mul, map_inv] at hd
  have hb := borelDelta_element F ζ hζ u y
  have hc := borelDelta_element F ζ hζ t x
  change (borelDelta F ζ hζ b)⁻¹ * borelDelta F ζ hζ c = 1 at hd
  rw [hb, hc] at hd
  change KPGlobalTorusFunctionData.delta F ζ hζ u = KPGlobalTorusFunctionData.delta F ζ hζ t
  exact inv_mul_eq_one.mp hd

theorem iwasawaNorm_right_compact (D : IwasawaData F ζ hζ)
    (g : G F ζ hζ) (k : D.K) :
    iwasawaNorm F ζ hζ D (g * k.val) = iwasawaNorm F ζ hζ D g := by
  obtain ⟨t, x, l, rfl⟩ := D.decomposition g
  have he : ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * l.val) * k.val =
      (t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * (l * k).val := by
    simp [mul_assoc]
  rw [he, iwasawaNorm_formula, iwasawaNorm_formula]

theorem iwasawaNorm_borel_mul (D : IwasawaData F ζ hζ)
    (t : E F ζ hζ) (x : KPGlobalTorusFunctionData.Adeles F) (g : G F ζ hζ) :
    iwasawaNorm F ζ hζ D ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
      KPGlobalTorusFunctionData.delta F ζ hζ t * iwasawaNorm F ζ hζ D g := by
  obtain ⟨u, y, k, rfl⟩ := D.decomposition g
  let b := borelElement F ζ hζ t x * borelElement F ζ hζ u y
  obtain ⟨v, z, hv⟩ := actual_borel_factorization F ζ hζ b
  have hd : KPGlobalTorusFunctionData.delta F ζ hζ v =
      KPGlobalTorusFunctionData.delta F ζ hζ t * KPGlobalTorusFunctionData.delta F ζ hζ u := by
    have hb : b = borelElement F ζ hζ v z := Subtype.ext hv
    have hm := (borelDelta F ζ hζ).map_mul (borelElement F ζ hζ t x) (borelElement F ζ hζ u y)
    change borelDelta F ζ hζ b = _ at hm
    rw [hb, borelDelta_element, borelDelta_element, borelDelta_element] at hm
    exact hm
  have he : (t.val * KPGlobalTorusFunctionData.N F ζ hζ x) *
      ((u.val * KPGlobalTorusFunctionData.N F ζ hζ y) * k.val) =
      (v.val * KPGlobalTorusFunctionData.N F ζ hζ z) * k.val := by
    rw [← hv]
    change _ = ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) *
      (u.val * KPGlobalTorusFunctionData.N F ζ hζ y)) * k.val
    exact (mul_assoc _ _ _).symm
  rw [he, iwasawaNorm_formula, iwasawaNorm_formula, hd]

theorem iwasawaNorm_compact (D : IwasawaData F ζ hζ) (k : D.K) :
    iwasawaNorm F ζ hζ D k.val = 1 := by
  have hn : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
    (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  have h := iwasawaNorm_formula F ζ hζ D 1 0 k
  simpa [hn] using h

end
end DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport

section

open scoped NumberField Classical NNReal BigOperators Pointwise
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 100000

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def iwasawaWeight (D : IwasawaData F ζ hζ) (s : ℂ) (g : G F ζ hζ) : ℂ :=
  Complex.exp (s * (Real.log (((iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ)) : ℂ))

 theorem iwasawaNorm_pos (D : IwasawaData F ζ hζ) (g : G F ζ hζ) :
    0 < (((iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ)) := by
  exact_mod_cast pos_iff_ne_zero.mpr (Units.ne_zero (iwasawaNorm F ζ hζ D g))

theorem iwasawaWeight_borel_mul (D : IwasawaData F ζ hζ) (s : ℂ)
    (t : E F ζ hζ) (x : KPGlobalTorusFunctionData.Adeles F) (g : G F ζ hζ) :
    iwasawaWeight F ζ hζ D s ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
      normPower F ζ hζ s t * iwasawaWeight F ζ hζ D s g := by
  have ht : 0 < (((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ)) := by
    exact_mod_cast pos_iff_ne_zero.mpr (Units.ne_zero (KPGlobalTorusFunctionData.delta F ζ hζ t))
  simp only [iwasawaWeight, normPower, iwasawaNorm_borel_mul, Units.val_mul,
    NNReal.coe_mul, Real.log_mul (ne_of_gt ht) (ne_of_gt (iwasawaNorm_pos F ζ hζ D g)),
    Complex.ofReal_add, mul_add, Complex.exp_add]

theorem iwasawaWeight_right_compact (D : IwasawaData F ζ hζ) (s : ℂ)
    (g : G F ζ hζ) (k : D.K) :
    iwasawaWeight F ζ hζ D s (g * k.val) = iwasawaWeight F ζ hζ D s g := by
  simp only [iwasawaWeight, iwasawaNorm_right_compact]

@[simp] theorem iwasawaWeight_compact (D : IwasawaData F ζ hζ) (s : ℂ) (k : D.K) :
    iwasawaWeight F ζ hζ D s k.val = 1 := by
  simp [iwasawaWeight, iwasawaNorm_compact]

@[simp] theorem iwasawaWeight_cancel (D : IwasawaData F ζ hζ) (s : ℂ) (g : G F ζ hζ) :
    iwasawaWeight F ζ hζ D s g * iwasawaWeight F ζ hζ D (-s) g = 1 := by
  simp only [iwasawaWeight, neg_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

section IwasawaLowerWeightPorts
open scoped Matrix.Norms.Elementwise ContDiff
private abbrev IwasawaLocalGL := Matrix.GeneralLinearGroup (Fin 2) ℂ
private def iwasawa_inverseHalfWeight (g : IwasawaLocalGL) : ℝ :=
  (‖g 1 0‖ ^ 2 + ‖g 1 1‖ ^ 2) / ‖((Matrix.GeneralLinearGroup.det g : ℂˣ) : ℂ)‖

private theorem iwasawa_inverseHalfWeight_pos (g : IwasawaLocalGL) : 0 < iwasawa_inverseHalfWeight g := by
  have hd := Matrix.GeneralLinearGroup.det_ne_zero g
  have hh : g 1 0 ≠ 0 ∨ g 1 1 ≠ 0 := by
    by_contra! hh
    exact hd (by simp [Matrix.det_fin_two, hh.1, hh.2])
  unfold iwasawa_inverseHalfWeight
  refine div_pos ?_ (norm_pos_iff.mpr (Units.ne_zero (Matrix.GeneralLinearGroup.det g)))
  rcases hh with h | h
  · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr h) 2) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.mpr h) 2)

private def iwasawa_matrixInverseHalfWeight (g : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (‖g 1 0‖ ^ 2 + ‖g 1 1‖ ^ 2) / ‖g.det‖

private theorem iwasawa_matrixInverseHalfWeight_smooth :
    ContDiffOn ℝ (⊤ : ℕ∞) iwasawa_matrixInverseHalfWeight {g | g.det ≠ 0} := by
  have hentry (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞)
      (fun g : Matrix (Fin 2) (Fin 2) ℂ => g i j) :=
    (contDiff_apply ℝ (fun _ => ℂ) j).comp (contDiff_apply ℝ (fun _ => (Fin 2 → ℂ)) i)
  have hdet : ContDiff ℝ (⊤ : ℕ∞)
      (fun g : Matrix (Fin 2) (Fin 2) ℂ => g.det) := by
    simp only [Matrix.det_fin_two]
    exact ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
  exact (((hentry 1 0).norm_sq (𝕜 := ℂ) |>.add ((hentry 1 1).norm_sq (𝕜 := ℂ))).contDiffOn).div
    (hdet.contDiffOn.norm ℂ (fun g hg => hg)) (fun g hg => norm_ne_zero_iff.mpr hg)

private theorem iwasawa_inverseHalfWeight_covariance
    (a d : ℂˣ) (b : ℂ) (g : IwasawaLocalGL) :
    let u : IwasawaLocalGL := Matrix.GeneralLinearGroup.mkOfDetNeZero
      !![(a : ℂ), b; 0, (d : ℂ)] (by simp [Matrix.det_fin_two])
    iwasawa_inverseHalfWeight (u * g) = (‖(a : ℂ) / (d : ℂ)‖)⁻¹ * iwasawa_inverseHalfWeight g := by
  dsimp only
  let u : IwasawaLocalGL := Matrix.GeneralLinearGroup.mkOfDetNeZero
      !![(a : ℂ), b; 0, (d : ℂ)] (by simp [Matrix.det_fin_two])
  have hu : ((Matrix.GeneralLinearGroup.det u : ℂˣ) : ℂ) = (a : ℂ) * (d : ℂ) := by
    simp [u, Matrix.det_fin_two]
  change iwasawa_inverseHalfWeight (u * g) = _
  unfold iwasawa_inverseHalfWeight
  simp only [map_mul, Units.val_mul]
  rw [hu, norm_mul, norm_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  have h0 : (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := rfl
  have h1 : (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (d : ℂ) := rfl
  simp only [h0, h1, zero_mul, zero_add, norm_mul, mul_pow, norm_div]
  field_simp

private theorem iwasawa_inverseHalfWeight_scalar (c : ℂˣ) (g : IwasawaLocalGL) :
    iwasawa_inverseHalfWeight (Matrix.GeneralLinearGroup.scalar (Fin 2) c * g) =
      iwasawa_inverseHalfWeight g := by
  have he : Matrix.GeneralLinearGroup.scalar (Fin 2) c =
      Matrix.GeneralLinearGroup.mkOfDetNeZero !![(c : ℂ), 0; 0, (c : ℂ)]
        (by simp [Matrix.det_fin_two]) := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar]
  rw [he, iwasawa_inverseHalfWeight_covariance]
  simp

 theorem iwasawa_compact_subtype (D : IwasawaData F ζ hζ) : CompactSpace D.K := by
  exact isCompact_iff_compactSpace.mp D.compact

 theorem iwasawa_compactAverage_normalization
    (D : IwasawaData F ζ hζ) (r : ℝ)
    (v : G F ζ hζ → ℝ) (hv : Continuous v)
    (hp : ∀ g, 0 < v g)
    (hc : ∀ (t : E F ζ hζ) (x : KPGlobalTorusFunctionData.Adeles F)
      (g : G F ζ hζ),
      v ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
        (((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ)).rpow r * v g) :
    letI : IsTopologicalGroup (G F ζ hζ) :=
      (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
    letI : CompactSpace D.K := iwasawa_compact_subtype F ζ hζ D
    letI : MeasurableSpace D.K := borel D.K
    letI : BorelSpace D.K := ⟨rfl⟩
    let μ : Measure D.K := Measure.haar
    (0 < ∫ k : D.K, v k.val ∂μ) ∧
    ∀ g, (∫ k : D.K, v (g * k.val) ∂μ) =
      (((iwasawaNorm F ζ hζ D g : ℝ≥0) : ℝ)).rpow r * (∫ k : D.K, v k.val ∂μ) := by
  dsimp only
  letI : IsTopologicalGroup (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  letI : CompactSpace D.K := iwasawa_compact_subtype F ζ hζ D
  letI : MeasurableSpace D.K := borel D.K
  letI : BorelSpace D.K := ⟨rfl⟩
  let μ : Measure D.K := Measure.haar
  constructor
  · apply (integral_pos_iff_support_of_nonneg (μ := μ) (fun k : D.K => (hp k.val).le)
      ((hv.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).mpr
    have he : Function.support (fun k : D.K => v k.val) = Set.univ := by
      ext k
      simp [Function.mem_support, ne_of_gt (hp k.val)]
    rw [he]
    exact isOpen_univ.measure_pos μ Set.univ_nonempty
  · intro g
    obtain ⟨t, x, k, rfl⟩ := D.decomposition g
    have heq : (fun l : D.K => v (((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * k.val) * l.val)) =
        (fun l : D.K => (((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ)).rpow r * v (k.val * l.val)) := by
      funext l
      rw [mul_assoc, hc]
    rw [heq, integral_const_mul, iwasawaNorm_formula]
    congr 1
    have he : (fun l : D.K => v (k.val * l.val)) =
        (fun l : D.K => v (k * l).val) := rfl
    rw [he]
    exact integral_mul_left_eq_self (fun l : D.K => v l.val) k

end IwasawaLowerWeightPorts
end
end DedekindZetaZeroFree.KPGlobalTorusBorelNormTwistTransport

end

end
