-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0349
public import DZ436.P0386
public import DZ436.P0323
public import DZ436.P0315
public import DZ436.P0327
public import DZ436.P0362
public import DZ436.P0388
public import DZ436.P0284
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character
public import DZ436.P0348
public import DZ436.P0383
public import DZ436.P0385
public import DZ436.P0379
public import DZ436.P0309
public import Mathlib

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.SmoothMeromorphicFunctions
section







noncomputable section
namespace DedekindZetaZeroFree.KPRankOneContinuation
open MeasureTheory KPGlobalEisensteinData
open scoped Topology

variable {G H J : Type*} [TopologicalSpace G] [AddCommGroup H] [Module ℂ H]

def SmoothMeromorphicOn (D : J → H →ₗ[ℂ] C(G, ℂ))
    (f : ℂ → H) (O : Set ℂ) : Prop :=
  ∀ z₀ ∈ O, ∃ (ρ : ℝ) (m : ℕ) (a : ℕ → H) (cleared : ℂ → H),
    0 < ρ ∧ Metric.ball z₀ ρ ⊆ O ∧
    SmoothPowerSeriesOn D z₀ ρ a cleared ∧
    ∀ z ∈ Metric.ball z₀ ρ, z ≠ z₀ → cleared z = (z - z₀) ^ m • f z

end DedekindZetaZeroFree.KPRankOneContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.GlobalResidualData
section












noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
open scoped NumberField Classical TensorProduct Topology NNReal BigOperators
open NumberField IsDedekindDomain MeasureTheory ValuativeRel

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev G := KPGlobalTorusFunctionData.G F ζ hζ

def complexCore : Submodule ℂ (KPCplxPrincipalSeriesCharts.PrincipalSeries
    KPCplxPrincipalSeriesCharts.negativeParameter) :=
  KPCplxActualImage.imageSubmodule (1 : ℂˣ) ⊓
    ⨆ ℓ : ℕ, KPCplxIntertwinerEigenvalues.harmonicKType
      KPCplxPrincipalSeriesCharts.negativeParameter ℓ

abbrev RationalFiber := KPGlobalTorusFunctionData.ScalarFunctions
  (KPGlobalCenterRationalCharacter.R F ζ hζ)
  (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ).toMonoidHom

structure RationalSplitting where
  lift : Matrix.ProjGenLinGroup (Fin 2) F →* G F ζ hζ
  on_matrix : ∀ g : KubotaRankTwo.GL2 F,
    lift (Matrix.ProjGenLinGroup.mk g) =
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.rationalHom F ζ hζ g)

abbrev ArchCoordinates := InfinitePlace F → Fin 3 → ℂ

def archBase : ArchCoordinates F := fun _ i => if i = 1 then 1 else 0

def archDomain : Set (ArchCoordinates F) := {x | ∀ w, x w 1 ≠ 0}

def archChart (x : ArchCoordinates F) : G F ζ hζ := by
  let tuple : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ :=
    ⟨fun v => match v with
      | Sum.inr _ => 1
      | Sum.inl w =>
        let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)
        KPStandardLocalRootLifts.N F ζ hζ (Sum.inl w) (e.symm (x w 0)) *
        KPStandardLocalRootLifts.A F ζ hζ (Sum.inl w)
          (if h : x w 1 = 0 then 1 else Units.mk0 (e.symm (x w 1))
            (by exact fun h0 => h (by simpa using congrArg e h0))) *
        KPStandardLocalRootLifts.LowerN F ζ hζ (Sum.inl w) (e.symm (x w 2)), by
      apply Filter.Eventually.of_forall
      intro v
      cases v with
      | inl w => exact Subgroup.mem_top _
      | inr q => exact Subgroup.one_mem _⟩
  exact KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ tuple)

abbrev Jet := Σ n : ℕ, Fin n → ArchCoordinates F

def complexCompactLift (w : InfinitePlace F)
    (k : KPCplxCharacterHaar.ComplexSU2) : G F ζ hζ :=
  let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F ζ hζ w)
  KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inl w)
      (KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
        (Matrix.GeneralLinearGroup.map e.symm.toRingHom
          (KPCplxCharacterHaar.complexSU2Embedding k))))

end DedekindZetaZeroFree.KPGlobalResidualConstruction

end

section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
open scoped NumberField Classical TensorProduct Topology NNReal BigOperators
open NumberField IsDedekindDomain MeasureTheory ValuativeRel

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev B := KPGlobalTorusFunctionData.borel F ζ hζ
abbrev A := KPGlobalTorusFunctionData.Adeles F
abbrev Y := A F ⧸ AdeleRing.principalSubgroup (𝓞 F) F
abbrev Places := KPHilbert.Place F

abbrev smoothRationalFiber : Submodule ℂ (RationalFiber F ζ hζ) := by
  letI : AddCommGroup (RationalFiber F ζ hζ) := inferInstance
  exact KPGlobalTorusFunctionData.SmoothUnion
    (KPGlobalCenterRationalCharacter.R F ζ hζ)
    (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ).toMonoidHom
    (KPGlobalTorusFunctionData.torusArchChart F ζ hζ)
    (KPGlobalTorusFunctionData.torusArchDomain F)
    (fun U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ =>
      (KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap
        (KPGlobalTorusFunctionData.torus F ζ hζ).subtype)

def upperConstantTerm (dq : Measure (Y F)) (f : G F ζ hζ → ℂ) (g : G F ζ hζ) : ℂ :=
  ∫ q, f (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g) ∂dq

end DedekindZetaZeroFree.KPGlobalResidualConstruction

end
end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Sections.LiteralSeries
section






noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree
namespace KPLiteralRaw

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev G := KPGlobalTorusFunctionData.G F ζ hζ
abbrev R := KPGlobalCenterRationalCharacter.R F ζ hζ
abbrev Functions := G F ζ hζ → ℂ

def rationalLift (γ : Matrix.ProjGenLinGroup (Fin 2) F) : G F ζ hζ :=
  KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.rationalHom F ζ hζ (Quotient.out γ))

def rightAction : Representation ℂ (G F ζ hζ) (Functions F ζ hζ) where
  toFun a :=
    { toFun := fun f g => f (g * a)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by ext f g; simp
  map_mul' := by intros; ext f g; simp [mul_assoc]

def Smooth (f : Functions F ζ hζ) : Prop :=
  Continuous f ∧
  (∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
    (fun x => f (g * KPGlobalResidualConstruction.archChart F ζ hζ x))
    (KPGlobalResidualConstruction.archDomain F)) ∧
  ∃ U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
    ∀ g u, u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U → f (g * u) = f g

def Induced (s : ℂ) (f : Functions F ζ hζ) : Prop :=
  Smooth F ζ hζ f ∧ ∀ (r : R F ζ hζ) (x : KPAdeles F) g,
    f ((r.val.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
      KPGlobalExceptionalParameter.realLogPower
        (((KPGlobalTorusFunctionData.delta F ζ hζ r.val : NNReal) : ℝ)) (1 / 2 + s) *
      (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) * f g

def IwasawaCompact (K : Subgroup (G F ζ hζ)) : Prop :=
  IsCompact (K : Set (G F ζ hζ)) ∧
  (∀ g, ∃ (t : KPGlobalTorusFunctionData.E F ζ hζ) (x : KPAdeles F) (k : K),
    g = (t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * k.val) ∧
  ∀ (w : InfinitePlace F) (k : KPCplxCharacterHaar.ComplexSU2),
    KPGlobalResidualConstruction.complexCompactLift F ζ hζ w k ∈ K

def KFinite (K : Subgroup (G F ζ hζ)) (f : Functions F ζ hζ) : Prop :=
  ∃ S : Submodule ℂ (Functions F ζ hζ), Module.Finite ℂ S ∧ f ∈ S ∧
    ∀ k : K, ∀ v ∈ S, rightAction F ζ hζ k.val v ∈ S

abbrev Flat (K : Subgroup (G F ζ hζ)) :=
  {f : ℂ → Functions F ζ hζ // (∀ s, Induced F ζ hζ s (f s)) ∧
    (∀ s (t : KPGlobalTorusFunctionData.E F ζ hζ) (k : K),
      f s (t.val * k.val) =
        KPGlobalExceptionalParameter.realLogPower
          (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) s *
        f 0 (t.val * k.val)) ∧ KFinite F ζ hζ K (f 0)}

def eisenstein (K : Subgroup (G F ζ hζ)) (f : Flat F ζ hζ K) (s : ℂ) (g : G F ζ hζ) : ℂ :=
  ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
    f.val s (rationalLift F ζ hζ (Quotient.out c) * g)

def Automorphic (f : Functions F ζ hζ) : Prop :=
  Smooth F ζ hζ f ∧
  (∀ γ g, f (rationalLift F ζ hζ γ * g) = f g) ∧
  ∀ ε g, f (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε * g) =
    (KPGlobalTorusFunctionData.iota F ζ hζ ε : ℂ) * f g

def residueSpan (K : Subgroup (G F ζ hζ))
    (cleared : Flat F ζ hζ K → ℂ → Functions F ζ hζ) : Submodule ℂ (Functions F ζ hζ) :=
  Submodule.span ℂ {v | ∃ f a, v = rightAction F ζ hζ a (cleared f 0)}

def residueCore (K : Subgroup (G F ζ hζ))
    (cleared : Flat F ζ hζ K → ℂ → Functions F ζ hζ) : Submodule ℂ (Functions F ζ hζ) :=
  KPGlobalEisensteinData.hcHeckeCore
    ((rightAction F ζ hζ).comp K.subtype)
    ((rightAction F ζ hζ).comp (KPGlobalTorusFunctionData.finitePart F ζ hζ).subtype)
    (residueSpan F ζ hζ K cleared)

def ExceptionalGerm (K : Subgroup (G F ζ hζ))
    (E cleared : Flat F ζ hζ K → ℂ → Functions F ζ hζ) : Prop :=
  (∀ f s, (1 : ℝ) / 3 < s.re → ∀ g,
    E f s g = eisenstein F ζ hζ K f s g) ∧
  (∀ f, ∃ (U : Set ℂ) (radius : ℝ),
    IsOpen U ∧ IsConnected U ∧
    {s : ℂ | (1 : ℝ) / 3 < s.re} ⊆ U ∧
    0 < radius ∧ Metric.ball (0 : ℂ) radius ⊆ U ∧
    (∀ g, MeromorphicOn (fun s => E f s g) U) ∧
    (∀ s ∈ Metric.ball (0 : ℂ) radius, s ≠ 0 → cleared f s = s • E f s) ∧
    (∀ g, AnalyticOnNhd ℂ (fun s => cleared f s g) (Metric.ball (0 : ℂ) radius)))

end KPLiteralRaw

end DedekindZetaZeroFree

end

section

noncomputable section
open scoped NumberField Classical Topology
open NumberField
namespace DedekindZetaZeroFree.KPLiteral
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev G := KPGlobalTorusFunctionData.G F ζ hζ

def IwasawaCompact (K : Subgroup (G F ζ hζ)) : Prop :=
  IsCompact (K : Set (G F ζ hζ)) ∧
  (∀ g, ∃ (t : KPGlobalTorusFunctionData.E F ζ hζ) (x : KPAdeles F) (k : K),
    g = (t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * k.val) ∧
  ∀ (w : InfinitePlace F) (k : KPCplxCharacterHaar.ComplexSU2),
    KPGlobalResidualConstruction.complexCompactLift F ζ hζ w k ∈ K
end DedekindZetaZeroFree.KPLiteral

end
end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.SmoothSections.CompactJetHolomorphy
section






noncomputable section
open scoped Topology NNReal
open Filter
set_option backward.isDefEq.respectTransparency false

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.FiniteStageAnalytic

variable {G₀ V J S : Type*} [TopologicalSpace G₀] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]

 def compactJet (D : J → V →ₗ[ℂ] C(G₀, ℂ))
    (ι : S →ₗ[ℂ] V) (i : KPGlobalEisensteinData.DifferentialCompact G₀ J) :
    S →ₗ[ℂ] C(i.compact, ℂ) where
  toFun v := (D i.operator (ι v)).restrict i.compact
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

private theorem compactJet_bound (D : J → V →ₗ[ℂ] C(G₀, ℂ))
    (ι : S →ₗ[ℂ] V) (i : KPGlobalEisensteinData.DifferentialCompact G₀ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, KPGlobalEisensteinData.smoothSeminorm D i (ι v) ≤ C * ‖v‖ := by
  letI : CompactSpace i.compact := isCompact_iff_compactSpace.mp i.isCompact
  let T := (compactJet D ι i).toContinuousLinearMap
  exact ⟨‖T‖, norm_nonneg _, T.le_opNorm⟩

theorem powerSeries_into_smooth (D : J → V →ₗ[ℂ] C(G₀, ℂ))
    (ι : S →ₗ[ℂ] V) {f : ℂ → S} {p : FormalMultilinearSeries ℂ ℂ S}
    {z₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : HasFPowerSeriesOnBall f p z₀ (ENNReal.ofReal ρ)) :
    KPGlobalEisensteinData.SmoothPowerSeriesOn D z₀ ρ
      (fun n => ι (p.coeff n)) (fun z => ι (f z)) := by
  intro i r hr hrρ ε hε
  obtain ⟨C, hC, hb⟩ := compactJet_bound D ι i
  let R : NNReal := ⟨(r + ρ) / 2, by positivity⟩
  have hR : (R : ENNReal) < ENNReal.ofReal ρ := by
    rw [ENNReal.coe_lt_ofReal]
    change (r + ρ) / 2 < ρ
    linarith
  have hu := hf.tendstoUniformlyOn' hR
  rw [Metric.tendstoUniformlyOn_iff] at hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu (ε / (C + 1)) (by positivity))
  refine ⟨N, fun M hM z hz => ?_⟩
  have hzR : z ∈ Metric.ball z₀ (R : ℝ) := by
    apply Metric.mem_ball.mpr
    apply (Metric.mem_closedBall.mp hz).trans_lt
    change r < (r + ρ) / 2
    linarith
  have hn := hN M hM z hzR
  have heq : (∑ q ∈ Finset.range M, (z - z₀) ^ q • ι (p.coeff q)) - ι (f z) =
      ι (p.partialSum M (z - z₀) - f z) := by
    simp [FormalMultilinearSeries.partialSum, FormalMultilinearSeries.apply_eq_pow_smul_coeff]
  rw [heq]
  apply lt_of_le_of_lt (hb _)
  have hsmall : (C + 1) * ‖p.partialSum M (z - z₀) - f z‖ < ε := by
    rw [dist_eq_norm] at hn
    simpa only [norm_sub_rev, mul_comm] using
      (lt_div_iff₀ (by positivity : 0 < C + 1)).mp hn
  nlinarith [norm_nonneg (p.partialSum M (z - z₀) - f z)]

theorem holomorphic_into_smooth (D : J → V →ₗ[ℂ] C(G₀, ℂ))
    (ι : S →ₗ[ℂ] V) {f : ℂ → S} {O : Set ℂ}
    (hO : IsOpen O) (hf : DifferentiableOn ℂ f O) :
    KPGlobalEisensteinData.SmoothHolomorphicOn D (fun z => ι (f z)) O := by
  letI : CompleteSpace S := FiniteDimensional.complete ℂ S
  intro z hz
  obtain ⟨t, ht, htb⟩ := Metric.isOpen_iff.mp hO z hz
  let ρ := t / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hc : Metric.closedBall z ρ ⊆ O := by
    intro w hw
    apply htb
    apply Metric.mem_ball.mpr
    apply (Metric.mem_closedBall.mp hw).trans_lt
    dsimp [ρ]
    linarith
  have hp := (hf.mono hc).hasFPowerSeriesOnBall (R := ⟨ρ, hρ.le⟩) hρ
  have hp' : HasFPowerSeriesOnBall f (cauchyPowerSeries f z ρ) z
      (ENNReal.ofReal ρ) := by
    convert hp using 1
    · rfl
    · exact ENNReal.ofReal_coe_nnreal (p := (⟨ρ, hρ.le⟩ : NNReal))
  exact ⟨ρ, hρ, Metric.ball_subset_closedBall.trans hc,
    (fun n => ι ((cauchyPowerSeries f z ρ).coeff n)),
    powerSeries_into_smooth D ι hρ hp'⟩

end DedekindZetaZeroFree.KPGlobalResidualConstruction.FiniteStageAnalytic

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.ResidualCoreAndUnitRotations
section






noncomputable section
open scoped NumberField Classical
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction
namespace ElementaryOutputs

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def rationalSplitting : RationalSplitting F ζ hζ where
  lift := QuotientGroup.lift (Subgroup.center (KubotaRankTwo.GL2 F))
    ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
      (KPAdelicCoverRestrictedProduct.rationalHom F ζ hζ)) (by
        simpa only [Matrix.GeneralLinearGroup.center_eq_range_scalar,
          KPRationalAdelicSplitting.rationalScalars] using
          KPRationalAdelicSplitting.rationalScalars_le_ker F ζ hζ)
  on_matrix := by intro g; rfl

end ElementaryOutputs
end DedekindZetaZeroFree.KPGlobalResidualConstruction

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.ArchimedeanBigCellBasePoint
section






noncomputable section
namespace DedekindZetaZeroFree.KPInterface.ResidueConstruction.Raw
open KPGlobalResidualConstruction
open scoped Topology

theorem archChart_base (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) :
    archChart F ζ hζ (archBase F) = 1 := by
  unfold archChart
  dsimp only
  suffices ht : (⟨_, _⟩ : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ) =
      (1 : RestrictedProduct (fun v => KPLocalCover.CubicGL2Raw F ζ hζ v)
        (fun v => (KPAdelicCoverRestrictedProduct.compact F ζ hζ v : Set _)) Filter.cofinite) by
    rw [ht, map_one, map_one]
  apply Subtype.ext
  funext v
  cases v <;> simp [archBase] <;> rfl

end DedekindZetaZeroFree.KPInterface.ResidueConstruction.Raw

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.TranslatedStandardPeriodNonvanishing
section








noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped NumberField Pointwise Classical
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPWildIndependentGenericity.NonzeroPeriod
open KPGlobalResidualConstruction

set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem actual_upper_root_continuous : Continuous (KPGlobalTorusFunctionData.N F ζ hζ) := by
  letI : ∀ v : KPHilbert.Place F, TopologicalSpace (KPLocalCover.CubicGL2Raw F ζ hζ v) :=
    KPAdelicCoverRestrictedProduct.localTopology F ζ hζ
  letI : TopologicalSpace (KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ) :=
    KPAdelicCoverRestrictedProduct.restrictedTopology F ζ hζ
  letI : IsTopologicalGroup (KPGlobalTorusFunctionData.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  have hcoord (v : KPHilbert.Place F) :
      Continuous (fun x : KPGlobalTorusFunctionData.Adeles F =>
        KPStandardLocalRootLifts.N F ζ hζ v
          (KPAdelicCoverRestrictedProduct.adeleEval F v x)) := by
    cases v with
    | inl w =>
      exact (KPStandardLocalRootLifts.complex_N_continuous F ζ hζ w).comp
        ((continuous_apply w).comp continuous_fst)
    | inr q =>
      exact (KPStandardLocalRootLifts.finite_N_continuous F ζ hζ q _
        (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).comp
        ((RestrictedProduct.continuous_eval q).comp continuous_snd)
  let U : Set (KPGlobalTorusFunctionData.Adeles F) :=
    {x | ∀ q, ¬ KPAdelicCoverRestrictedProduct.Bad F q →
      x.2 q ∈ q.adicCompletionIntegers F}
  have hU : IsOpen U :=
    (RestrictedProduct.isOpen_forall_imp_mem
      (fun q : HeightOneSpectrum (𝓞 F) => Valued.isOpen_valuationSubring
        (q.adicCompletion F))).preimage continuous_snd
  have h0 : (0 : KPGlobalTorusFunctionData.Adeles F) ∈ U := by
    intro q hq
    exact zero_mem _
  let S : Set (KPHilbert.Place F) :=
    {v | match v with | .inl _ => True | .inr q => ¬ KPAdelicCoverRestrictedProduct.Bad F q}
  have hS : Filter.cofinite ≤ Filter.principal S := by
    rw [Filter.le_principal_iff]
    change ∀ᶠ v in Filter.cofinite, v ∈ S
    rw [Filter.eventually_cofinite, ← Set.finite_preimage_inl_and_inr]
    exact ⟨Set.toFinite _, by simpa [S] using KPAdelicCoverRestrictedProduct.bad_finite F⟩
  have hmem (x : U) (v : KPHilbert.Place F) (hv : v ∈ S) :
      KPStandardLocalRootLifts.N F ζ hζ v
        (KPAdelicCoverRestrictedProduct.adeleEval F v x) ∈
          KPAdelicCoverRestrictedProduct.compact F ζ hζ v := by
    cases v with
    | inl w => exact Subgroup.mem_top _
    | inr q =>
      have hi (t : q.adicCompletion F) :
          t ∈ KPTameCompact.O F q ↔ t ∈ q.adicCompletionIntegers F := by
        letI : ValuativeRel (q.adicCompletion F) :=
          ClassFieldTheory.finitePlaceCompletionValuativeRel F q
        change (ValuativeRel.valuation (q.adicCompletion F)) t ≤ 1 ↔ Valued.v t ≤ 1
        rw [← Valuation.vle_one_iff]
        letI : Valued.v.Compatible := Valuation.Compatible.ofValuation
          (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ)))
        exact Valuation.vle_one_iff Valued.v
      have hx : x.val.2 q ∈ KPTameCompact.O F q := (hi _).mpr (x.property q hv)
      simp only [KPAdelicCoverRestrictedProduct.compact,
        KPAdelicCoverRestrictedProduct.finiteCompact, dif_neg hv]
      refine ⟨KPStandardLocalRootLifts.integralN F q ⟨_, hx⟩, ?_⟩
      exact (KPStandardLocalRootLifts.N_eq_compact F ζ hζ q
        (fun h3 => hv (Or.inr h3)) ⟨_, hx⟩).symm
  let f : U → RestrictedProduct (fun v => KPLocalCover.CubicGL2Raw F ζ hζ v)
      (fun v => (KPAdelicCoverRestrictedProduct.compact F ζ hζ v : Set _))
      (Filter.principal S) :=
    fun x => ⟨fun v => KPStandardLocalRootLifts.N F ζ hζ v
      (KPAdelicCoverRestrictedProduct.adeleEval F v x), hmem x⟩
  have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr
    (continuous_pi (fun v => (hcoord v).comp continuous_subtype_val))
  have hrt : ContinuousAt (KPGlobalTorusFunctionData.rootTuple F ζ hζ) 0 := by
    have hr : Continuous (U.domRestrict (KPGlobalTorusFunctionData.rootTuple F ζ hζ)) :=
      (RestrictedProduct.continuous_inclusion hS).comp hf
    exact (continuousOn_iff_continuous_restrict.mpr hr).continuousAt (hU.mem_nhds h0)
  have hN : Continuous (KPGlobalTorusFunctionData.N F ζ hζ) := by
    have hh : Continuous (KPGlobalTorusFunctionData.Nhom F ζ hζ) := by
      apply continuous_of_continuousAt_one
      exact QuotientGroup.continuous_mk.continuousAt.comp
        (QuotientGroup.continuous_mk.continuousAt.comp hrt)
    exact hh
  exact hN

end DedekindZetaZeroFree.KPWildIndependentGenericity.NonzeroPeriod

end

section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped NumberField Pointwise Classical
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPWildIndependentGenericity.NonzeroPeriod
open KPGlobalResidualConstruction

set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 theorem global_root_continuous : Continuous (KPGlobalTorusFunctionData.N F ζ hζ) := by
  letI : ∀ v : KPHilbert.Place F, TopologicalSpace (KPLocalCover.CubicGL2Raw F ζ hζ v) :=
    KPAdelicCoverRestrictedProduct.localTopology F ζ hζ
  letI : TopologicalSpace (KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ) :=
    KPAdelicCoverRestrictedProduct.restrictedTopology F ζ hζ
  letI : IsTopologicalGroup (KPGlobalTorusFunctionData.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  have hcoord (v : KPHilbert.Place F) :
      Continuous (fun x : KPGlobalTorusFunctionData.Adeles F =>
        KPStandardLocalRootLifts.N F ζ hζ v
          (KPAdelicCoverRestrictedProduct.adeleEval F v x)) := by
    cases v with
    | inl w =>
      exact (KPStandardLocalRootLifts.complex_N_continuous F ζ hζ w).comp
        ((continuous_apply w).comp continuous_fst)
    | inr q =>
      exact (KPStandardLocalRootLifts.finite_N_continuous F ζ hζ q _
        (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).comp
        ((RestrictedProduct.continuous_eval q).comp continuous_snd)
  let U : Set (KPGlobalTorusFunctionData.Adeles F) :=
    {x | ∀ q, ¬ KPAdelicCoverRestrictedProduct.Bad F q →
      x.2 q ∈ q.adicCompletionIntegers F}
  have hU : IsOpen U :=
    (RestrictedProduct.isOpen_forall_imp_mem
      (fun q : HeightOneSpectrum (𝓞 F) => Valued.isOpen_valuationSubring
        (q.adicCompletion F))).preimage continuous_snd
  have h0 : (0 : KPGlobalTorusFunctionData.Adeles F) ∈ U := by
    intro q hq
    exact zero_mem _
  let S : Set (KPHilbert.Place F) :=
    {v | match v with | .inl _ => True | .inr q => ¬ KPAdelicCoverRestrictedProduct.Bad F q}
  have hS : Filter.cofinite ≤ Filter.principal S := by
    rw [Filter.le_principal_iff]
    change ∀ᶠ v in Filter.cofinite, v ∈ S
    rw [Filter.eventually_cofinite, ← Set.finite_preimage_inl_and_inr]
    exact ⟨Set.toFinite _, by simpa [S] using KPAdelicCoverRestrictedProduct.bad_finite F⟩
  have hmem (x : U) (v : KPHilbert.Place F) (hv : v ∈ S) :
      KPStandardLocalRootLifts.N F ζ hζ v
        (KPAdelicCoverRestrictedProduct.adeleEval F v x) ∈
          KPAdelicCoverRestrictedProduct.compact F ζ hζ v := by
    cases v with
    | inl w => exact Subgroup.mem_top _
    | inr q =>
      have hi (t : q.adicCompletion F) :
          t ∈ KPTameCompact.O F q ↔ t ∈ q.adicCompletionIntegers F := by
        letI : ValuativeRel (q.adicCompletion F) :=
          ClassFieldTheory.finitePlaceCompletionValuativeRel F q
        change (ValuativeRel.valuation (q.adicCompletion F)) t ≤ 1 ↔ Valued.v t ≤ 1
        rw [← Valuation.vle_one_iff]
        letI : Valued.v.Compatible := Valuation.Compatible.ofValuation
          (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ)))
        exact Valuation.vle_one_iff Valued.v
      have hx : x.val.2 q ∈ KPTameCompact.O F q := (hi _).mpr (x.property q hv)
      simp only [KPAdelicCoverRestrictedProduct.compact,
        KPAdelicCoverRestrictedProduct.finiteCompact, dif_neg hv]
      refine ⟨KPStandardLocalRootLifts.integralN F q ⟨_, hx⟩, ?_⟩
      exact (KPStandardLocalRootLifts.N_eq_compact F ζ hζ q
        (fun h3 => hv (Or.inr h3)) ⟨_, hx⟩).symm
  let f : U → RestrictedProduct (fun v => KPLocalCover.CubicGL2Raw F ζ hζ v)
      (fun v => (KPAdelicCoverRestrictedProduct.compact F ζ hζ v : Set _))
      (Filter.principal S) :=
    fun x => ⟨fun v => KPStandardLocalRootLifts.N F ζ hζ v
      (KPAdelicCoverRestrictedProduct.adeleEval F v x), hmem x⟩
  have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr
    (continuous_pi (fun v => (hcoord v).comp continuous_subtype_val))
  have hrt : ContinuousAt (KPGlobalTorusFunctionData.rootTuple F ζ hζ) 0 := by
    have hr : Continuous (U.domRestrict (KPGlobalTorusFunctionData.rootTuple F ζ hζ)) :=
      (RestrictedProduct.continuous_inclusion hS).comp hf
    exact (continuousOn_iff_continuous_restrict.mpr hr).continuousAt (hU.mem_nhds h0)
  have hN : Continuous (KPGlobalTorusFunctionData.N F ζ hζ) := by
    have hh : Continuous (KPGlobalTorusFunctionData.Nhom F ζ hζ) := by
      apply continuous_of_continuousAt_one
      exact QuotientGroup.continuous_mk.continuousAt.comp
        (QuotientGroup.continuous_mk.continuousAt.comp hrt)
    exact hh
  exact hN

private theorem globalRoot_eq_pglN (x : KPGlobalTorusFunctionData.Adeles F) :
    KPGlobalTorusFunctionData.N F ζ hζ x = KPRationalAdelicSplitting.pglN F ζ hζ x := by
  rfl

 theorem globalRoot_rationalDiagonal_conjugation (t : Fˣ)
    (x : KPGlobalTorusFunctionData.Adeles F) :
    KPGlobalTorusFunctionData.N F ζ hζ x *
        KPGlobalTorusFunctionData.rationalDiagonalLift F ζ hζ t =
      KPGlobalTorusFunctionData.rationalDiagonalLift F ζ hζ t *
        KPGlobalTorusFunctionData.N F ζ hζ
          (algebraMap F (KPGlobalTorusFunctionData.Adeles F) (↑t⁻¹ : F) * x) := by
  let y : KPGlobalTorusFunctionData.Ideles F := Units.map
    (algebraMap F (KPGlobalTorusFunctionData.Adeles F)).toMonoidHom t
  have hy : KPGlobalTorusFunctionData.rationalDiagonalLift F ζ hζ t =
      KPRationalAdelicSplitting.pglA F ζ hζ y := by
    unfold KPRationalAdelicSplitting.pglA
    dsimp [y]
    rw [KPRationalAdelicSplitting.A_rational]
    rfl
  simp_rw [hy, globalRoot_eq_pglN]
  have h := KPRationalAdelicSplitting.quotient_upper_diagonal F ζ hζ x y
  convert h using 2
  congr 1
  rw [mul_comm]
  rfl

private theorem B_one_left (v : KPHilbert.Place F) (a : (KPHilbert.Completion F v)ˣ) :
    KPHilbert.B3 F ζ hζ v 1 a = 1 :=
  KubotaDefectSymbolAlgebra.one_left _ _ _ (KPHilbert.B3_laws F ζ hζ v).1 a
private theorem B_one_right (v : KPHilbert.Place F) (a : (KPHilbert.Completion F v)ˣ) :
    KPHilbert.B3 F ζ hζ v a 1 = 1 :=
  KubotaDefectSymbolAlgebra.one_right _ _ _ (KPHilbert.B3_laws F ζ hζ v).2.1 a
 theorem local_weyl_upper_swap (v : KPHilbert.Place F) (x : KPHilbert.Completion F v) :
    KPStandardLocalRootLifts.W F ζ hζ v * KPStandardLocalRootLifts.N F ζ hζ v x =
    KPStandardLocalRootLifts.LowerN F ζ hζ v x * KPStandardLocalRootLifts.W F ζ hζ v := by
  unfold KPStandardLocalRootLifts.W KPStandardLocalRootLifts.N KPStandardLocalRootLifts.LowerN
  change KPLocalCover.CubicGL2Raw.mk _ _ = KPLocalCover.CubicGL2Raw.mk _ _
  congr 1
  · apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KPStandardLocalRootLifts.weylSwap, KPStandardLocalRootLifts.lowerN,
        KubotaRankTwo.n, Matrix.mul_apply, KPLocalCover.sectionMap]
  · simp only [KPLocalCover.sectionMap_g, KPLocalCover.sectionMap_epsilon, one_mul]
    have hX : KubotaRankTwo.X (KPHilbert.Completion F v)
        (KPStandardLocalRootLifts.lowerN (KPHilbert.Completion F v) x *
          KPStandardLocalRootLifts.weylSwap (KPHilbert.Completion F v)) = 1 := by
      apply Units.ext
      simp [KubotaRankTwo.X, KubotaRankTwo.x, KPStandardLocalRootLifts.lowerN,
        KPStandardLocalRootLifts.weylSwap, Matrix.mul_apply]
    have hW : KubotaRankTwo.X (KPHilbert.Completion F v)
        (KPStandardLocalRootLifts.weylSwap (KPHilbert.Completion F v)) = 1 := by
      apply Units.ext
      simp [KubotaRankTwo.X, KubotaRankTwo.x, KPStandardLocalRootLifts.weylSwap]
    have hd : KubotaRankTwo.det (KPHilbert.Completion F v)
        (KPStandardLocalRootLifts.lowerN (KPHilbert.Completion F v) x) = 1 := by
      apply Units.ext
      simp [KubotaRankTwo.det, KPStandardLocalRootLifts.lowerN, Matrix.det_fin_two]
    simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau,
      hX, hW, hd, B_one_left, B_one_right]
theorem adelic_weyl_upper_swap (x : KPAdelicCoverRestrictedProduct.Adeles F) :
    KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ x =
    KPRationalAdelicSplitting.pglLowerN F ζ hζ x * KPRationalAdelicSplitting.pglW F ζ hζ := by
  have hh : KPRationalAdelicSplitting.W F ζ hζ * KPRationalAdelicSplitting.N F ζ hζ x =
      KPRationalAdelicSplitting.LowerN F ζ hζ x * KPRationalAdelicSplitting.W F ζ hζ := by
    change KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ _ *
        KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ _ =
      KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ _ *
        KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ _
    rw [← map_mul, ← map_mul]
    congr 1
    apply RestrictedProduct.ext
    intro v
    exact local_weyl_upper_swap F ζ hζ v _
  have hN : KPGlobalTorusFunctionData.N F ζ hζ x = KPRationalAdelicSplitting.pglN F ζ hζ x := by
    unfold KPGlobalTorusFunctionData.N KPRationalAdelicSplitting.pglN KPRationalAdelicSplitting.N
    congr 2
  rw [hN]
  exact congrArg (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ) hh

theorem adelic_lower_eq_weyl_upper (x : KPAdelicCoverRestrictedProduct.Adeles F) :
    KPRationalAdelicSplitting.pglLowerN F ζ hζ x =
      KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ x *
        (KPRationalAdelicSplitting.pglW F ζ hζ)⁻¹ := by
  rw [adelic_weyl_upper_swap, mul_inv_cancel_right]

theorem lower_invariance_of_upper (θ : KPGlobalTorusFunctionData.G F ζ hζ → ℂ)
    (hu : ∀ x g, θ (KPGlobalTorusFunctionData.N F ζ hζ x * g) = θ g)
    (hw : ∀ g, θ (KPRationalAdelicSplitting.pglW F ζ hζ * g) = θ g) :
    ∀ x g, θ (KPRationalAdelicSplitting.pglLowerN F ζ hζ x * g) = θ g := by
  have hwi : ∀ g, θ ((KPRationalAdelicSplitting.pglW F ζ hζ)⁻¹ * g) = θ g := by
    intro g
    simpa using (hw ((KPRationalAdelicSplitting.pglW F ζ hζ)⁻¹ * g)).symm
  intro x g
  rw [adelic_lower_eq_weyl_upper, mul_assoc, mul_assoc, hw, hu, hwi]

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
theorem actual_rational_diagonal_conjugation (t : Fˣ) (x : A F) :
    KPGlobalTorusFunctionData.N F ζ hζ x * KPGlobalTorusFunctionData.rationalDiagonalLift F ζ hζ t =
      KPGlobalTorusFunctionData.rationalDiagonalLift F ζ hζ t *
        KPGlobalTorusFunctionData.N F ζ hζ (algebraMap F (A F) (↑t⁻¹ : F) * x) := by
  have h := KPRationalAdelicSplitting.quotient_upper_diagonal F ζ hζ x
    (Units.map (algebraMap F (KPAdelicCoverRestrictedProduct.Adeles F)).toMonoidHom t)
  unfold KPRationalAdelicSplitting.pglA at h
  have he : KPRationalAdelicSplitting.A F ζ hζ
      (Units.map (algebraMap F (KPAdelicCoverRestrictedProduct.Adeles F)).toMonoidHom t) =
        KPAdelicCoverRestrictedProduct.rationalSection F ζ hζ (KubotaRankTwo.d F t 1) := by
    exact KPRationalAdelicSplitting.A_rational F ζ hζ t
  rw [he] at h
  change KPGlobalTorusFunctionData.N F ζ hζ x * KPGlobalTorusFunctionData.rationalDiagonalLift F ζ hζ t =
    KPGlobalTorusFunctionData.rationalDiagonalLift F ζ hζ t *
      KPGlobalTorusFunctionData.N F ζ hζ (x * (algebraMap F (A F) (↑t⁻¹ : F))) at h
  simpa only [mul_comm x] using h
theorem actual_arch_single_diagonal (w : InfinitePlace F) (y : ℂˣ) :
    KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (Function.update (fun _ => (1 : ℂ)) w (y : ℂ)) =
      KPRationalAdelicSplitting.pglA F ζ hζ
        (KPRationalAdelicSplitting.localIdele F (Sum.inl w)
          (Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toMonoidHom y)) := by
  unfold KPGlobalTorusFunctionData.archDiagonalLift KPRationalAdelicSplitting.pglA KPRationalAdelicSplitting.A
  congr 2
  apply RestrictedProduct.ext
  intro v
  cases v with
  | inl u =>
    by_cases hu : u = w
    · subst u
      simp [KPGlobalTorusFunctionData.archDiagonalTuple, KPRationalAdelicSplitting.ATuple,
        KPRationalAdelicSplitting.ACoordinates, KPRationalAdelicSplitting.localIdele,
        KPAdelicCoverRestrictedProduct.adeleEval, y.ne_zero]
      congr 1
      apply Units.ext
      change (InfinitePlace.Completion.ringEquivComplexOfIsComplex (KPHilbert.infinite_isComplex F ζ hζ w)).symm (y : ℂ) =
        Pi.mulSingle w ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (KPHilbert.infinite_isComplex F ζ hζ w)).symm (y : ℂ)) w
      simp
    · simp [KPGlobalTorusFunctionData.archDiagonalTuple, KPRationalAdelicSplitting.ATuple,
        KPRationalAdelicSplitting.ACoordinates, KPRationalAdelicSplitting.localIdele,
        KPAdelicCoverRestrictedProduct.adeleEval, hu]
      rw [← KPStandardLocalRootLifts.A_one F ζ hζ (Sum.inl u)]
      congr 1
      apply Units.ext
      change 1 = Pi.mulSingle w ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).symm (y : ℂ)) u
      simp [hu]
  | inr q =>
    simp [KPGlobalTorusFunctionData.archDiagonalTuple, KPRationalAdelicSplitting.ATuple,
      KPRationalAdelicSplitting.ACoordinates, KPRationalAdelicSplitting.localIdele,
      KPAdelicCoverRestrictedProduct.adeleEval]
    rw [← KPStandardLocalRootLifts.A_one F ζ hζ (Sum.inr q)]
    congr 1

theorem actual_arch_single_weyl_conjugation (w : InfinitePlace F) (y : ℂˣ) :
    KPRationalAdelicSplitting.pglW F ζ hζ *
      KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (Function.update (fun _ => (1 : ℂ)) w (y : ℂ)) =
    KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (Function.update (fun _ => (1 : ℂ)) w (y⁻¹ : ℂˣ)) *
      KPRationalAdelicSplitting.pglW F ζ hζ := by
  rw [actual_arch_single_diagonal, actual_arch_single_diagonal]
  have h := KPRationalAdelicSplitting.quotient_weyl_diagonal F ζ hζ
    (KPRationalAdelicSplitting.localIdele F (Sum.inl w)
      (Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toMonoidHom y))
  simpa only [KPRationalAdelicSplitting.localIdele, map_inv] using h

end DedekindZetaZeroFree.KPWildIndependentGenericity.NonzeroPeriod

end
end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.CompactKernelOrbitData
section









noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open scoped NumberField TensorProduct Classical
open NumberField IsDedekindDomain MeasureTheory
namespace DedekindZetaZeroFree.KPWildActualCompactKernel
open KPLocalExceptionalConstruction
  KPWildPartialPeriodFactorization KPGlobalResidualConstruction

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

instance rawImageAdd (U : Submodule ℂ (KPGlobalTorusFunctionData.G F ζ hζ → ℂ)) :
    AddCommGroup U := Submodule.addCommGroup U

end DedekindZetaZeroFree.KPWildActualCompactKernel

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.MeromorphicContinuationAndResidues
section







noncomputable section
open scoped Topology Classical NumberField
open MeasureTheory Filter
set_option backward.isDefEq.respectTransparency false

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualPeriodContinuation

variable {G₀ H J : Type*} [TopologicalSpace G₀] [AddCommGroup H] [Module ℂ H]
variable (D₀ : J → H →ₗ[ℂ] C(G₀, ℂ))

theorem powerSeries_uniform (z₀ : ℂ) (ρ : ℝ) (a : ℕ → H) (f : ℂ → H)
    (ha : KPGlobalEisensteinData.SmoothPowerSeriesOn D₀ z₀ ρ a f)
    (j : J) (g : G₀) (r : ℝ) (hr : 0 ≤ r) (hrρ : r < ρ) :
    TendstoUniformlyOn
      (fun M z => ∑ q ∈ Finset.range M, (z - z₀) ^ q * D₀ j (a q) g)
      (fun z => D₀ j (f z) g) atTop (Metric.closedBall z₀ r) := by
  let i : KPGlobalEisensteinData.DifferentialCompact G₀ J :=
    ⟨{g}, isCompact_singleton, j⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := ha i r hr hrρ ε hε
  filter_upwards [eventually_ge_atTop N] with M hM
  intro z hz
  have hbound : ‖D₀ j ((∑ q ∈ Finset.range M, (z - z₀) ^ q • a q) - f z) g‖ ≤
      KPGlobalEisensteinData.smoothSeminorm D₀ i
        ((∑ q ∈ Finset.range M, (z - z₀) ^ q • a q) - f z) :=
    (KPGlobalEisensteinData.derivativeRestriction D₀ i _).norm_coe_le_norm ⟨g, rfl⟩
  have h := lt_of_le_of_lt hbound (hN M hM z hz)
  simpa only [map_sub, map_sum, map_smul, ContinuousMap.sub_apply,
    ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    dist_eq_norm, norm_sub_rev] using h

theorem powerSeries_analytic (z₀ : ℂ) (ρ : ℝ) (a : ℕ → H) (f : ℂ → H)
    (ha : KPGlobalEisensteinData.SmoothPowerSeriesOn D₀ z₀ ρ a f)
    (j : J) (g : G₀) :
    AnalyticOnNhd ℂ (fun z => D₀ j (f z) g) (Metric.ball z₀ ρ) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  apply TendstoLocallyUniformlyOn.differentiableOn
    (F := fun M : ℕ => fun z : ℂ => ∑ q ∈ Finset.range M, (z - z₀) ^ q * D₀ j (a q) g)
    (φ := atTop) _ _ Metric.isOpen_ball
  · apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
    intro z hz
    obtain ⟨r, hzr, hrρ⟩ := exists_between (Metric.mem_ball.mp hz)
    have hr : 0 < r := lt_of_le_of_lt dist_nonneg hzr
    refine ⟨Metric.closedBall z₀ r, ?_,
      powerSeries_uniform D₀ z₀ ρ a f ha j g r hr.le hrρ⟩
    exact mem_of_superset (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hzr))
      Metric.ball_subset_closedBall
  · exact Eventually.of_forall (fun M => by
      fun_prop)

theorem holomorphic_analytic (f : ℂ → H) (O : Set ℂ)
    (hf : KPGlobalEisensteinData.SmoothHolomorphicOn D₀ f O) (j : J) (g : G₀) :
    AnalyticOnNhd ℂ (fun z => D₀ j (f z) g) O := by
  intro z hz
  obtain ⟨ρ, hρ, hb, a, ha⟩ := hf z hz
  exact powerSeries_analytic D₀ z ρ a f ha j g z (Metric.mem_ball_self hρ)

theorem meromorphic_scalar (f : ℂ → H) (O : Set ℂ)
    (hf : KPRankOneContinuation.SmoothMeromorphicOn D₀ f O) (j : J) (g : G₀) :
    MeromorphicOn (fun z => D₀ j (f z) g) O := by
  intro z₀ hz₀
  obtain ⟨ρ, m, a, cleared, hρ, hb, ha, hc⟩ := hf z₀ hz₀
  have han : AnalyticAt ℂ (fun z => D₀ j (cleared z) g) z₀ :=
    powerSeries_analytic D₀ z₀ ρ a cleared ha j g z₀ (Metric.mem_ball_self hρ)
  have hm : MeromorphicAt
      (fun z => (D₀ j (cleared z) g) / (z - z₀) ^ m) z₀ :=
    han.meromorphicAt.div ((MeromorphicAt.id z₀).sub (MeromorphicAt.const z₀ z₀) |>.pow m)
  apply hm.congr
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ hρ),
    self_mem_nhdsWithin] with z hz hne
  have hn : z ≠ z₀ := hne
  rw [hc z hz hn, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
  exact mul_div_cancel_left₀ _ (pow_ne_zero m (sub_ne_zero.mpr hn))

theorem meromorphic_identity_germ {f k : ℂ → ℂ} {O : Set ℂ}
    (hf : MeromorphicOn f O) (hk : MeromorphicOn k O)
    (hO : IsPreconnected O) {z₁ z₀ : ℂ} (hz₁ : z₁ ∈ O) (hz₀ : z₀ ∈ O)
    (hagree : f =ᶠ[𝓝[≠] z₁] k) : f =ᶠ[𝓝[≠] z₀] k := by
  have hsub : MeromorphicOn (fun z => f z - k z) O := fun z hz => (hf z hz).sub (hk z hz)
  have hzero : ∀ᶠ z in 𝓝[≠] z₁, f z - k z = 0 := hagree.mono (fun z hz => sub_eq_zero.mpr hz)
  have htop : meromorphicOrderAt (fun z => f z - k z) z₁ = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr hzero
  have hz : ∀ᶠ z in 𝓝[≠] z₀, f z - k z = 0 := meromorphicOrderAt_eq_top_iff.mp
    (hsub.meromorphicOrderAt_eq_top_of_isPreconnected hO hz₁ hz₀ htop)
  exact hz.mono (fun z hz => sub_eq_zero.mp hz)

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualPeriodContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.ResidualQuotientOrbitIntegral
section







noncomputable section
namespace DedekindZetaZeroFree.KPInterface.ResidueConstruction.Raw
open KPGlobalResidualConstruction MeasureTheory NumberField
open scoped Topology
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F]

def characterCircle (ψ : ContinuousAddChar (KPAdditiveQuotient F)) : C(Y F, Circle) :=
  ⟨fun x => ⟨ψ.toFun x, by simpa [Submonoid.unitSphere] using ψ.unitary x⟩,
    ψ.continuous_toFun.subtype_mk (fun x => by simpa [Submonoid.unitSphere] using ψ.unitary x)⟩

end DedekindZetaZeroFree.KPInterface.ResidueConstruction.Raw

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Analytic.SmoothSeries.ScalarMultiplication
section







section

noncomputable section
open scoped Classical Topology BigOperators
set_option backward.isDefEq.respectTransparency false

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.SmoothSeriesAlgebra

open KPGlobalEisensteinData

variable {G V J : Type*} [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
variable (D : J → V →ₗ[ℂ] C(G, ℂ))

theorem powerSeries_mono {z : ℂ} {r R : ℝ} {a : ℕ → V} {f : ℂ → V}
    (hf : SmoothPowerSeriesOn D z R a f) (hr : r ≤ R) :
    SmoothPowerSeriesOn D z r a f := by
  intro i t ht htr ε hε
  exact hf i t ht (htr.trans_le hr) ε hε

theorem powerSeries_add {z : ℂ} {r : ℝ} {a b : ℕ → V} {f g : ℂ → V}
    (hf : SmoothPowerSeriesOn D z r a f) (hg : SmoothPowerSeriesOn D z r b g) :
    SmoothPowerSeriesOn D z r (fun n => a n + b n) (fun s => f s + g s) := by
  intro i t ht htr ε hε
  obtain ⟨N, hN⟩ := hf i t ht htr (ε / 2) (by positivity)
  obtain ⟨L, hL⟩ := hg i t ht htr (ε / 2) (by positivity)
  refine ⟨max N L, ?_⟩
  intro M hM s hs
  have heq : (∑ n ∈ Finset.range M, (s-z)^n • (a n + b n)) - (f s + g s) =
      ((∑ n ∈ Finset.range M, (s-z)^n • a n) - f s) +
      ((∑ n ∈ Finset.range M, (s-z)^n • b n) - g s) := by
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  rw [heq]
  exact lt_of_le_of_lt (map_add_le_add (smoothSeminorm D i) _ _)
    (by linarith [hN M ((le_max_left N L).trans hM) s hs,
      hL M ((le_max_right N L).trans hM) s hs])

theorem holomorphic_add {O : Set ℂ} {f g : ℂ → V}
    (hf : SmoothHolomorphicOn D f O) (hg : SmoothHolomorphicOn D g O) :
    SmoothHolomorphicOn D (fun s => f s + g s) O := by
  intro z hz
  obtain ⟨r, hr, hO, a, ha⟩ := hf z hz
  obtain ⟨t, ht, _, b, hb⟩ := hg z hz
  refine ⟨min r t, lt_min hr ht,
    (Metric.ball_subset_ball (min_le_left r t)).trans hO,
    (fun n => a n + b n), ?_⟩
  exact powerSeries_add D (powerSeries_mono D ha (min_le_left r t))
    (powerSeries_mono D hb (min_le_right r t))

theorem holomorphic_sum {ι : Type*} (S : Finset ι) {O : Set ℂ}
    (hO : IsOpen O) (f : ι → ℂ → V) (hf : ∀ j ∈ S, SmoothHolomorphicOn D (f j) O) :
    SmoothHolomorphicOn D (fun s => ∑ j ∈ S, f j s) O := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, LinearMap.zero_apply] using
      (FiniteStageAnalytic.holomorphic_into_smooth D (0 : ℂ →ₗ[ℂ] V)
        hO (differentiableOn_const (0 : ℂ)))
  | @insert j S hj ih =>
    simpa only [Finset.sum_insert hj] using holomorphic_add D
      (hf j (Finset.mem_insert_self j S))
      (ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)))

theorem powerSeries_const_smul {z : ℂ} {r : ℝ} {a : ℕ → V} {f : ℂ → V}
    (c : ℂ) (hf : SmoothPowerSeriesOn D z r a f) :
    SmoothPowerSeriesOn D z r (fun n => c • a n) (fun s => c • f s) := by
  intro i t ht htr ε hε
  obtain ⟨N,hN⟩ := hf i t ht htr (ε / (‖c‖ + 1)) (by positivity)
  refine ⟨N, ?_⟩
  intro M hM s hs
  have heq : (∑ n ∈ Finset.range M, (s-z)^n • (c • a n)) - c • f s =
      c • ((∑ n ∈ Finset.range M, (s-z)^n • a n) - f s) := by
    simp only [smul_sub, Finset.smul_sum, smul_comm c]
  rw [heq, map_smul_eq_mul]
  have hb := (lt_div_iff₀ (by positivity : 0 < ‖c‖ + 1)).mp (hN M hM s hs)
  have hn : 0 ≤ (smoothSeminorm D i)
    ((∑ n ∈ Finset.range M, (s-z)^n • a n) - f s) := by positivity
  nlinarith

theorem holomorphic_const_smul {O : Set ℂ} {f : ℂ → V} (c : ℂ)
    (hf : SmoothHolomorphicOn D f O) : SmoothHolomorphicOn D (fun s => c • f s) O := by
  intro z hz
  obtain ⟨r,hr,hO,a,ha⟩ := hf z hz
  exact ⟨r,hr,hO,(fun n => c • a n),powerSeries_const_smul D c ha⟩

def addGerm {f g : ℂ → V} (hf : SimplePoleGerm D f) (hg : SimplePoleGerm D g) :
    SimplePoleGerm D (fun s => f s + g s) where
  radius := min hf.radius hg.radius
  radius_pos := lt_min hf.radius_pos hg.radius_pos
  cleared s := hf.cleared s + hg.cleared s
  holomorphic := by
    apply holomorphic_add D
    · intro z hz
      obtain ⟨r,hr,hO,a,ha⟩ := hf.holomorphic z
        ((Metric.ball_subset_ball (min_le_left hf.radius hg.radius)) hz)
      obtain ⟨t,ht,hB⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hz
      exact ⟨min r t,lt_min hr ht,
        (Metric.ball_subset_ball (min_le_right r t)).trans hB,a,
        powerSeries_mono D ha (min_le_left r t)⟩
    · intro z hz
      obtain ⟨r,hr,hO,a,ha⟩ := hg.holomorphic z
        ((Metric.ball_subset_ball (min_le_right hf.radius hg.radius)) hz)
      obtain ⟨t,ht,hB⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hz
      exact ⟨min r t,lt_min hr ht,
        (Metric.ball_subset_ball (min_le_right r t)).trans hB,a,
        powerSeries_mono D ha (min_le_left r t)⟩
  clears s hs hne := by
    rw [hf.clears s ((Metric.ball_subset_ball (min_le_left hf.radius hg.radius)) hs) hne,
      hg.clears s ((Metric.ball_subset_ball (min_le_right hf.radius hg.radius)) hs) hne,
      smul_add]

@[simp] theorem addGerm_residue {f g : ℂ → V}
    (hf : SimplePoleGerm D f) (hg : SimplePoleGerm D g) :
    residue (addGerm D hf hg) = residue hf + residue hg := rfl

def constSmulGerm {f : ℂ → V} (c : ℂ) (hf : SimplePoleGerm D f) :
    SimplePoleGerm D (fun s => c • f s) where
  radius := hf.radius
  radius_pos := hf.radius_pos
  cleared s := c • hf.cleared s
  holomorphic := holomorphic_const_smul D c hf.holomorphic
  clears s hs hn := by rw [hf.clears s hs hn, smul_comm]

@[simp] theorem constSmulGerm_residue {f : ℂ → V}
    (c : ℂ) (hf : SimplePoleGerm D f) :
    residue (constSmulGerm D c hf) = c • residue hf := rfl

end DedekindZetaZeroFree.KPGlobalResidualConstruction.SmoothSeriesAlgebra

end

end

section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical Topology BigOperators NNReal
open Filter
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.AnalyticScalarMultiplication
open KPGlobalEisensteinData

variable {G V J : Type*} [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
variable (D : J → V →ₗ[ℂ] C(G, ℂ))

 def compactJet (i : DifferentialCompact G J) : V →ₗ[ℂ] C(i.compact, ℂ) where
  toFun v := (D i.operator v).restrict i.compact
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

 theorem compactJet_series (i : DifferentialCompact G J)
    {z : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {a : ℕ → V} {f : ℂ → V}
    (hf : SmoothPowerSeriesOn D z ρ a f) :
    letI : CompactSpace i.compact := isCompact_iff_compactSpace.mp i.isCompact
    HasFPowerSeriesOnBall (fun s => compactJet D i (f s))
      (fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (compactJet D i (a n)))
      z (ENNReal.ofReal ρ) := by
  letI : CompactSpace i.compact := isCompact_iff_compactSpace.mp i.isCompact
  let T := compactJet D i
  let p : FormalMultilinearSeries ℂ ℂ C(i.compact, ℂ) :=
    fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (T (a n))
  have hlim (x : ℂ) (hx : ‖x‖ < ρ) :
      Tendsto (fun M => p.partialSum M x) atTop (𝓝 (T (f (z+x)))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩ := hf i ‖x‖ (norm_nonneg _) hx ε hε
    refine ⟨N, fun M hM => ?_⟩
    have hz : z+x ∈ Metric.closedBall z ‖x‖ := by simp [Metric.mem_closedBall, dist_eq_norm]
    have hn := hN M hM (z+x) hz
    have hn' : ‖T ((∑ n ∈ Finset.range M, x^n • a n) - f (z+x))‖ < ε := by
      convert hn using 1 <;> simp [T, compactJet, smoothSeminorm, derivativeRestriction]
    simpa [map_sub, map_sum, map_smul, p, FormalMultilinearSeries.partialSum,
      dist_eq_norm] using hn'
  have hr : ENNReal.ofReal ρ ≤ p.radius := by
    apply ENNReal.le_of_forall_pos_nnreal_lt
    intro r hr hrρ
    have hrρ' : (r : ℝ) < ρ := by simpa only [ENNReal.coe_lt_ofReal] using hrρ
    have ht := hlim (r : ℂ) (by simpa using hrρ')
    have hd := (ht.comp (tendsto_add_atTop_nat 1)).sub ht
    have hn : Tendsto (fun n => (r : ℂ)^n • T (a n)) atTop (𝓝 0) := by
      simpa [p, FormalMultilinearSeries.partialSum, Finset.sum_range_succ] using hd
    have hb : Tendsto (fun n => ‖p n‖ * (r : ℝ)^n) atTop (𝓝 0) := by
      simpa [p, norm_smul, Complex.norm_real, abs_of_nonneg r.coe_nonneg, mul_comm]
        using hn.norm
    exact p.le_radius_of_tendsto hb
  refine ⟨hr, ENNReal.ofReal_pos.mpr hρ, ?_⟩
  intro x hx
  have hx' : ‖x‖ < ρ := by simpa [Metric.eball_ofReal, Metric.mem_ball, dist_eq_norm] using hx
  have hs : Summable (fun n => p n (fun _ => x)) := p.summable (hx.trans_le hr)
  apply hs.hasSum_iff_tendsto_nat.mpr
  exact hlim x hx'

def coefficientConvolution {W : Type*} [AddCommGroup W] [Module ℂ W]
    (b : ℕ → ℂ) (a : ℕ → W) (n : ℕ) : W :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, b ij.1 • a ij.2

private theorem ring_product_series {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {z : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {p q : FormalMultilinearSeries ℂ ℂ R} {f g : ℂ → R}
    (hf : HasFPowerSeriesOnBall f p z (ENNReal.ofReal ρ))
    (hg : HasFPowerSeriesOnBall g q z (ENNReal.ofReal ρ)) :
    HasFPowerSeriesOnBall (fun s => f s * g s)
      (fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n)
        (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, p.coeff ij.1 * q.coeff ij.2))
      z (ENNReal.ofReal ρ) := by
  let c : ℕ → R := fun n => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, p.coeff ij.1 * q.coeff ij.2
  let P : FormalMultilinearSeries ℂ ℂ R :=
    fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (c n)
  have heq (x : ℂ) (n : ℕ) : x^n • c n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        (x^ij.1 • p.coeff ij.1) * (x^ij.2 • q.coeff ij.2) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [smul_mul_smul_comm, ← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hij]
  have hnorm (r : ℝ≥0) (hr : (r : ENNReal) < ENNReal.ofReal ρ) :
      Summable (fun n => ‖c n‖ * (r : ℝ)^n) := by
    have hp := p.summable_norm_apply (x := (r : ℂ)) (by
      simpa [Metric.mem_eball, edist_dist, dist_eq_norm,
        Complex.norm_real, abs_of_nonneg r.coe_nonneg, ENNReal.ofReal_coe_nnreal] using hr.trans_le hf.r_le)
    have hq := q.summable_norm_apply (x := (r : ℂ)) (by
      simpa [Metric.mem_eball, edist_dist, dist_eq_norm,
        Complex.norm_real, abs_of_nonneg r.coe_nonneg, ENNReal.ofReal_coe_nnreal] using hr.trans_le hg.r_le)
    have h := summable_norm_sum_mul_antidiagonal_of_summable_norm hp hq
    simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, ← heq,
      norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg r.coe_nonneg, mul_comm] using h
  refine ⟨?_, ENNReal.ofReal_pos.mpr hρ, ?_⟩
  · apply ENNReal.le_of_forall_pos_nnreal_lt
    intro r hr hrρ
    apply P.le_radius_of_summable
    simpa only [P, ContinuousMultilinearMap.norm_mkPiRing] using hnorm r hrρ
  · intro x hx
    have hp := p.summable_norm_apply (hx.trans_le hf.r_le)
    have hq := q.summable_norm_apply (hx.trans_le hg.r_le)
    have h := summable_norm_sum_mul_antidiagonal_of_summable_norm hp hq
    have hs := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hp hq
    rw [(hf.hasSum hx).tsum_eq, (hg.hasSum hx).tsum_eq] at hs
    have hh := h.of_norm.hasSum
    rw [← hs] at hh
    simpa only [P, c, ContinuousMultilinearMap.mkPiRing_apply,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      FormalMultilinearSeries.apply_eq_pow_smul_coeff, ← heq] using hh

theorem powerSeries_smul {z : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {p : FormalMultilinearSeries ℂ ℂ ℂ} {b : ℂ → ℂ}
    (hb : HasFPowerSeriesOnBall b p z (ENNReal.ofReal ρ))
    {a : ℕ → V} {f : ℂ → V} (hf : SmoothPowerSeriesOn D z ρ a f) :
    SmoothPowerSeriesOn D z ρ (coefficientConvolution p.coeff a) (fun s => b s • f s) := by
  intro i r hr hrρ ε hε
  letI : CompactSpace i.compact := isCompact_iff_compactSpace.mp i.isCompact
  let T := compactJet D i
  let S : ℂ →L[ℂ] C(i.compact, ℂ) :=
    (LinearMap.toSpanSingleton ℂ C(i.compact, ℂ) 1).toContinuousLinearMap
  have hS (x : ℂ) : S x = ContinuousMap.const i.compact x := by
    ext; simp [S]
  have hscalar := S.comp_hasFPowerSeriesOnBall hb
  have hvector := compactJet_series D i hρ hf
  have hprod := ring_product_series hρ hscalar hvector
  let R : NNReal := ⟨(r+ρ)/2, by positivity⟩
  have hR : (R : ENNReal) < ENNReal.ofReal ρ := by
    rw [ENNReal.coe_lt_ofReal]
    change (r+ρ)/2 < ρ
    linarith
  have hlim := hprod.tendstoUniformlyOn' hR
  rw [Metric.tendstoUniformlyOn_iff] at hlim
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim ε hε)
  refine ⟨N, fun M hM s hs => ?_⟩
  have hsR : s ∈ Metric.ball z (R : ℝ) := by
    apply Metric.mem_ball.mpr
    apply (Metric.mem_closedBall.mp hs).trans_lt
    change r < (r+ρ)/2
    linarith
  have hn := hN M hM s hsR
  have hc (n : ℕ) :
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        (S.compFormalMultilinearSeries p).coeff ij.1 *
          FormalMultilinearSeries.coeff
            (fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (T (a n))) ij.2) =
      T (coefficientConvolution p.coeff a n) := by
    have hpc (k : ℕ) : (S.compFormalMultilinearSeries p).coeff k = S (p.coeff k) := rfl
    have hac (k : ℕ) : FormalMultilinearSeries.coeff
        (fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (T (a n))) k = T (a k) := by
      simp only [FormalMultilinearSeries.coeff, ContinuousMultilinearMap.mkPiRing_apply,
        Pi.one_apply, Finset.prod_const_one, one_smul]
    unfold coefficientConvolution
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [hpc, hac, map_smul, hS]
    ext x
    rfl
  have heq : (∑ q ∈ Finset.range M, (s-z)^q • T (coefficientConvolution p.coeff a q)) -
      (S (b s) * T (f s)) =
      T ((∑ q ∈ Finset.range M, (s-z)^q • coefficientConvolution p.coeff a q) - b s • f s) := by
    simp only [map_sub, map_sum, map_smul]
    congr 1
    rw [hS]
    ext x
    rfl
  have hn' : ‖T ((∑ q ∈ Finset.range M, (s-z)^q • coefficientConvolution p.coeff a q) -
      b s • f s)‖ < ε := by
    have hn'' : ‖(∑ q ∈ Finset.range M, (s-z)^q • T (coefficientConvolution p.coeff a q)) -
        S (b s) * T (f s)‖ < ε := by
      change dist (S (b s) * T (f s))
        (FormalMultilinearSeries.partialSum (fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n)
          (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
            (S.compFormalMultilinearSeries p).coeff ij.1 *
            FormalMultilinearSeries.coeff
              (fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (T (a n))) ij.2))
          M (s-z)) < ε at hn
      simpa only [FormalMultilinearSeries.partialSum, ContinuousMultilinearMap.mkPiRing_apply,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, hc,
        dist_eq_norm, norm_sub_rev] using hn
    rw [heq] at hn''
    exact hn''
  exact hn'

theorem holomorphic_smul {O : Set ℂ} (hO : IsOpen O) {b : ℂ → ℂ} {f : ℂ → V}
    (hb : AnalyticOnNhd ℂ b O) (hf : SmoothHolomorphicOn D f O) :
    SmoothHolomorphicOn D (fun s => b s • f s) O := by
  intro z hz
  obtain ⟨r,hr,hball,a,ha⟩ := hf z hz
  obtain ⟨t,ht,htO⟩ := Metric.isOpen_iff.mp hO z hz
  let ρ : ℝ := min r t / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρr : ρ ≤ r := by dsimp [ρ]; linarith [min_le_left r t]
  have hρt : ρ < t := by dsimp [ρ]; linarith [min_le_right r t]
  have hclosed : Metric.closedBall z ρ ⊆ O := by
    intro s hs
    exact htO (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hs).trans_lt hρt))
  have hp := (hb.differentiableOn.mono hclosed).hasFPowerSeriesOnBall
    (R := ⟨ρ,hρ.le⟩) hρ
  have hp' : HasFPowerSeriesOnBall b (cauchyPowerSeries b z ρ) z (ENNReal.ofReal ρ) := by
    convert hp using 1
    · rfl
    · exact ENNReal.ofReal_coe_nnreal (p := (⟨ρ,hρ.le⟩ : NNReal))
  exact ⟨ρ,hρ,(Metric.ball_subset_ball hρr).trans hball,
    coefficientConvolution (cauchyPowerSeries b z ρ).coeff a,
    powerSeries_smul D hρ hp' (SmoothSeriesAlgebra.powerSeries_mono D ha hρr)⟩

def smulGerm {b : ℂ → ℂ} {f : ℂ → V} (germ : SimplePoleGerm D f)
    (hb : AnalyticOnNhd ℂ b (Metric.ball 0 germ.radius)) :
    SimplePoleGerm D (fun s => b s • f s) where
  radius := germ.radius
  radius_pos := germ.radius_pos
  cleared s := b s • germ.cleared s
  holomorphic := holomorphic_smul D Metric.isOpen_ball hb germ.holomorphic
  clears s hs hn := by rw [germ.clears s hs hn, smul_comm]

@[simp] theorem smulGerm_residue {b : ℂ → ℂ} {f : ℂ → V}
    (germ : SimplePoleGerm D f) (hb : AnalyticOnNhd ℂ b (Metric.ball 0 germ.radius)) :
    residue (smulGerm D germ hb) = b 0 • residue germ := rfl

end DedekindZetaZeroFree.KPGlobalResidualConstruction.AnalyticScalarMultiplication

end

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Complex.CompactMeromorphicFamilies
section






noncomputable section
open scoped Topology
open Filter

namespace DedekindZetaZeroFree.CompactPeriodAnalyticity.UpperPeriodContinuation

theorem compact_family_holomorphic {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (O : Set ℂ) (hO : IsOpen O) (j : ℂ → C(X, ℂ))
    (hc : ContinuousOn (fun p : ℂ × X => j p.1 p.2) (O ×ˢ Set.univ))
    (hd : ∀ x : X, DifferentiableOn ℂ (fun z => j z x) O) :
    DifferentiableOn ℂ j O := by
  have hj : ContinuousOn j O := by
    apply continuousOn_iff_continuous_restrict.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    let a : O × X → ℂ × X := fun p => (p.1.val,p.2)
    have ha : Continuous a := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact hc.comp_continuous ha (fun p => ⟨p.1.property, Set.mem_univ _⟩)
  intro s hs
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hs)
  let R := r/2
  have hR : 0 < R := by dsimp [R]; positivity
  have hclosed : Metric.closedBall s R ⊆ O :=
    (Metric.closedBall_subset_ball (by dsimp [R]; linarith)).trans hrO
  have hcircle : CircleIntegrable j s R :=
    (hj.mono (Metric.sphere_subset_closedBall.trans hclosed)).circleIntegrable hR.le
  let g : ℂ → C(X,ℂ) := fun w => (2 * Real.pi * Complex.I : ℂ)⁻¹ •
    circleIntegral (fun z => (z-w)⁻¹ • j z) s R
  have heq : Set.EqOn g j (Metric.ball s R) := by
    intro w hw
    ext x
    let L : C(X,ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ x
    have hw' : w ∉ Metric.sphere s |R| := by
      rw [abs_of_pos hR]
      intro hh
      exact (ne_of_lt (Metric.mem_ball.mp hw)) hh
    have hi := hcircle.sub_zpow_smul (-1) hw'
    have hL : L (circleIntegral (fun z => (z-w)⁻¹ • j z) s R) =
        circleIntegral (fun z => (z-w)⁻¹ • j z x) s R := by
      rw [circleIntegral, circleIntegral, ← L.intervalIntegral_comp_comm (by simpa using hi.out)]
      simp only [map_smul]
      rfl
    change L ((2 * Real.pi * Complex.I : ℂ)⁻¹ • _) = _
    rw [map_smul, hL]
    exact (((hd x).mono hclosed).mono Metric.closure_ball_subset_closedBall).diffContOnCl
      |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw
  have hg : DifferentiableAt ℂ g s := by
    change DifferentiableAt ℂ (fun w => (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      circleIntegral (fun z => (z-w)⁻¹ • j z) s R) s
    exact ((Complex.hasDerivAt_circleIntegral_sub_inv_smul (w := s) hcircle (by
      simpa [abs_of_pos hR] using (ne_of_gt hR).symm)).const_smul
        (2 * Real.pi * Complex.I : ℂ)⁻¹).differentiableAt
  have he : g =ᶠ[𝓝 s] j :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds s hR) (fun w hw => heq hw)
  exact (hg.congr_of_eventuallyEq he.symm).differentiableWithinAt

theorem meromorphicOn_observation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →L[ℂ] ℂ) (j : ℂ → E) (O : Set ℂ) (hj : MeromorphicOn j O) :
    MeromorphicOn (fun s => L (j s)) O := by
  intro z hz
  obtain ⟨n, hn⟩ := hj z hz
  refine ⟨n, ?_⟩
  have ha := (L.analyticAt _).comp hn
  simpa only [Function.comp_def, map_smul] using ha

theorem chamber_identity_germ {e f : ℂ → ℂ} {O : Set ℂ}
    (he : MeromorphicOn e O) (hf : MeromorphicOn f O)
    (hO : IsPreconnected O) (hch : {s : ℂ | (1 / 3 : ℝ) < s.re} ⊆ O)
    (hpin : ∀ s : ℂ, (1 / 3 : ℝ) < s.re → e s = f s)
    (z : ℂ) (hz : z ∈ O) : e =ᶠ[𝓝[≠] z] f := by
  have hopen : IsOpen {s : ℂ | (1 / 3 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h1 : (1 : ℂ) ∈ {s : ℂ | (1 / 3 : ℝ) < s.re} := by norm_num
  have ht : meromorphicOrderAt (fun s => e s - f s) 1 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h1)] with s hs
    exact sub_eq_zero.mpr (hpin s hs)
  have ht' := (he.sub hf).meromorphicOrderAt_eq_top_of_isPreconnected hO (hch h1) hz ht
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp ht'] with s hs
  exact sub_eq_zero.mp hs

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

theorem compact_meromorphic_germ_of_evaluation_germs
    {J K : ℂ → C(X, ℂ)} {z : ℂ}
    (hJ : MeromorphicAt J z) (hK : MeromorphicAt K z)
    (he : ∀ x, (fun s => J s x) =ᶠ[𝓝[≠] z] (fun s => K s x)) :
    J =ᶠ[𝓝[≠] z] K := by
  obtain ⟨n, hn⟩ := hJ.sub hK
  let A : ℂ → C(X, ℂ) := fun s => (s-z)^n • (J s - K s)
  have ha : AnalyticAt ℂ A z := hn
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp ha.eventually_analyticAt
  have hA : AnalyticOnNhd ℂ A (Metric.ball z r) := fun s hs => hb hs
  have hz : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  have hzA : Set.EqOn A (fun _ => 0) (Metric.ball z r) := by
    intro s hs
    ext x
    have hx : AnalyticOnNhd ℂ (fun t => A t x) (Metric.ball z r) := by
      intro t ht
      exact ((ContinuousMap.evalCLM ℂ x).analyticAt _).comp (hA t ht)
    have hxe : (fun t => A t x) =ᶠ[𝓝[≠] z] (fun _ => 0) := by
      filter_upwards [he x] with t ht
      simp [A, ht]
    have hxe' : (fun t => A t x) =ᶠ[𝓝 z] (fun _ => 0) :=
      ((hx z hz).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
        continuousAt_const).mp hxe
    exact hx.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball z r).isPreconnected hz hxe' hs
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z hr),
    self_mem_nhdsWithin] with s hs hsz
  have hsne : s-z ≠ 0 := sub_ne_zero.mpr hsz
  have hzero : (s-z)^n • (J s-K s) = 0 := hzA hs
  have hdiff : J s-K s = 0 := (smul_eq_zero.mp hzero).resolve_left (pow_ne_zero n hsne)
  exact sub_eq_zero.mp hdiff

end DedekindZetaZeroFree.CompactPeriodAnalyticity.UpperPeriodContinuation

namespace DedekindZetaZeroFree.ResidueContinuity

theorem normalized_division_eq_chamber
    {Ω V : Set ℂ} (hΩ : IsPreconnected Ω) (hVΩ : V ⊆ Ω) (hV : IsOpen V)
    (q N A : ℂ → ℂ) (hq : AnalyticOnNhd ℂ q Ω) (hq0 : q 0 = 1)
    (h0Ω : (0 : ℂ) ∈ Ω) (hN : MeromorphicOn N Ω) (hA : AnalyticOnNhd ℂ A V)
    (hpin : ∀ s ∈ V, N s = q s * A s) :
    Set.EqOn (toMeromorphicNFOn (fun s => N s / q s) Ω) A V := by
  have hqne : ∀ᶠ s in codiscreteWithin Ω, q s ≠ 0 := by
    rcases hq.eqOn_zero_or_eventually_ne_zero_of_preconnected hΩ with hz | hn
    · have h := hz h0Ω
      simp only [hq0, Pi.zero_apply] at h
      exact (one_ne_zero h).elim
    · exact hn
  have hm : MeromorphicOn (fun s => N s / q s) Ω := hN.div hq.meromorphicOn
  intro z hz
  have he : (fun s => N s / q s) =ᶠ[𝓝[≠] z] A := by
    have hn := eventually_codiscreteWithin_iff_forall_eventually_nhdsNE.mp hqne z (hVΩ hz)
    filter_upwards [hn, nhdsWithin_le_nhds (hV.mem_nhds hz)] with s hs hv
    rw [hpin s hv, mul_div_cancel_left₀ _ (hs (hVΩ hv))]
  have hnf := meromorphicNFOn_toMeromorphicNFOn (fun s => N s / q s) Ω (hVΩ hz)
  have heNF := (hm.toMeromorphicNFOn_eq_self_on_nhdsNE (hVΩ hz)).trans he
  exact ((hnf.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (hA z hz).meromorphicNFAt).mp heNF).eq_of_nhds

end DedekindZetaZeroFree.ResidueContinuity

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualPeriodContinuation

variable {G₀ H J : Type*} [TopologicalSpace G₀] [AddCommGroup H] [Module ℂ H]
variable (D₀ : J → H →ₗ[ℂ] C(G₀, ℂ))

theorem powerSeries_compact_analytic (z₀ : ℂ) (ρ : ℝ) (a : ℕ → H) (f : ℂ → H)
    (ha : KPGlobalEisensteinData.SmoothPowerSeriesOn D₀ z₀ ρ a f)
    (i : KPGlobalEisensteinData.DifferentialCompact G₀ J) :
    AnalyticOnNhd ℂ (fun z => KPGlobalEisensteinData.derivativeRestriction D₀ i (f z))
      (Metric.ball z₀ ρ) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  apply TendstoLocallyUniformlyOn.differentiableOn
    (F := fun M : ℕ => fun z : ℂ => ∑ q ∈ Finset.range M,
      (z - z₀) ^ q • KPGlobalEisensteinData.derivativeRestriction D₀ i (a q))
    (φ := atTop) _ _ Metric.isOpen_ball
  · apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
    intro z hz
    obtain ⟨r, hzr, hrρ⟩ := exists_between (Metric.mem_ball.mp hz)
    have hr : 0 < r := lt_of_le_of_lt dist_nonneg hzr
    refine ⟨Metric.closedBall z₀ r, ?_, ?_⟩
    · exact mem_of_superset (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hzr))
        Metric.ball_subset_closedBall
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := ha i r hr.le hrρ ε hε
      filter_upwards [eventually_ge_atTop N] with M hM
      intro w hw
      have h := hN M hM w hw
      change ‖KPGlobalEisensteinData.derivativeRestriction D₀ i
        ((∑ q ∈ Finset.range M, (w - z₀) ^ q • a q) - f w)‖ < ε at h
      simpa only [map_sub, map_sum, map_smul, dist_eq_norm, norm_sub_rev] using h
  · exact Eventually.of_forall (fun M => by
      fun_prop)

theorem meromorphic_compact (f : ℂ → H) (O : Set ℂ)
    (hf : KPRankOneContinuation.SmoothMeromorphicOn D₀ f O)
    (i : KPGlobalEisensteinData.DifferentialCompact G₀ J) :
    MeromorphicOn (fun z => KPGlobalEisensteinData.derivativeRestriction D₀ i (f z)) O := by
  intro z₀ hz₀
  obtain ⟨ρ, m, a, cleared, hρ, hb, ha, hc⟩ := hf z₀ hz₀
  have han : AnalyticAt ℂ
      (fun z => KPGlobalEisensteinData.derivativeRestriction D₀ i (cleared z)) z₀ :=
    powerSeries_compact_analytic D₀ z₀ ρ a cleared ha i z₀ (Metric.mem_ball_self hρ)
  have hm : MeromorphicAt
      (fun z => ((z - z₀) ^ m)⁻¹ •
        KPGlobalEisensteinData.derivativeRestriction D₀ i (cleared z)) z₀ :=
    ((((MeromorphicAt.id z₀).sub (MeromorphicAt.const z₀ z₀)).pow m).inv).smul
      han.meromorphicAt
  apply hm.congr
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ hρ),
    self_mem_nhdsWithin] with z hz hne
  have hn : z ≠ z₀ := hne
  rw [hc z hz hn, map_smul, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero m (sub_ne_zero.mpr hn)), one_smul]

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualPeriodContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.FiniteLevelActionsAndDensity
section






section

noncomputable section
open NumberField
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualFiniteTranslationEstimates

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem archChart_commutes_finite (x : ArchCoordinates F)
    (a : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    Commute (archChart F ζ hζ x) a.val := by
  obtain ⟨b, hb, he⟩ := a.property
  let t : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ :=
    ⟨fun v => match v with
      | Sum.inr _ => 1
      | Sum.inl w =>
        let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)
        KPStandardLocalRootLifts.N F ζ hζ (Sum.inl w) (e.symm (x w 0)) *
        KPStandardLocalRootLifts.A F ζ hζ (Sum.inl w)
          (if h : x w 1 = 0 then 1 else Units.mk0 (e.symm (x w 1))
            (by exact fun h0 => h (by simpa using congrArg e h0))) *
        KPStandardLocalRootLifts.LowerN F ζ hζ (Sum.inl w) (e.symm (x w 2)), by
      apply Filter.Eventually.of_forall
      intro v
      cases v with
      | inl w => exact Subgroup.mem_top _
      | inr q => exact Subgroup.one_mem _⟩
  have hc : Commute t b := by
    show t * b = b * t
    apply RestrictedProduct.ext
    intro v
    cases v with
    | inl w =>
      have hw : b (Sum.inl w) = 1 := (Subgroup.mem_iInf.mp hb) w
      simp [hw]
    | inr q =>
      change 1 * b (Sum.inr q) = b (Sum.inr q) * 1
      simp
  have hm := hc.map ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ))
  convert hm using 1 <;> simp only [MonoidHom.comp_apply, he, archChart, t]

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualFiniteTranslationEstimates

end

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.FiniteTranslationRegularity
section







noncomputable section
open scoped NumberField Classical
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.RawFiniteCompact
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 theorem smooth_translate (a : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (f : Functions F ζ hζ) (hf : Smooth F ζ hζ f) :
    Smooth F ζ hζ (rightAction F ζ hζ a.val f) := by
  letI : IsTopologicalGroup (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  obtain ⟨hfc, hfs, U, hU⟩ := hf
  let e : KPGlobalTorusFunctionData.finitePart F ζ hζ →*
      KPGlobalTorusFunctionData.finitePart F ζ hζ := (MulAut.conj a⁻¹).toMonoidHom
  have he : Continuous e := IsTopologicalGroup.continuous_conj a⁻¹
  let V : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ :=
    ⟨U.toOpenSubgroup ⊓ U.toOpenSubgroup.comap e he,
      U.isCompact.inter_right (U.toOpenSubgroup.comap e he).isClosed⟩
  refine ⟨hfc.comp (continuous_id.mul continuous_const), ?_, V, ?_⟩
  · intro g
    have hs := hfs (g * a.val)
    convert hs using 1
    funext x
    change f (g * archChart F ζ hζ x * a.val) = f (g * a.val * archChart F ζ hζ x)
    rw [mul_assoc, (ActualFiniteTranslationEstimates.archChart_commutes_finite F ζ hζ x a).eq,
      ← mul_assoc]
  · intro g u hu
    obtain ⟨b, hb, rfl⟩ := hu
    have hb' : e b ∈ U.toOpenSubgroup := hb.2
    have hb'' : a⁻¹ * b * a ∈ U.toOpenSubgroup := by
      change a⁻¹ * b * (a⁻¹)⁻¹ ∈ U.toOpenSubgroup at hb'
      simpa only [inv_inv] using hb'
    have hbU : (a⁻¹ * b * a).val ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U :=
      ⟨a⁻¹ * b * a, hb'', rfl⟩
    have h := hU (g * a.val) _ hbU
    change f (g * b.val * a.val) = f (g * a.val)
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, mul_inv_cancel_left] using h

end DedekindZetaZeroFree.KPGlobalResidualConstruction.RawFiniteCompact

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.FiniteEulerExpansion
section






namespace DedekindZetaZeroFree.LargeSieve.IdealEuler

open scoped Classical

universe u

private lemma finsupp_pow_single {P : Type u} (w : (P →₀ ℕ) → ℂ)
    (hzero : w 0 = 1) (hadd : ∀ e d, w (e + d) = w e * w d) (p : P) (n : ℕ) :
    w (Finsupp.single p n) = w (Finsupp.single p 1) ^ n := by
  induction n with
  | zero => simpa using hzero
  | succ n ih =>
    have hstep : Finsupp.single p (n + 1) = Finsupp.single p n + Finsupp.single p 1 :=
      Finsupp.single_add p n 1
    rw [hstep, hadd, ih, pow_succ]

noncomputable def supportedEraseEquiv {P : Type u} [DecidableEq P] (p : P)
    (S : Finset P) (hp : p ∉ S) :
    {e : P →₀ ℕ // e.support ⊆ insert p S} ≃ ℕ × {d : P →₀ ℕ // d.support ⊆ S} where
  toFun e := (e.val p, ⟨e.val.erase p, by
    intro x hx
    rw [Finsupp.support_erase, Finset.mem_erase] at hx
    obtain ⟨hxp, hxs⟩ := hx
    rcases Finset.mem_insert.mp (e.property hxs) with h | h
    · exact absurd h hxp
    · exact h⟩)
  invFun x := ⟨Finsupp.single p x.1 + x.2.val, by
    intro q hq
    rcases Finset.mem_union.mp (Finsupp.support_add hq) with h | h
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]
      exact Finset.mem_insert_self p S
    · exact Finset.mem_insert_of_mem (x.2.property h)⟩
  left_inv e := by
    apply Subtype.ext
    show Finsupp.single p (e.val p) + e.val.erase p = e.val
    exact Finsupp.single_add_erase p e.val
  right_inv x := by
    apply Prod.ext
    · show (Finsupp.single p x.1 + x.2.val) p = x.1
      have hz : x.2.val p = 0 := by
        by_contra h
        exact hp (x.2.property (Finsupp.mem_support_iff.mpr h))
      rw [Finsupp.add_apply, Finsupp.single_eq_same, hz, add_zero]
    · apply Subtype.ext
      show (Finsupp.single p x.1 + x.2.val).erase p = x.2.val
      rw [Finsupp.erase_add, Finsupp.erase_single, zero_add,
        Finsupp.erase_of_notMem_support (fun h => hp (x.2.property h))]

private lemma supportedEraseEquiv_symm_apply {P : Type u} [DecidableEq P] (p : P)
    (S : Finset P) (hp : p ∉ S) (x : ℕ × {d : P →₀ ℕ // d.support ⊆ S}) :
    ((supportedEraseEquiv p S hp).symm x).val = Finsupp.single p x.1 + x.2.val := rfl

theorem finsupp_generator_norm_lt_one {P : Type u} (w : (P →₀ ℕ) → ℂ)
    (hzero : w 0 = 1) (hadd : ∀ e d, w (e + d) = w e * w d)
    (habs : Summable (fun e => ‖w e‖)) (p : P) :
    ‖w (Finsupp.single p 1)‖ < 1 := by
  classical
  have h1 : Summable (fun n : ℕ => w (Finsupp.single p n)) :=
    (habs.of_norm).comp_injective (Finsupp.single_injective p)
  have hf : (fun n : ℕ => w (Finsupp.single p n))
      = fun n => w (Finsupp.single p 1) ^ n :=
    funext (finsupp_pow_single w hzero hadd p)
  rw [hf] at h1
  exact summable_geometric_iff_norm_lt_one.mp h1

theorem hasSum_finsupp_supported {P : Type u} (w : (P →₀ ℕ) → ℂ)
    (hzero : w 0 = 1) (hadd : ∀ e d, w (e + d) = w e * w d)
    (habs : Summable (fun e => ‖w e‖)) (S : Finset P) :
    HasSum (fun e : {e : P →₀ ℕ // e.support ⊆ S} => w e.val)
      (∏ p ∈ S, (1 - w (Finsupp.single p 1))⁻¹) := by
  classical
  induction S using Finset.induction with
  | empty =>
    haveI : Unique {e : P →₀ ℕ // e.support ⊆ ∅} :=
      { default := ⟨0, by simp⟩
        uniq := fun e =>
          Subtype.ext (Finsupp.support_eq_empty.mp (Finset.subset_empty.mp e.property)) }
    have h1 : HasSum (fun _ : {e : P →₀ ℕ // e.support ⊆ ∅} => (1 : ℂ)) 1 := by
      have h := hasSum_unique (fun _ : {e : P →₀ ℕ // e.support ⊆ ∅} => (1 : ℂ))
      beta_reduce at h
      exact h
    have hf : (fun e : {e : P →₀ ℕ // e.support ⊆ ∅} => w e.val)
        = fun _ => (1 : ℂ) := by
      funext e
      rw [Finsupp.support_eq_empty.mp (Finset.subset_empty.mp e.property), hzero]
    rw [Finset.prod_empty, hf]
    exact h1
  | insert p S hp ih =>
    rw [Finset.prod_insert hp]
    have hfac : ∀ x : ℕ × {d : P →₀ ℕ // d.support ⊆ S},
        w ((supportedEraseEquiv p S hp).symm x).val
          = w (Finsupp.single p x.1) * w x.2.val :=
      fun x => by
        rw [supportedEraseEquiv_symm_apply]
        exact hadd (Finsupp.single p x.1) x.2.val
    have hgeo : HasSum (fun n : ℕ => w (Finsupp.single p n))
        (1 - w (Finsupp.single p 1))⁻¹ := by
      have h := hasSum_geometric_of_norm_lt_one
        (finsupp_generator_norm_lt_one w hzero hadd habs p)
      have hf : (fun n : ℕ => w (Finsupp.single p 1) ^ n)
          = fun n => w (Finsupp.single p n) :=
        funext fun n => (finsupp_pow_single w hzero hadd p n).symm
      rwa [hf] at h
    have hsumm : Summable (fun x : ℕ × {d : P →₀ ℕ // d.support ⊆ S} =>
        w (Finsupp.single p x.1) * w x.2.val) := by
      have h1 : Summable (fun e : {e : P →₀ ℕ // e.support ⊆ insert p S} => ‖w e.val‖) :=
        habs.subtype _
      have h2 : Summable (fun x : ℕ × {d : P →₀ ℕ // d.support ⊆ S} =>
          ‖w ((supportedEraseEquiv p S hp).symm x).val‖) :=
        (supportedEraseEquiv p S hp).symm.summable_iff.mpr h1
      have h3 : Summable (fun x : ℕ × {d : P →₀ ℕ // d.support ⊆ S} =>
          ‖w (Finsupp.single p x.1) * w x.2.val‖) := by
        simpa only [hfac] using h2
      exact h3.of_norm
    have hmain : HasSum (fun x : ℕ × {d : P →₀ ℕ // d.support ⊆ S} =>
        w (Finsupp.single p x.1) * w x.2.val)
        ((1 - w (Finsupp.single p 1))⁻¹ * ∏ q ∈ S, (1 - w (Finsupp.single q 1))⁻¹) :=
      HasSum.mul (f := fun n : ℕ => w (Finsupp.single p n))
        (g := fun d : {d : P →₀ ℕ // d.support ⊆ S} => w d.val) hgeo ih hsumm
    exact (Equiv.hasSum_iff (supportedEraseEquiv p S hp).symm
      (f := fun e : {e : P →₀ ℕ // e.support ⊆ insert p S} => w e.val)).mp
      (hmain.congr_fun hfac)

end DedekindZetaZeroFree.LargeSieve.IdealEuler

end

-- Begin source: DedekindZetaZeroFree.Analysis.MultiplicativeEulerProducts
section






namespace DedekindZetaZeroFree.LargeSieve.IdealEuler

open scoped Classical

attribute [-instance] instCommCStarAlgebraComplex

universe u

theorem hasProd_finsupp_euler {P : Type u} (w : (P →₀ ℕ) → ℂ)
    (hzero : w 0 = 1)
    (hadd : ∀ e d : P →₀ ℕ, w (e + d) = w e * w d)
    (habs : Summable (fun e : P →₀ ℕ => ‖w e‖)) :
    HasProd (fun p : P => (1 - w (Finsupp.single p 1))⁻¹)
      (∑' e : P →₀ ℕ, w e) := by
  classical
  let g (S : Finset P) (e : P →₀ ℕ) : ℂ :=
    if e.support ⊆ S then w e else 0
  have hlim (e : P →₀ ℕ) :
      Filter.Tendsto (fun S => g S e) Filter.atTop (nhds (w e)) := by
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [Filter.eventually_ge_atTop e.support] with S hS
    simp [g, hS]
  have hbound : ∀ᶠ S in Filter.atTop, ∀ e : P →₀ ℕ, ‖g S e‖ ≤ ‖w e‖ := by
    apply Filter.Eventually.of_forall
    intro S e
    by_cases h : e.support ⊆ S
    · simp [g, h]
    · simp [g, h]
  have hconv := tendsto_tsum_of_dominated_convergence habs hlim hbound
  have heq (S : Finset P) :
      (∑' e : P →₀ ℕ, g S e) = ∏ p ∈ S, (1 - w (Finsupp.single p 1))⁻¹ := by
    rw [← (hasSum_finsupp_supported w hzero hadd habs S).tsum_eq]
    convert (tsum_subtype {e : P →₀ ℕ | e.support ⊆ S} w).symm using 1 <;>
      first | rfl | simp only [g, Set.indicator_apply, Set.mem_setOf_eq]
  change Filter.Tendsto (fun S : Finset P => ∏ p ∈ S,
    (1 - w (Finsupp.single p 1))⁻¹) Filter.atTop (nhds (∑' e : P →₀ ℕ, w e))
  simpa only [heq] using hconv

end DedekindZetaZeroFree.LargeSieve.IdealEuler

end

-- Begin source: DedekindZetaZeroFree.Analysis.ContourIntegration.HigherPrincipalParts
section






noncomputable section
open MeasureTheory Filter Complex
open scoped Real Topology

namespace DedekindZetaZeroFree.LargeSieve.Vendor

private lemma norm_add_mul_I_sq (a t : ℝ) :
    ‖((a : ℂ) + (t : ℂ) * I)‖ ^ 2 = a ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_add_mul_I]

private lemma one_add_mul_I_ne_zero (t : ℝ) : (1 : ℂ) + (t : ℂ) * I ≠ 0 := by
  intro h
  have h1 : ((1 : ℂ) + (t : ℂ) * I).re = 1 := by simp
  rw [h] at h1
  simp at h1

private lemma integrable_one_div_one_add_mul_I_pow {k : ℕ} (hk : 2 ≤ k) :
    Integrable (fun t : ℝ => (1 : ℂ) / ((1 : ℂ) + (t : ℂ) * I) ^ k) volume := by
  refine Integrable.mono' integrable_inv_one_add_sq ?_ ?_
  · exact (continuous_const.div (by fun_prop) (fun t => pow_ne_zero k (one_add_mul_I_ne_zero t))
      ).aestronglyMeasurable
  · filter_upwards with t
    have hsq : ‖((1 : ℂ) + (t : ℂ) * I)‖ ^ 2 = 1 + t ^ 2 := by
      have h := norm_add_mul_I_sq 1 t
      simpa using h
    have hge : 1 ≤ ‖((1 : ℂ) + (t : ℂ) * I)‖ := by
      have h1 : 1 ≤ ‖((1 : ℂ) + (t : ℂ) * I)‖ ^ 2 := by rw [hsq]; linarith [sq_nonneg t]
      nlinarith [norm_nonneg ((1 : ℂ) + (t : ℂ) * I)]
    have hpow : 1 + t ^ 2 ≤ ‖((1 : ℂ) + (t : ℂ) * I)‖ ^ k := by
      calc 1 + t ^ 2 = ‖((1 : ℂ) + (t : ℂ) * I)‖ ^ 2 := hsq.symm
        _ ≤ ‖((1 : ℂ) + (t : ℂ) * I)‖ ^ k := pow_le_pow_right₀ hge hk
    rw [norm_div, norm_one, norm_pow, one_div]
    exact inv_anti₀ (by positivity) hpow

private lemma integrable_one_div_add_mul_I_pow {a : ℝ} (ha : a ≠ 0) {k : ℕ} (hk : 2 ≤ k) :
    Integrable (fun t : ℝ => (1 : ℂ) / ((a : ℂ) + (t : ℂ) * I) ^ k) volume := by
  have h1 := integrable_one_div_one_add_mul_I_pow (k := k) hk
  have h2 : Integrable (fun t : ℝ => (1 : ℂ) / ((1 : ℂ) + ((a⁻¹ * t : ℝ) : ℂ) * I) ^ k)
      volume := h1.comp_mul_left' (inv_ne_zero ha)
  have h3 : Integrable
      (fun t : ℝ => ((a : ℂ) ^ k)⁻¹ * ((1 : ℂ) / ((1 : ℂ) + ((a⁻¹ * t : ℝ) : ℂ) * I) ^ k))
      volume := h2.const_mul _
  refine h3.congr (Filter.Eventually.of_forall (fun t => ?_))
  simp only []
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hfac : (1 : ℂ) + ((a⁻¹ * t : ℝ) : ℂ) * I = (a : ℂ)⁻¹ * ((a : ℂ) + (t : ℂ) * I) := by
    have h : ((a⁻¹ * t : ℝ) : ℂ) = (a : ℂ)⁻¹ * (t : ℂ) := by push_cast; ring
    rw [h, mul_add, mul_assoc, inv_mul_cancel₀ hac]
  rw [one_div, one_div, hfac, mul_pow, mul_inv, ← mul_assoc, ← mul_inv, ← mul_pow,
    mul_inv_cancel₀ hac, one_pow, inv_one, one_mul]

private lemma abs_le_norm_add_mul_I (a t : ℝ) : |t| ≤ ‖((a : ℂ) + (t : ℂ) * I)‖ := by
  have h : |t| ^ 2 ≤ ‖((a : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
    rw [norm_add_mul_I_sq, sq_abs]; linarith [sq_nonneg a]
  nlinarith [abs_nonneg t, norm_nonneg ((a : ℂ) + (t : ℂ) * I)]

private lemma tendsto_norm_add_mul_I_atTop (a : ℝ) :
    Tendsto (fun t : ℝ => ‖((a : ℂ) + (t : ℂ) * I)‖) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max b 0, fun t ht => ?_⟩
  have h1 : b ≤ t := le_trans (le_max_left b 0) ht
  have h2 : 0 ≤ t := le_trans (le_max_right b 0) ht
  have hb : b ≤ |t| := by rw [abs_of_nonneg h2]; exact h1
  exact le_trans hb (abs_le_norm_add_mul_I a t)

private lemma tendsto_norm_add_mul_I_atBot (a : ℝ) :
    Tendsto (fun t : ℝ => ‖((a : ℂ) + (t : ℂ) * I)‖) atBot atTop := by
  rw [tendsto_atBot_atTop]
  intro b
  refine ⟨min (-b) 0, fun t ht => ?_⟩
  have h1 : t ≤ -b := le_trans ht (min_le_left _ _)
  have h2 : t ≤ 0 := le_trans ht (min_le_right _ _)
  have hb : b ≤ |t| := by rw [abs_of_nonpos h2]; linarith
  exact le_trans hb (abs_le_norm_add_mul_I a t)

theorem verticalIntegrable_higher_principal_part (R : ℂ)
    {p c : ℝ} (hcp : c ≠ p) {k : ℕ} (hk : 2 ≤ k) :
    Complex.VerticalIntegrable
      (fun s : ℂ => R / (s - (p : ℂ)) ^ k) c volume := by
  have ha : c - p ≠ 0 := sub_ne_zero.mpr hcp
  have hbase := integrable_one_div_add_mul_I_pow (a := c - p) ha hk
  have hR : Integrable (fun t : ℝ => R / (((c - p : ℝ) : ℂ) + (t : ℂ) * I) ^ k) volume :=
    (hbase.const_mul R).congr (Filter.Eventually.of_forall (fun t => by
      simp only []
      rw [one_div, div_eq_mul_inv]))
  show Integrable (fun t : ℝ => R / (((c : ℂ) + (t : ℂ) * I) - (p : ℂ)) ^ k) volume
  refine hR.congr (Filter.Eventually.of_forall (fun t => ?_))
  have hpt : ((c : ℂ) + (t : ℂ) * I) - (p : ℂ) = (((c - p : ℝ) : ℂ) + (t : ℂ) * I) := by
    push_cast; ring
  simp only []
  rw [← hpt]

theorem verticalIntegral_higher_principal_part_eq_zero (R : ℂ)
    {p c : ℝ} (hcp : c ≠ p) {k : ℕ} (hk : 2 ≤ k) :
    verticalIntegral c (fun s : ℂ => R / (s - (p : ℂ)) ^ k) = 0 := by
  set a : ℝ := c - p with ha_def
  have ha : a ≠ 0 := by rw [ha_def]; exact sub_ne_zero.mpr hcp
  have hbase := integrable_one_div_add_mul_I_pow (a := a) ha hk
  have hint : Integrable (fun t : ℝ => R / ((a : ℂ) + (t : ℂ) * I) ^ k) volume :=
    (hbase.const_mul R).congr (Filter.Eventually.of_forall (fun t => by
      simp only []
      rw [one_div, div_eq_mul_inv]))
  set m : ℤ := 1 - (k : ℤ) with hm_def
  have hmneg : m < 0 := by rw [hm_def]; omega
  set c₀ : ℂ := -(R / (((((k : ℤ) - 1 : ℤ)) : ℂ) * I)) with hc₀_def
  have hk1 : ((k : ℤ) - 1) ≠ 0 := by omega
  have hX : ((((k : ℤ) - 1 : ℤ)) : ℂ) ≠ 0 := fun h => hk1 (by exact_mod_cast h)
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => c₀ * ((a : ℂ) + (t : ℂ) * I) ^ m)
      (R / ((a : ℂ) + (t : ℂ) * I) ^ k) t := by
    intro t
    have hu : HasDerivAt (fun t : ℝ => (a : ℂ) + (t : ℂ) * I) I t := by
      have h := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I
      simpa using h.const_add (a : ℂ)
    have hune : (a : ℂ) + (t : ℂ) * I ≠ 0 := by
      intro h
      have h1 : ((a : ℂ) + (t : ℂ) * I).re = a := by simp
      rw [h] at h1
      simp at h1
      exact ha h1.symm
    have hcomp := HasDerivAt.comp t (hasDerivAt_zpow m ((a : ℂ) + (t : ℂ) * I) (Or.inl hune)) hu
    have hmain : HasDerivAt (fun t : ℝ => c₀ * ((a : ℂ) + (t : ℂ) * I) ^ m)
        (c₀ * (((m : ℂ) * ((a : ℂ) + (t : ℂ) * I) ^ (m - 1)) * I)) t := by
      simpa only [Function.comp_def] using hcomp.const_mul c₀
    have hval : c₀ * (((m : ℂ) * ((a : ℂ) + (t : ℂ) * I) ^ (m - 1)) * I) =
        R / ((a : ℂ) + (t : ℂ) * I) ^ k := by
      have hm1 : m - 1 = -(k : ℤ) := by rw [hm_def]; ring
      have hpow : ((a : ℂ) + (t : ℂ) * I) ^ (m - 1) = (((a : ℂ) + (t : ℂ) * I) ^ k)⁻¹ := by
        rw [hm1, zpow_neg, zpow_natCast]
      have hA : (m : ℂ) = -((((k : ℤ) - 1 : ℤ)) : ℂ) := by rw [hm_def]; push_cast; ring
      have hcoef : c₀ * ((m : ℂ) * I) = R := by
        rw [hA, hc₀_def]
        have hXI : ((((k : ℤ) - 1 : ℤ)) : ℂ) * I ≠ 0 := mul_ne_zero hX Complex.I_ne_zero
        field_simp
      have hstep : c₀ * (((m : ℂ) * ((a : ℂ) + (t : ℂ) * I) ^ (m - 1)) * I)
          = (c₀ * ((m : ℂ) * I)) * ((a : ℂ) + (t : ℂ) * I) ^ (m - 1) := by ring
      rw [hstep, hcoef, hpow, div_eq_mul_inv]
    rwa [hval] at hmain
  have hlimTop : Tendsto (fun t : ℝ => c₀ * ((a : ℂ) + (t : ℂ) * I) ^ m) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => ((a : ℂ) + (t : ℂ) * I) ^ m) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine Tendsto.congr' ?_
        ((tendsto_zpow_atTop_zero (𝕜 := ℝ) hmneg).comp (tendsto_norm_add_mul_I_atTop a))
      filter_upwards with t
      exact (Complex.norm_zpow _ m).symm
    simpa using h1.const_mul c₀
  have hlimBot : Tendsto (fun t : ℝ => c₀ * ((a : ℂ) + (t : ℂ) * I) ^ m) atBot (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => ((a : ℂ) + (t : ℂ) * I) ^ m) atBot (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine Tendsto.congr' ?_
        ((tendsto_zpow_atTop_zero (𝕜 := ℝ) hmneg).comp (tendsto_norm_add_mul_I_atBot a))
      filter_upwards with t
      exact (Complex.norm_zpow _ m).symm
    simpa using h1.const_mul c₀
  have hzero : ∫ t : ℝ, R / ((a : ℂ) + (t : ℂ) * I) ^ k = 0 := by
    have h := integral_of_hasDerivAt_of_tendsto hderiv hint hlimBot hlimTop
    simpa using h
  have hpt : ∀ t : ℝ, ((c : ℂ) + (t : ℂ) * I) - (p : ℂ) = (a : ℂ) + (t : ℂ) * I := by
    intro t; rw [ha_def]; push_cast; ring
  rw [verticalIntegral]
  rw [integral_congr_ae (Filter.Eventually.of_forall (fun t => by
    show R / (((c : ℂ) + (t : ℂ) * I) - (p : ℂ)) ^ k = R / ((a : ℂ) + (t : ℂ) * I) ^ k
    rw [hpt t])), hzero, mul_zero]

theorem norm_higher_principal_part_le_on_strip (R : ℂ) (p : ℝ)
    {k : ℕ} (hk : 2 ≤ k) {a b : ℝ} {s : ℂ}
    (hs : s.re ∈ Set.Icc a b) (him : 1 ≤ |s.im|) :
    ‖R / (s - (p : ℂ)) ^ k‖ ≤ ‖R‖ := by
  have hre : (s - (p : ℂ)).re = s.re - p := by simp
  have him' : (s - (p : ℂ)).im = s.im := by simp
  have hsq : ‖s - (p : ℂ)‖ ^ 2 = (s.re - p) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him']
    ring
  have hge : 1 ≤ ‖s - (p : ℂ)‖ := by
    have h1 : 1 ≤ ‖s - (p : ℂ)‖ ^ 2 := by
      rw [hsq]
      nlinarith [him, abs_nonneg s.im, sq_abs s.im, sq_nonneg (s.re - p)]
    nlinarith [norm_nonneg (s - (p : ℂ))]
  have hpos : 0 < ‖s - (p : ℂ)‖ ^ k := pow_pos (by linarith) k
  rw [norm_div, norm_pow, div_le_iff₀ hpos]
  exact le_mul_of_one_le_right (norm_nonneg R) (one_le_pow₀ hge)

end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.ContourIntegration.FiniteOrderResidueSums
section







noncomputable section

open scoped Classical
open MeasureTheory

namespace DedekindZetaZeroFree.LargeSieve.Vendor

private lemma sum_Icc_one_eq (f : ℕ → ℂ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, f k
      = (∑ k ∈ Finset.Icc 2 m, f k) + (if m = 0 then 0 else f 1) := by
  rcases m with _ | m
  · simp
  · rw [if_neg (Nat.succ_ne_zero m)]
    have h : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [h, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]

private lemma differentiableOn_rational_principal (R : ℂ) (p : ℝ) (k : ℕ) :
    DifferentiableOn ℂ (fun s : ℂ => R / (s - (p : ℂ)) ^ k) {s | s ≠ (p : ℂ)} := by
  intro s hs
  have hne : s - (p : ℂ) ≠ 0 := sub_ne_zero.mpr hs
  exact ((differentiableAt_const R).div ((differentiableAt_id.sub_const (p : ℂ)).pow k)
    (pow_ne_zero k hne)).differentiableWithinAt

private theorem verticalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (c : ℝ) (hf : ∀ i ∈ s, Complex.VerticalIntegrable (f i) c) :
    verticalIntegral c (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, verticalIntegral c (f i) := by
  classical
  revert hf
  induction s using Finset.induction with
  | empty =>
    intro _
    simp [verticalIntegral]
  | insert a s ha ih =>
    intro hf
    have hfa : Complex.VerticalIntegrable (f a) c := hf a (Finset.mem_insert_self a s)
    have hfs : Complex.VerticalIntegrable (fun z => ∑ i ∈ s, f i z) c :=
      integrable_finsetSum s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hsplit : (fun z => ∑ i ∈ insert a s, f i z)
        = (fun z => f a z + ∑ i ∈ s, f i z) := by
      funext z; rw [Finset.sum_insert ha]
    rw [hsplit, verticalIntegral_add c (f a) (fun z => ∑ i ∈ s, f i z) hfa hfs,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

theorem verticalIntegral_sub_eq_sum_residues_of_finite_order
    {a b : ℝ} (hab : a < b) (S : Finset ℝ)
    (hp_strip : ∀ p ∈ S, a < p ∧ p < b)
    (n : S → ℕ) (C : S → ℕ → ℂ)
    (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hstrip : {s : ℂ | s.re ∈ Set.Icc a b} ⊆ U)
    (hF_holo : DifferentiableOn ℂ F
      (U \ Set.range (fun p : S => (p.val : ℂ))))
    (hregular : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧
      ∀ s ∈ U, (∀ p : S, s ≠ (p.val : ℂ)) →
        G s = F s - ∑ p : S, ∑ k ∈ Finset.Icc 1 (n p),
          C p k / (s - (p.val : ℂ)) ^ k)
    (ha : Complex.VerticalIntegrable F a MeasureTheory.volume)
    (hb : Complex.VerticalIntegrable F b MeasureTheory.volume)
    (hgrowth : ∃ C₀ A : ℝ, 0 ≤ C₀ ∧ 0 ≤ A ∧
      ∀ (σ t : ℝ), σ ∈ Set.Icc a b → 1 ≤ |t| →
        ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C₀ * Real.exp (A * (1 + |t|) ^ (3 / 2 : ℝ))) :
    verticalIntegral b F - verticalIntegral a F =
      ∑ p : S, if n p = 0 then 0 else C p 1 := by
  classical
  have hcard : Fintype.card ↥S = S.card := by simp [Finset.card_attach]
  let e : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq hcard
  let p : Fin S.card → ℝ := fun j => (e.symm j).val
  let R : Fin S.card → ℂ := fun j => if n (e.symm j) = 0 then 0 else C (e.symm j) 1
  let H : ℂ → ℂ := fun s => ∑ q : ↥S, ∑ k ∈ Finset.Icc 2 (n q),
      C q k / (s - (q.val : ℂ)) ^ k
  let G : ℂ → ℂ := fun s => F s - H s
  have hp_inj : Function.Injective p := by
    intro j₁ j₂ h
    exact e.symm.injective (Subtype.ext h)
  have hp_mem : ∀ j, p j ∈ Set.Ioo a b := by
    intro j
    exact hp_strip (e.symm j).val (e.symm j).property
  have hrange : Set.range (fun j : Fin S.card => (p j : ℂ))
      = Set.range (fun q : ↥S => (q.val : ℂ)) := by
    ext z
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨e.symm j, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨e q, by simp [p, Equiv.symm_apply_apply]⟩

  have hinner_int (c : ℝ) (hc : ∀ q : ↥S, c ≠ (q.val : ℝ)) (q : ↥S) :
      Complex.VerticalIntegrable (fun z => ∑ k ∈ Finset.Icc 2 (n q),
        C q k / (z - (q.val : ℂ)) ^ k) c :=
    integrable_finsetSum (Finset.Icc 2 (n q))
      (fun k hk => verticalIntegrable_higher_principal_part (C q k) (hc q)
        (Finset.mem_Icc.mp hk).1)
  have hH_int_of (c : ℝ) (hc : ∀ q : ↥S, c ≠ (q.val : ℝ)) :
      Complex.VerticalIntegrable H c := by
    show Integrable (fun y : ℝ => H (c + y * Complex.I)) volume
    simp only [H]
    exact integrable_finsetSum Finset.univ (fun q _ => hinner_int c hc q)
  have hinner_vert_zero (c : ℝ) (hc : ∀ q : ↥S, c ≠ (q.val : ℝ)) (q : ↥S) :
      verticalIntegral c (fun z => ∑ k ∈ Finset.Icc 2 (n q),
        C q k / (z - (q.val : ℂ)) ^ k) = 0 := by
    rw [verticalIntegral_finset_sum (Finset.Icc 2 (n q))
      (fun k z => C q k / (z - (q.val : ℂ)) ^ k) c
      (fun k hk => verticalIntegrable_higher_principal_part (C q k) (hc q)
        (Finset.mem_Icc.mp hk).1)]
    exact Finset.sum_eq_zero (fun k hk => verticalIntegral_higher_principal_part_eq_zero
      (C q k) (hc q) (Finset.mem_Icc.mp hk).1)
  have hH_vert_zero (c : ℝ) (hc : ∀ q : ↥S, c ≠ (q.val : ℝ)) :
      verticalIntegral c H = 0 := by
    have h1 : verticalIntegral c H = ∑ q : ↥S, verticalIntegral c
        (fun z => ∑ k ∈ Finset.Icc 2 (n q), C q k / (z - (q.val : ℂ)) ^ k) := by
      show verticalIntegral c (fun z => ∑ i ∈ Finset.univ,
          (fun q z => ∑ k ∈ Finset.Icc 2 (n q), C q k / (z - (q.val : ℂ)) ^ k) i z) = _
      exact verticalIntegral_finset_sum Finset.univ
        (fun q z => ∑ k ∈ Finset.Icc 2 (n q), C q k / (z - (q.val : ℂ)) ^ k) c
        (fun q _ => hinner_int c hc q)
    rw [h1]
    exact Finset.sum_eq_zero (fun q _ => hinner_vert_zero c hc q)

  have hH_diff : DifferentiableOn ℂ H (U \ Set.range (fun q : ↥S => (q.val : ℂ))) := by
    simp only [H]
    refine DifferentiableOn.fun_sum (u := Finset.univ)
      (A := fun q s => ∑ k ∈ Finset.Icc 2 (n q), C q k / (s - (q.val : ℂ)) ^ k) ?_
    intro q _
    refine DifferentiableOn.fun_sum (u := Finset.Icc 2 (n q))
      (A := fun k s => C q k / (s - (q.val : ℂ)) ^ k) ?_
    intro k _
    exact (differentiableOn_rational_principal (C q k) q.val k).mono (by
      intro s hs
      simp only [Set.mem_setOf_eq]
      exact fun h => hs.2 ⟨q, h.symm⟩)
  have hG_diff : DifferentiableOn ℂ G (U \ Set.range (fun j : Fin S.card => (p j : ℂ))) := by
    have h : DifferentiableOn ℂ G (U \ Set.range (fun q : ↥S => (q.val : ℂ))) := by
      simp only [G]
      exact hF_holo.sub hH_diff
    rwa [← hrange] at h

  have hG_int (c : ℝ) (hFc : Complex.VerticalIntegrable F c)
      (hc : ∀ q : ↥S, c ≠ (q.val : ℝ)) : Complex.VerticalIntegrable G c := by
    have hHint : Complex.VerticalIntegrable H c := hH_int_of c hc
    show Integrable (fun y : ℝ => G (c + y * Complex.I)) volume
    simp only [G]
    exact hFc.sub hHint
  have hG_vert_eq (c : ℝ) (hFc : Complex.VerticalIntegrable F c)
      (hc : ∀ q : ↥S, c ≠ (q.val : ℝ)) :
      verticalIntegral c G = verticalIntegral c F := by
    have hHint : Complex.VerticalIntegrable H c := hH_int_of c hc
    have hsplit : verticalIntegral c G = verticalIntegral c F - verticalIntegral c H := by
      show (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, G (c + t * Complex.I) = _
      rw [show (fun t : ℝ => G (c + t * Complex.I))
          = (fun t : ℝ => F (c + t * Complex.I) - H (c + t * Complex.I)) from by
        funext t; simp only [G]]
      rw [verticalIntegral, verticalIntegral, ← mul_sub, integral_sub]
      · exact hFc
      · exact hHint
    rw [hsplit, hH_vert_zero c hc, sub_zero]

  have hgrowthG : ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧
      ∀ (σ t : ℝ), σ ∈ Set.Icc a b → 1 ≤ |t| →
        ‖G ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * Real.exp (A * (1 + |t|) ^ (3 / 2 : ℝ)) := by
    obtain ⟨C₀, A, hC₀, hA, hgr⟩ := hgrowth
    let K : ℝ := ∑ q : ↥S, ∑ k ∈ Finset.Icc 2 (n q), ‖C q k‖
    have hKnn : 0 ≤ K := by
      simp only [K]
      exact Finset.sum_nonneg (fun q _ => Finset.sum_nonneg (fun k _ => norm_nonneg _))
    refine ⟨C₀ + K, A, add_nonneg hC₀ hKnn, hA, ?_⟩
    intro σ t hσ ht
    have hsre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
    have hsim : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
    have hexp1 : 1 ≤ Real.exp (A * (1 + |t|) ^ (3 / 2 : ℝ)) := by
      rw [Real.one_le_exp_iff]
      exact mul_nonneg hA (Real.rpow_nonneg (by positivity) _)
    have hFs : ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C₀ * Real.exp (A * (1 + |t|) ^ (3 / 2 : ℝ)) := hgr σ t hσ ht
    have hstep : ∀ q : ↥S, ‖∑ k ∈ Finset.Icc 2 (n q),
        C q k / (((σ : ℂ) + (t : ℂ) * Complex.I) - (q.val : ℂ)) ^ k‖
        ≤ ∑ k ∈ Finset.Icc 2 (n q), ‖C q k‖ := by
      intro q
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun k hk => ?_))
      have hle := norm_higher_principal_part_le_on_strip (C q k) q.val
        (Finset.mem_Icc.mp hk).1 (a := a) (b := b)
        (s := ((σ : ℂ) + (t : ℂ) * Complex.I))
        (by rw [hsre]; exact hσ) (by rw [hsim]; exact ht)
      simpa using hle
    have hHs : ‖H ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ K := by
      simp only [H, K]
      exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun q _ => hstep q))
    have hGle : ‖G ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C₀ * Real.exp (A * (1 + |t|) ^ (3 / 2 : ℝ)) + K := by
      have := norm_sub_le (F ((σ : ℂ) + (t : ℂ) * Complex.I))
        (H ((σ : ℂ) + (t : ℂ) * Complex.I))
      simp only [G]
      exact le_trans this (add_le_add hFs hHs)
    have hKexp : K ≤ K * Real.exp (A * (1 + |t|) ^ (3 / 2 : ℝ)) :=
      le_mul_of_one_le_right hKnn hexp1
    calc ‖G ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C₀ * Real.exp (A * (1 + |t|) ^ (3 / 2 : ℝ)) + K := hGle
      _ ≤ C₀ * Real.exp (A * (1 + |t|) ^ (3 / 2 : ℝ))
            + K * Real.exp (A * (1 + |t|) ^ (3 / 2 : ℝ)) := add_le_add le_rfl hKexp
      _ = (C₀ + K) * Real.exp (A * (1 + |t|) ^ (3 / 2 : ℝ)) := by ring

  obtain ⟨Freg, hFreg_diff, hFreg_eq⟩ := hregular
  have hregular' : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧
      ∀ s ∈ U, (∀ j : Fin S.card, s ≠ (p j : ℂ)) →
        g s = G s - ∑ j : Fin S.card, R j / (s - (p j : ℂ)) := by
    refine ⟨Freg, hFreg_diff, ?_⟩
    intro s hs hsp
    have hsne : ∀ q : ↥S, s ≠ (q.val : ℂ) := by
      intro q
      have := hsp (e q)
      simpa [p, Equiv.symm_apply_apply] using this
    have hRfun : (∑ j : Fin S.card, R j / (s - (p j : ℂ)))
        = ∑ q : ↥S, R (e q) / (s - (q.val : ℂ)) := by
      rw [← Equiv.sum_comp (e := e.symm)
        (g := fun q : ↥S => R (e q) / (s - (q.val : ℂ)))]
      exact Finset.sum_congr rfl (fun j _ => by simp [p, Equiv.apply_symm_apply])
    have hP : (∑ q : ↥S, ∑ k ∈ Finset.Icc 1 (n q), C q k / (s - (q.val : ℂ)) ^ k)
        = H s + ∑ q : ↥S, R (e q) / (s - (q.val : ℂ)) := by
      have hH : H s = ∑ q : ↥S, ∑ k ∈ Finset.Icc 2 (n q),
          C q k / (s - (q.val : ℂ)) ^ k := rfl
      rw [hH, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [sum_Icc_one_eq (fun k => C q k / (s - (q.val : ℂ)) ^ k) (n q)]
      simp only [R, Equiv.symm_apply_apply]
      by_cases hn : n q = 0
      · simp [hn]
      · rw [if_neg hn, if_neg hn, pow_one]
    rw [hFreg_eq s hs hsne]
    simp only [G]
    rw [hRfun, hP]
    ring
  have hmain : verticalIntegral b G - verticalIntegral a G = ∑ j : Fin S.card, R j :=
    verticalIntegral_sub_eq_sum_residues_of_subquadratic_strip_growth hab S.card p R
      hp_inj hp_mem G U hU hstrip hG_diff hregular'
      (hG_int a ha (fun q => ne_of_lt (hp_strip q.val q.property).1))
      (hG_int b hb (fun q => ne_of_gt (hp_strip q.val q.property).2))
      hgrowthG
  rw [hG_vert_eq b hb (fun q => ne_of_gt (hp_strip q.val q.property).2),
    hG_vert_eq a ha (fun q => ne_of_lt (hp_strip q.val q.property).1)] at hmain
  rw [hmain]
  rw [← Equiv.sum_comp (e := e.symm)
    (g := fun q : ↥S => if n q = 0 then 0 else C q 1)]

end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Gamma.ReciprocalStripGrowth
section






namespace DedekindZetaZeroFree.LargeSieve.Vendor

open scoped NumberField Classical
open Complex MeasureTheory

private theorem norm_Gamma_le_Gamma_re (z : ℂ) (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral, Real.Gamma_eq_integral hz]
  calc ‖∫ x in Set.Ioi (0:ℝ), (↑(Real.exp (-x)) : ℂ) * (↑x : ℂ) ^ (z - 1)‖
      ≤ ∫ x in Set.Ioi (0:ℝ), ‖(↑(Real.exp (-x)) : ℂ) * (↑x : ℂ) ^ (z - 1)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x in Set.Ioi (0:ℝ), Real.exp (-x) * x ^ (z.re - 1) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
          norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hx), sub_re, one_re]

private theorem norm_sin_le_exp_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have h1 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by
    rw [Complex.norm_exp]; simp [Complex.mul_I_re, Complex.neg_im]
  have h2 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]; simp [Complex.mul_I_re]
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, show ‖(2:ℂ)‖ = 2 by norm_num]
  have h6 : Real.exp z.im + Real.exp (-z.im) ≤ 2 * Real.exp |z.im| := by
    have h4 : Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (le_abs_self _)
    have h5 : Real.exp (-z.im) ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (neg_le_abs _)
    linarith
  linarith [norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I)), h1, h2]

private theorem sin_ne_zero_of_im_ne_zero (z : ℂ) (hz : z.im ≠ 0) : Complex.sin z ≠ 0 := by
  intro h
  have h2 : (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * (Complex.I / 2) = 0 := by
    rw [show (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * (Complex.I / 2)
          = (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2 by ring]
    exact h
  have hsub : Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I) = 0 :=
    (mul_eq_zero.mp h2).resolve_right (by simp)
  have h1 : Complex.exp (-z * Complex.I) = Complex.exp (z * Complex.I) := sub_eq_zero.mp hsub
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1
  have hre : (-z * Complex.I).re = (z * Complex.I + (n:ℂ) * (2 * (Real.pi:ℂ) * Complex.I)).re := by
    rw [hn]
  simp [Complex.mul_I_re, Complex.neg_re, Complex.neg_im] at hre
  exact hz (by linarith)

private theorem Gamma_one_sub_add_nat (s : ℂ) (n : ℕ) (h : ∀ k < n, s ≠ ((k:ℂ) + 1)) :
    Complex.Gamma (1 - s + n) = (∏ k ∈ Finset.range n, (((k:ℂ) + 1) - s)) * Complex.Gamma (1 - s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' : ∀ k < n, s ≠ ((k:ℂ) + 1) := fun k hk => h k (Nat.lt_succ_of_lt hk)
    have hn : s ≠ ((n:ℂ) + 1) := h n (Nat.lt_succ_self n)
    have hw : (1 - s + n) ≠ 0 := by
      intro hc
      exact hn (by linear_combination -hc)
    have hcast : (1 - s + ((n:ℂ) + 1)) = (1 - s + n) + 1 := by ring
    rw [Nat.cast_succ, hcast, Complex.Gamma_add_one _ hw, ih h', Finset.prod_range_succ]
    ring

private theorem inv_Gamma_eq (s : ℂ) (hs : Complex.sin ((Real.pi:ℂ) * s) ≠ 0) :
    (Complex.Gamma s)⁻¹ = Complex.Gamma (1 - s) * Complex.sin ((Real.pi:ℂ) * s) / (Real.pi:ℂ) := by
  have h := Complex.Gamma_mul_Gamma_one_sub s
  have h1 : Complex.Gamma s * (Complex.Gamma (1 - s) * Complex.sin ((Real.pi:ℂ) * s) / (Real.pi:ℂ)) = 1 := by
    have e : Complex.Gamma s * (Complex.Gamma (1 - s) * Complex.sin ((Real.pi:ℂ) * s) / (Real.pi:ℂ))
        = (Complex.Gamma s * Complex.Gamma (1 - s)) * (Complex.sin ((Real.pi:ℂ) * s) / (Real.pi:ℂ)) := by
      ring
    rw [e, h]
    field_simp
  exact inv_eq_of_mul_eq_one_right h1

private theorem continuousOn_RealGamma_Icc {l u : ℝ} (hl : 0 < l) :
    ContinuousOn Real.Gamma (Set.Icc l u) := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le hl hx.1
  have hc : ContinuousAt (fun y : ℝ => Complex.Gamma ((y:ℝ):ℂ)) x :=
    (Complex.continuousAt_Gamma (x:ℂ) (fun m hm => by
      have := congrArg Complex.re hm
      simp at this
      linarith)).comp (continuous_ofReal.continuousAt)
  exact (Complex.continuous_re.continuousAt.comp hc).continuousWithinAt

private theorem inverse_Gamma_strip_bound (a b : ℝ) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ s : ℂ, s.re ∈ Set.Icc a b →
      ‖(Complex.Gamma s)⁻¹‖ ≤ C * Real.exp (A * |s.im|) := by
  let n : ℕ := ⌈b⌉₊
  have hbn : b ≤ (n:ℝ) := Nat.le_ceil b
  have hb1n : (0:ℝ) < 1 - b + (n:ℝ) := by linarith
  have hcont : ContinuousOn Real.Gamma (Set.Icc (1 - b + n) (1 - a + n)) :=
    continuousOn_RealGamma_Icc hb1n
  obtain ⟨D0, hD0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let D : ℝ := max D0 0 / Real.pi
  have hDnonneg : 0 ≤ D := div_nonneg (le_max_right _ _) Real.pi_pos.le
  have hlarge : ∀ s : ℂ, s.re ∈ Set.Icc a b → 1 ≤ |s.im| →
      ‖(Complex.Gamma s)⁻¹‖ ≤ D * Real.exp (Real.pi * |s.im|) := by
    intro s hs ht
    have hsim : s.im ≠ 0 := by intro h; rw [h] at ht; exact absurd ht (by norm_num)
    have hsin : Complex.sin ((Real.pi:ℂ) * s) ≠ 0 := by
      apply sin_ne_zero_of_im_ne_zero
      show ((Real.pi:ℂ) * s).im ≠ 0
      rw [Complex.mul_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_ne_zero Real.pi_ne_zero hsim
    have hfac : ∀ k : ℕ, (1:ℝ) ≤ ‖((k:ℂ) + 1) - s‖ := by
      intro k
      have h1 : |s.im| ≤ ‖((k:ℂ) + 1) - s‖ := by
        have := Complex.abs_im_le_norm (((k:ℂ) + 1) - s)
        simpa [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.one_im] using this
      linarith
    have hPnorm : (1:ℝ) ≤ ‖∏ k ∈ Finset.range n, (((k:ℂ) + 1) - s)‖ := by
      rw [norm_prod]
      induction n with
      | zero => simp
      | succ m ih => rw [Finset.prod_range_succ]; exact one_le_mul_of_one_le_of_one_le ih (hfac m)
    have hrec := Gamma_one_sub_add_nat s n (fun k _ => by
      intro hc
      have h2 : s.im = 0 := by rw [hc]; simp
      exact hsim h2)
    have hG1 : ‖Complex.Gamma (1 - s)‖ ≤ ‖Complex.Gamma (1 - s + n)‖ := by
      have hnorms : ‖Complex.Gamma (1 - s + n)‖
          = ‖∏ k ∈ Finset.range n, (((k:ℂ) + 1) - s)‖ * ‖Complex.Gamma (1 - s)‖ := by
        rw [hrec, norm_mul]
      rw [hnorms]
      calc ‖Complex.Gamma (1 - s)‖ = 1 * ‖Complex.Gamma (1 - s)‖ := by ring
        _ ≤ ‖∏ k ∈ Finset.range n, (((k:ℂ) + 1) - s)‖ * ‖Complex.Gamma (1 - s)‖ :=
            mul_le_mul_of_nonneg_right hPnorm (norm_nonneg (Complex.Gamma (1 - s)))
    have hGn : ‖Complex.Gamma (1 - s + n)‖ ≤ max D0 0 := by
      have hre_pos : 0 < (1 - s + n).re := by
        have h2 : (1:ℝ) ≤ (1 - s + n).re := by
          simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re,
            Complex.ofReal_re]
          linarith [hs.2, hbn]
        linarith
      have hle := norm_Gamma_le_Gamma_re (1 - s + n) hre_pos
      have hmem : (1 - s + n).re ∈ Set.Icc (1 - b + n) (1 - a + n) := by
        simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re,
          Complex.ofReal_re]
        exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hb := hD0 _ hmem
      rw [Real.norm_eq_abs] at hb
      linarith [le_max_left D0 0, (abs_le.mp hb).2]
    have hGbound : ‖Complex.Gamma (1 - s)‖ ≤ max D0 0 := hG1.trans hGn
    rw [inv_Gamma_eq s hsin, norm_div, norm_mul]
    have hsinb : ‖Complex.sin ((Real.pi:ℂ) * s)‖ ≤ Real.exp (Real.pi * |s.im|) := by
      have := norm_sin_le_exp_im ((Real.pi:ℂ) * s)
      rwa [show ((Real.pi:ℂ) * s).im = Real.pi * s.im by
            simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im],
          abs_mul, abs_of_pos Real.pi_pos] at this
    have hpinorm : ‖(Real.pi:ℂ)‖ = Real.pi := Complex.norm_of_nonneg Real.pi_pos.le
    rw [hpinorm]
    have hexp1 : (1:ℝ) ≤ Real.exp (Real.pi * |s.im|) := Real.one_le_exp (by positivity)
    calc ‖Complex.Gamma (1 - s)‖ * ‖Complex.sin ((Real.pi:ℂ) * s)‖ / Real.pi
        ≤ (max D0 0) * Real.exp (Real.pi * |s.im|) / Real.pi := by
          apply div_le_div_of_nonneg_right _ Real.pi_pos.le
          exact mul_le_mul hGbound hsinb (norm_nonneg _) (le_max_right _ _)
      _ = D * Real.exp (Real.pi * |s.im|) := by ring
  have hK : IsCompact ((fun p : ℝ × ℝ => (p.1:ℂ) + (p.2:ℂ) * Complex.I) ''
      (Set.Icc a b ×ˢ Set.Icc (-1:ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn
    (Complex.differentiable_one_div_Gamma.continuous.norm.continuousOn)
  refine ⟨max (max C0 D) 0, Real.pi, le_max_right _ _, Real.pi_pos.le, ?_⟩
  intro s hs
  have hexp1 : (1:ℝ) ≤ Real.exp (Real.pi * |s.im|) := Real.one_le_exp (by positivity)
  by_cases ht : |s.im| ≤ 1
  · have hmem : s ∈ (fun p : ℝ × ℝ => (p.1:ℂ) + (p.2:ℂ) * Complex.I) ''
        (Set.Icc a b ×ˢ Set.Icc (-1:ℝ) 1) := by
      refine ⟨(s.re, s.im), ⟨hs, ?_⟩, ?_⟩
      · rw [Set.mem_Icc]; exact abs_le.mp ht
      · exact Complex.re_add_im s
    have hb := hC0 s hmem
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hb
    calc ‖(Complex.Gamma s)⁻¹‖ ≤ C0 := hb
      _ ≤ max (max C0 D) 0 := le_trans (le_max_left _ _) (le_max_left _ _)
      _ ≤ max (max C0 D) 0 * Real.exp (Real.pi * |s.im|) :=
          le_mul_of_one_le_right (le_max_right _ _) hexp1
  · rw [not_le] at ht
    have hb := hlarge s hs ht.le
    calc ‖(Complex.Gamma s)⁻¹‖ ≤ D * Real.exp (Real.pi * |s.im|) := hb
      _ ≤ max (max C0 D) 0 * Real.exp (Real.pi * |s.im|) :=
          mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _))
            (Real.exp_nonneg _)

theorem inverse_Gammaℂ_strip_exp_bound (a b : ℝ) (r : ℕ) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧
      ∀ s : ℂ, s.re ∈ Set.Icc a b →
        ‖(Complex.Gammaℂ s)⁻¹‖ ^ r ≤ C * Real.exp (A * |s.im|) := by
  obtain ⟨C, A, hC, hA, hbound⟩ := inverse_Gamma_strip_bound a b
  have hbase1 : (1:ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hbasenn : (0:ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  refine ⟨(C * (2 * Real.pi) ^ (max a b)) ^ r, (r:ℝ) * A,
    pow_nonneg (mul_nonneg hC (Real.rpow_nonneg hbasenn _)) r,
    mul_nonneg (Nat.cast_nonneg r) hA, ?_⟩
  intro s hs
  have hkey : (Complex.Gammaℂ s)⁻¹
      = (1/2 : ℂ) * (2 * (Real.pi : ℂ)) ^ s * (Complex.Gamma s)⁻¹ := by
    rw [Complex.Gammaℂ_def, mul_inv, mul_inv, Complex.cpow_neg, inv_inv]
    ring_nf
  have hnorm : ‖(Complex.Gammaℂ s)⁻¹‖ ≤ C * (2 * Real.pi) ^ (max a b) * Real.exp (A * |s.im|) := by
    rw [hkey, norm_mul, norm_mul]
    have hhalf : ‖(1/2 : ℂ)‖ = 1/2 := by
      rw [show (1/2 : ℂ) = (((1/2 : ℝ)) : ℂ) by norm_num]
      exact Complex.norm_of_nonneg (by norm_num)
    have hcpow : ‖(2 * (Real.pi : ℂ)) ^ s‖ = (2 * Real.pi) ^ s.re := by
      rw [show (2 * (Real.pi:ℂ)) = ((2*Real.pi:ℝ):ℂ) by push_cast; ring]
      exact norm_cpow_eq_rpow_re_of_pos (by positivity) s
    have hle : (2 * Real.pi) ^ s.re ≤ (2 * Real.pi) ^ (max a b) :=
      Real.rpow_le_rpow_of_exponent_le hbase1 (hs.2.trans (le_max_right _ _))
    rw [hhalf, hcpow]
    calc (1/2) * (2 * Real.pi) ^ s.re * ‖(Complex.Gamma s)⁻¹‖
        ≤ (1/2) * (2 * Real.pi) ^ (max a b) * (C * Real.exp (A * |s.im|)) := by
          apply mul_le_mul
          · apply mul_le_mul_of_nonneg_left hle (by norm_num)
          · exact hbound s hs
          · exact norm_nonneg _
          · positivity
      _ ≤ (2 * Real.pi) ^ (max a b) * (C * Real.exp (A * |s.im|)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_of_le_one_left (by positivity)
          norm_num
      _ = C * (2 * Real.pi) ^ (max a b) * Real.exp (A * |s.im|) := by ring
  calc ‖(Complex.Gammaℂ s)⁻¹‖ ^ r
      ≤ (C * (2 * Real.pi) ^ (max a b) * Real.exp (A * |s.im|)) ^ r :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm r
    _ = (C * (2 * Real.pi) ^ (max a b)) ^ r * Real.exp (A * |s.im|) ^ r := by rw [mul_pow]
    _ = (C * (2 * Real.pi) ^ (max a b)) ^ r * Real.exp (((r:ℝ) * A) * |s.im|) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring_nf

end DedekindZetaZeroFree.LargeSieve.Vendor

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.NonprincipalHeckeSummation
section











section

noncomputable section
open scoped NumberField Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve.NonprincipalPoisson

private lemma cpow_strip_bound (Y : ℝ) (hY : 0 < Y) (c a b : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, s.re ∈ Set.Icc a b →
      ‖(Y : ℂ) ^ ((c : ℂ) * s)‖ ≤ B := by
  have hd : Differentiable ℂ (fun s : ℂ => (Y : ℂ) ^ ((c : ℂ) * s)) :=
    ((differentiable_id.const_mul (c : ℂ))).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hY.ne'))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hd.continuous.comp Complex.continuous_ofReal).norm.continuousOn)
  refine ⟨max B 0, le_max_right _ _, fun s hs => ?_⟩
  have he : ‖(Y : ℂ) ^ ((c : ℂ) * s)‖ =
      ‖(Y : ℂ) ^ ((c : ℂ) * (s.re : ℂ))‖ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY,
      Complex.norm_cpow_eq_rpow_re_of_pos hY]
    simp
  rw [he]
  have hb := hB s.re hs
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hb
  exact hb.trans (le_max_left _ _)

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

def mellinIntegrand {F : Type} [Field F] [NumberField F]
    {m : Ideal (𝓞 F)} {η : DedekindZetaZeroFree.RayClassCharacter F m}
    (w : EntireHeckeWitness η) (h : ℝ → ℂ) (X : ℝ) (s : ℂ) : ℂ :=
  w.Λ s *
    ((((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) ^ (-s / 2)) *
    ((Complex.Gammaℂ s)⁻¹) ^ (NumberField.InfinitePlace.nrComplexPlaces F - 1) *
    Vendor.originMellinQ h s * (X : ℂ) ^ s

theorem mellinIntegrand_regularity
    {F : Type} [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F m) (w : EntireHeckeWitness η)
    (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h) (hcompact : HasCompactSupport h)
    (X : ℝ) (hX : 0 < X) (a b : ℝ) :
    Differentiable ℂ (mellinIntegrand w h X) ∧
      ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧
        ∀ (σ t : ℝ), σ ∈ Set.Icc a b → 1 ≤ |t| →
          ‖mellinIntegrand w h X ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C * Real.exp (A * (1 + |t|) ^ (3 / 2 : ℝ)) := by
  let Y : ℝ := (|NumberField.discr F| : ℤ) * (Ideal.absNorm m : ℝ)
  have hY : 0 < Y := by
    dsimp [Y]
    apply mul_pos
    · exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero F)
    · exact_mod_cast Nat.pos_of_ne_zero (fun h0 => hm (Ideal.absNorm_eq_zero_iff.mp h0))
  have hcast : (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) = (Y : ℂ) := by
    dsimp [Y]; simp only [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_natCast]
  constructor
  · unfold mellinIntegrand
    rw [hcast]
    exact (((w.differentiable.mul
      (((differentiable_id.neg).div_const 2).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hY.ne')))).mul
      (Complex.differentiable_Gammaℂ_inv.pow _)).mul
      (Vendor.originMellinQ_differentiable h hh hcompact)).mul
      (differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hX.ne')))
  · by_cases hab : a ≤ b
    swap
    · refine ⟨0, 0, le_rfl, le_rfl, fun σ t hσ ht => ?_⟩
      exact (hab (hσ.1.trans hσ.2)).elim
    obtain ⟨B, hB, hboundB⟩ := cpow_strip_bound Y hY (-1 / 2) a b
    obtain ⟨E, hE, hboundE⟩ := cpow_strip_bound X hX 1 a b
    obtain ⟨G, A, hG, hA, hboundG⟩ :=
      Vendor.inverse_Gammaℂ_strip_exp_bound a b
        (NumberField.InfinitePlace.nrComplexPlaces F - 1 + 1)
    obtain ⟨H, hH, hboundH⟩ :=
      Vendor.Gammaℂ_mul_originMellinQ_rapid_decay h hh hcompact a b hab 0
    obtain ⟨L, hboundL⟩ := w.growth (1 / 2) (by norm_num)
    let R : ℝ := 1 + |a| + |b|
    have hR : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg a, abs_nonneg b]
    have hR0 : 0 ≤ R := le_trans zero_le_one hR
    refine ⟨max L 0 * B * G * H * E, R ^ (3 / 2 : ℝ) + A, by positivity,
      by positivity, ?_⟩
    intro σ t hσ ht
    let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hsre : s.re = σ := by simp [s]
    have hsim : s.im = t := by simp [s]
    have hsmem : s.re ∈ Set.Icc a b := by rwa [hsre]
    have hg0 : Complex.Gammaℂ s ≠ 0 := Gammaℂ_ne_zero_of_im_ne_zero (by
      rw [hsim]; intro h0; simp [h0] at ht; linarith)
    have hsource : ‖Vendor.originMellinQ h s‖ ≤ ‖(Complex.Gammaℂ s)⁻¹‖ * H := by
      have heq : Vendor.originMellinQ h s = (Complex.Gammaℂ s)⁻¹ *
          (Complex.Gammaℂ s * Vendor.originMellinQ h s) := by
        rw [← mul_assoc, inv_mul_cancel₀ hg0, one_mul]
      rw [heq, norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa [s] using hboundH σ t hσ.1 hσ.2 ht
    have hnorms : ‖s‖ ≤ R * (1 + |t|) := by
      have habs : |σ| ≤ |a| + |b| := by
        rw [abs_le]
        constructor
        · linarith [neg_abs_le a, hσ.1, abs_nonneg b]
        · linarith [le_abs_self b, hσ.2, abs_nonneg a]
      have hn := Complex.norm_le_abs_re_add_abs_im s
      rw [hsre, hsim] at hn
      have : |a| + |b| + |t| ≤ R * (1 + |t|) := by
        dsimp [R]; nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg t]
      exact (hn.trans (by linarith : |σ| + |t| ≤ |a| + |b| + |t|)).trans this
    have hu : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
    have hup : |t| ≤ (1 + |t|) ^ (3 / 2 : ℝ) := by
      calc |t| ≤ 1 + |t| := by linarith
        _ = (1 + |t|) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 + |t|) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hu (by norm_num)
    have hpower : ‖s‖ ^ (3 / 2 : ℝ) ≤ R ^ (3 / 2 : ℝ) * (1 + |t|) ^ (3 / 2 : ℝ) := by
      calc ‖s‖ ^ (3 / 2 : ℝ) ≤ (R * (1 + |t|)) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) hnorms (by norm_num)
        _ = _ := Real.mul_rpow hR0 (by positivity)
    have hL : ‖w.Λ s‖ ≤ max L 0 *
        Real.exp (R ^ (3 / 2 : ℝ) * (1 + |t|) ^ (3 / 2 : ℝ)) := by
      have hL0 : ‖w.Λ s‖ ≤ L * Real.exp (‖s‖ ^ (3 / 2 : ℝ)) := by
        convert hboundL s using 1 <;> norm_num
      exact hL0.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hpower)
        (Real.exp_nonneg _) (le_max_right _ _))
    have hB' : ‖(Y : ℂ) ^ (-s / 2)‖ ≤ B := by
      convert hboundB s hsmem using 1 <;> congr 2 <;> push_cast <;> ring
    have hE' : ‖(X : ℂ) ^ s‖ ≤ E := by simpa using hboundE s hsmem
    have hG' := hboundG s hsmem
    rw [hsim] at hG'
    have hsmall : ‖(Complex.Gammaℂ s)⁻¹‖ ^ (NumberField.InfinitePlace.nrComplexPlaces F - 1) *
        ‖Vendor.originMellinQ h s‖ ≤ G * Real.exp (A * |t|) * H := by
      calc _ ≤ ‖(Complex.Gammaℂ s)⁻¹‖ ^ (NumberField.InfinitePlace.nrComplexPlaces F - 1) *
            (‖(Complex.Gammaℂ s)⁻¹‖ * H) :=
          mul_le_mul_of_nonneg_left hsource (by positivity)
        _ = ‖(Complex.Gammaℂ s)⁻¹‖ ^ (NumberField.InfinitePlace.nrComplexPlaces F - 1 + 1) * H := by
          rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hG' hH.le
    have hprod : ‖mellinIntegrand w h X s‖ ≤
        (max L 0 * Real.exp (R ^ (3 / 2 : ℝ) * (1 + |t|) ^ (3 / 2 : ℝ))) *
          B * (G * Real.exp (A * |t|) * H) * E := by
      unfold mellinIntegrand
      rw [hcast, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
      rw [mul_assoc (‖w.Λ s‖ * _) _ _]
      apply mul_le_mul _ hE' (norm_nonneg _) (by positivity)
      exact mul_le_mul (mul_le_mul hL hB' (norm_nonneg _) (by positivity))
        hsmall (by positivity) (by positivity)
    calc ‖mellinIntegrand w h X s‖ ≤ _ := hprod
      _ = (max L 0 * B * G * H * E) *
          Real.exp (R ^ (3 / 2 : ℝ) * (1 + |t|) ^ (3 / 2 : ℝ) + A * |t|) := by
        rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_left hup hA
        nlinarith)) (by positivity)

end DedekindZetaZeroFree.LargeSieve.NonprincipalPoisson

end

end

section

noncomputable section
open scoped NumberField Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve.NonprincipalPoisson

private lemma reflection_powers (D q X : ℝ) (hD : 0 < D) (hq : 0 < q)
    (hX : 0 < X) (s : ℂ) :
    ((D : ℂ) * (q : ℂ)) ^ (s / 2) *
      ((D : ℂ) * (q : ℂ)) ^ (-(1 - s) / 2) * (X : ℂ) ^ (1 - s) =
    ((X : ℂ) / (Real.sqrt q : ℂ)) * (D : ℂ) ^ (s - 1 / 2) *
      ((X / q : ℝ) : ℂ) ^ (-s) := by
  have hDq : (D : ℂ) * (q : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hD.ne') (Complex.ofReal_ne_zero.mpr hq.ne')
  have hqne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hXne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have hhalf : (q : ℂ) ^ (-(1 / 2 : ℂ)) = (Real.sqrt q : ℂ)⁻¹ := by
    rw [Complex.cpow_neg, Real.sqrt_eq_rpow, Complex.ofReal_cpow hq.le]
    norm_num
  rw [← Complex.cpow_add _ _ hDq,
    show s / 2 + -(1 - s) / 2 = s - 1 / 2 by ring,
    Complex.mul_cpow_ofReal_nonneg hD.le hq.le,
    show (1 - s : ℂ) = 1 + -s by ring,
    Complex.cpow_add _ _ hXne, Complex.cpow_one,
    show (s - 1 / 2 : ℂ) = s + -(1 / 2) by ring,
    Complex.cpow_add _ _ hqne, hhalf, Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg hX.le hq.le,
    Complex.cpow_neg (q : ℂ) s]
  simp only [div_inv_eq_mul, div_eq_mul_inv, inv_inv]
  ring

private lemma reflected_integrand_eq
    {F : Type} [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F m) (w : EntireHeckeWitness η)
    (h : ℝ → ℂ) (X : ℝ) (hX : 0 < X) (s : ℂ) (hs : 1 < s.re) :
    mellinIntegrand w h X (1 - s) =
      (w.W * (X : ℂ) / (Real.sqrt (Ideal.absNorm m : ℝ) : ℂ)) *
        (B ((|NumberField.discr F| : ℤ) : ℝ)
          (NumberField.InfinitePlace.nrComplexPlaces F) h s *
        ((X / (Ideal.absNorm m : ℝ) : ℝ) : ℂ) ^ (-s) *
        idealCoefficientLSeries (fun I => (starRingEnd ℂ) (η I)) s) := by
  have hD : 0 < ((|NumberField.discr F| : ℤ) : ℝ) := by
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero F)
  have hq : 0 < (Ideal.absNorm m : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using hm)
  have hL : w.Λdual s = heckeCompletionFactor F m s *
      idealCoefficientLSeries (fun I => (starRingEnd ℂ) (η I)) s := by
    rw [← (w.hasSum_dual s hs).tsum_eq, tsum_mul_left, idealCoefficientLSeries]
    congr 1
    have hT := tsum_subtype ({I : Ideal (𝓞 F) | I ≠ ⊥})
      (fun I => (starRingEnd ℂ) (η I) * (Ideal.absNorm I : ℂ) ^ (-s))
    calc
      _ = ∑' I : Ideal (𝓞 F), ({I : Ideal (𝓞 F) | I ≠ ⊥}).indicator
          (fun J => (starRingEnd ℂ) (η J) * (Ideal.absNorm J : ℂ) ^ (-s)) I := by
        apply tsum_congr
        intro I
        by_cases hI : I = ⊥
        · simp [Set.indicator, hI, RayOperations.map_bot]
        · simp [Set.indicator, hI]
      _ = _ := hT.symm
  rw [mellinIntegrand, w.functionalEquation,
    show (1 - (1 - s) : ℂ) = s by ring, hL, heckeCompletionFactor, B]
  have hp := reflection_powers ((|NumberField.discr F| : ℤ) : ℝ)
    (Ideal.absNorm m : ℝ) X hD hq hX s
  simp only [Complex.ofReal_intCast, Complex.ofReal_natCast] at hp ⊢
  calc
    _ = w.W *
        ((((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) ^ (s / 2) *
          (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) ^ (-(1 - s) / 2) *
          (X : ℂ) ^ (1 - s)) *
        (Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F *
          (Complex.Gammaℂ (1 - s))⁻¹ ^ (NumberField.InfinitePlace.nrComplexPlaces F - 1) *
          Vendor.originMellinQ h (1 - s)) *
        idealCoefficientLSeries (fun I => (starRingEnd ℂ) (η I)) s := by ring
    _ = _ := by rw [hp]; ring

theorem mellinIntegrand_reflection_dual
    {F : Type} [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F m) (w : EntireHeckeWitness η)
    (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h) (hcompact : HasCompactSupport h)
    (X : ℝ) (hX : 0 < X) (c : ℝ) (hc : 1 < c) :
    let q : ℝ := Ideal.absNorm m
    let D : ℝ := ((|NumberField.discr F| : ℤ) : ℝ)
    let r : ℕ := NumberField.InfinitePlace.nrComplexPlaces F
    Complex.VerticalIntegrable (mellinIntegrand w h X) (1 - c) ∧
      Summable (fun I : Ideal (𝓞 F) =>
        ‖if I = ⊥ then 0 else (starRingEnd ℂ) (η I) *
          fieldTransform D r h (X * (Ideal.absNorm I : ℝ) / q)‖) ∧
      Summable (fun I : Ideal (𝓞 F) =>
        if I = ⊥ then 0 else (starRingEnd ℂ) (η I) *
          fieldTransform D r h (X * (Ideal.absNorm I : ℝ) / q)) ∧
      Vendor.verticalIntegral (1 - c) (mellinIntegrand w h X) =
        (w.W * (X : ℂ) / (Real.sqrt q : ℂ)) *
          ∑' I : Ideal (𝓞 F),
            if I = ⊥ then 0 else (starRingEnd ℂ) (η I) *
              fieldTransform D r h (X * (Ideal.absNorm I : ℝ) / q) := by
  dsimp only
  let q : ℝ := Ideal.absNorm m
  let D : ℝ := ((|NumberField.discr F| : ℤ) : ℝ)
  let r : ℕ := NumberField.InfinitePlace.nrComplexPlaces F
  let a : Ideal (𝓞 F) → ℂ := fun I => (starRingEnd ℂ) (η I)
  let G : ℂ → ℂ := fun s => B D r h s * ((X / q : ℝ) : ℂ) ^ (-s) *
    idealCoefficientLSeries a s
  let k : ℂ := w.W * (X : ℂ) / (Real.sqrt q : ℂ)
  have hq : 0 < q := by
    dsimp [q]
    exact_mod_cast Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using hm)
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero F)
  have hr : 1 ≤ r := by
    have hfin := NumberField.IsTotallyComplex.finrank (K := F)
    have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
    dsimp [r]
    omega
  have hc0 : 0 < c := lt_trans zero_lt_one hc
  have ha0 : a ⊥ = 0 := by simp [a, RayOperations.map_bot]
  have ha : ∀ I, ‖a I‖ ≤ 1 := by
    intro I
    simpa [a] using RayOperations.norm_le_one η I
  have hB : Complex.VerticalIntegrable (B D r h) c := by
    simpa [Complex.VerticalIntegrable] using
      B_inverse_integrable D r h hD hr hh hcompact c 1 hc0 zero_lt_one
  have hT : ∀ x : ℝ, 0 < x → fieldTransform D r h x = mellinInv c (B D r h) x := by
    intro x hx
    rw [fieldTransform, if_pos hx]
    exact (B_mellinInv_eq D r h hD hr hh hcompact c x hc0 hx).symm
  obtain ⟨hnorm, hsum, hG, hdual⟩ :=
    idealMellin_dual_interchange a ha0 ha (B D r h) (fieldTransform D r h)
      hc hX hq hB hT
  have hline : ∀ t : ℝ, mellinIntegrand w h X (1 - ((c : ℂ) + t * Complex.I)) =
      k * G ((c : ℂ) + t * Complex.I) := by
    intro t
    exact reflected_integrand_eq m hm η w h X hX _ (by simpa using hc)
  have hleft : Complex.VerticalIntegrable (mellinIntegrand w h X) (1 - c) := by
    have hint := (hG.const_mul k).comp_neg
    apply hint.congr
    filter_upwards [] with t
    change k * G ((c : ℂ) + (-t : ℝ) * Complex.I) =
      mellinIntegrand w h X (((1 - c : ℝ) : ℂ) + t * Complex.I)
    rw [← hline (-t)]
    congr 1
    push_cast
    ring
  let f : Ideal (𝓞 F) → ℂ := fun I => a I * fieldTransform D r h
    (X * (Ideal.absNorm I : ℝ) / q)
  have hsumAll : Summable (fun I : Ideal (𝓞 F) => if I = ⊥ then 0 else f I) := by
    have hs : Summable (({I : Ideal (𝓞 F) | I ≠ ⊥}).indicator f) :=
      summable_subtype_iff_indicator.mp hsum
    exact hs.congr fun I => by by_cases hI : I = ⊥ <;> simp [Set.indicator, hI]
  have hnormAll : Summable (fun I : Ideal (𝓞 F) => ‖if I = ⊥ then 0 else f I‖) := by
    have hs : Summable (({I : Ideal (𝓞 F) | I ≠ ⊥}).indicator (fun I => ‖f I‖)) :=
      summable_subtype_iff_indicator.mp hnorm
    exact hs.congr fun I => by by_cases hI : I = ⊥ <;> simp [Set.indicator, hI]
  have htsum : (∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥}, f I.val) =
      ∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else f I := by
    exact (tsum_subtype ({I : Ideal (𝓞 F) | I ≠ ⊥}) f).trans
      (tsum_congr fun I => by by_cases hI : I = ⊥ <;> simp [Set.indicator, hI])
  refine ⟨hleft, hnormAll, hsumAll, ?_⟩
  rw [← Vendor.verticalIntegral_one_sub c]
  have heq : Vendor.verticalIntegral c (fun s => mellinIntegrand w h X (1 - s)) =
      Vendor.verticalIntegral c (fun s => k * G s) := by
    unfold Vendor.verticalIntegral
    congr 1
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hline)
  rw [heq, Vendor.verticalIntegral_const_mul c k G hG, hdual, htsum]

end DedekindZetaZeroFree.LargeSieve.NonprincipalPoisson

end

end

section

noncomputable section
open scoped NumberField Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve.NonprincipalPoisson

theorem mellinIntegrand_source_line
    {F : Type} [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F m) (w : EntireHeckeWitness η)
    (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h) (hcompact : HasCompactSupport h)
    (X : ℝ) (hX : 0 < X) (σ : ℝ) (hσ : 1 < σ) :
    Complex.VerticalIntegrable (mellinIntegrand w h X) σ ∧
      (∑ᶠ I : Ideal (𝓞 F), idealMellinWeight η.toFun h X I) =
        Vendor.verticalIntegral σ (mellinIntegrand w h X) := by
  have ha0 : η.toFun ⊥ = 0 := by
    exact (η.eq_zero_iff' ⊥).mpr (Or.inl rfl)
  have ha : ∀ I : Ideal (𝓞 F), ‖η.toFun I‖ ≤ 1 :=
    RayOperations.norm_le_one η
  have heq : ∀ s : ℂ, 1 < s.re → mellinIntegrand w h X s =
      mellin h s * (X : ℂ) ^ s * idealCoefficientLSeries η.toFun s := by
    intro s hs
    have hD : (((|NumberField.discr F| : ℤ) : ℂ) *
        (Ideal.absNorm m : ℂ)) ≠ 0 := by
      refine mul_ne_zero ?_ ?_
      · exact_mod_cast (abs_pos.mpr (NumberField.discr_ne_zero F)).ne'
      · exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr hm)
    have hG : Complex.Gammaℂ s ≠ 0 := by
      rw [Complex.Gammaℂ_def]
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_)
        (Complex.Gamma_ne_zero_of_re_pos (by linarith))
      exact Complex.cpow_ne_zero_iff.mpr (Or.inl
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
    have hr : 1 ≤ NumberField.InfinitePlace.nrComplexPlaces F := by
      have hfin := NumberField.IsTotallyComplex.finrank (K := F)
      have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
      omega
    have hAD :
        ((((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) ^ (-s / 2)) *
        ((((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) ^ (s / 2)) = 1 := by
      rw [← Complex.cpow_add _ _ hD, show -s / 2 + s / 2 = 0 by ring,
        Complex.cpow_zero]
    have hBC : (Complex.Gammaℂ s)⁻¹ ^ (NumberField.InfinitePlace.nrComplexPlaces F - 1) *
        Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F =
        Complex.Gammaℂ s := by
      obtain ⟨n, hn⟩ : ∃ n, NumberField.InfinitePlace.nrComplexPlaces F = n + 1 :=
        ⟨NumberField.InfinitePlace.nrComplexPlaces F - 1,
          (Nat.succ_pred_eq_of_pos hr).symm⟩
      rw [hn, Nat.add_sub_cancel, pow_succ, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ hG, one_pow, one_mul]
    have hL : (∑' I : Ideal (𝓞 F), η.toFun I * (Ideal.absNorm I : ℂ) ^ (-s)) =
        idealCoefficientLSeries η.toFun s := by
      symm
      unfold idealCoefficientLSeries
      apply tsum_subtype_eq_of_support_subset (s := {I : Ideal (𝓞 F) | I ≠ ⊥})
        (f := fun I : Ideal (𝓞 F) => η.toFun I * (Ideal.absNorm I : ℂ) ^ (-s))
      intro I hI
      change I ≠ ⊥
      intro hbot
      subst I
      simpa [Function.mem_support, ha0] using hI
    have hΛ : w.Λ s = heckeCompletionFactor F m s * idealCoefficientLSeries η.toFun s := by
      rw [← (w.hasSum s hs).tsum_eq, tsum_mul_left, hL]
    have hGQ := Vendor.Gammaℂ_mul_originMellinQ_eq_mellin h hh hcompact s
      (show 0 < s.re by linarith)
    rw [mellinIntegrand, hΛ, heckeCompletionFactor]
    calc
      _ = (Vendor.originMellinQ h s * (X : ℂ) ^ s) *
          (((((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) ^ (-s / 2)) *
            ((((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) ^ (s / 2))) *
          ((Complex.Gammaℂ s)⁻¹ ^ (NumberField.InfinitePlace.nrComplexPlaces F - 1) *
            Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F) *
          idealCoefficientLSeries η.toFun s := by ring
      _ = mellin h s * (X : ℂ) ^ s * idealCoefficientLSeries η.toFun s := by
        rw [hAD, hBC]
        calc
          _ = (Complex.Gammaℂ s * Vendor.originMellinQ h s) * (X : ℂ) ^ s *
              idealCoefficientLSeries η.toFun s := by ring
          _ = _ := by rw [hGQ]
  have hline : ∀ t : ℝ, mellinIntegrand w h X ((σ : ℂ) + t * Complex.I) =
      mellin h ((σ : ℂ) + t * Complex.I) * (X : ℂ) ^ ((σ : ℂ) + t * Complex.I) *
        idealCoefficientLSeries η.toFun ((σ : ℂ) + t * Complex.I) := by
    intro t
    exact heq _ (by simpa using hσ)
  refine ⟨?_, ?_⟩
  · exact (idealMellin_verticalIntegrable η.toFun ha0 ha hh hcompact hX hσ).congr
      (Filter.Eventually.of_forall fun t => (hline t).symm)
  · rw [idealMellin_finsum_eq_verticalIntegral η.toFun ha0 ha hh hcompact hX hσ]
    unfold Vendor.verticalIntegral
    congr 1
    apply MeasureTheory.integral_congr_ae
    exact Filter.Eventually.of_forall fun t => (hline t).symm

end DedekindZetaZeroFree.LargeSieve.NonprincipalPoisson

end

end

section

noncomputable section
open scoped NumberField Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve

theorem nonprincipalPoisson_of_witness
    {F : Type} [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F m) (w : EntireHeckeWitness η) :
    let q : ℝ := Ideal.absNorm m
    let D : ℝ := ((|NumberField.discr F| : ℤ) : ℝ)
    let r : ℕ := NumberField.InfinitePlace.nrComplexPlaces F
    ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
      ∀ X : ℝ, 0 < X →
        Summable (fun I : Ideal (𝓞 F) =>
          ‖if I = ⊥ then 0 else (starRingEnd ℂ) (η I) *
            fieldTransform D r h (X * (Ideal.absNorm I : ℝ) / q)‖) ∧
        Summable (fun I : Ideal (𝓞 F) =>
          if I = ⊥ then 0 else (starRingEnd ℂ) (η I) *
            fieldTransform D r h (X * (Ideal.absNorm I : ℝ) / q)) ∧
        (∑ᶠ I : Ideal (𝓞 F), idealMellinWeight η.toFun h X I) =
          (w.W * (X : ℂ) / (Real.sqrt q : ℂ)) *
            ∑' I : Ideal (𝓞 F),
              if I = ⊥ then 0 else (starRingEnd ℂ) (η I) *
                fieldTransform D r h (X * (Ideal.absNorm I : ℝ) / q) := by
  dsimp only
  intro h hh hcompact X hX
  obtain ⟨hright, hsource⟩ :=
    NonprincipalPoisson.mellinIntegrand_source_line hF m hm η w h hh hcompact
      X hX 2 (by norm_num)
  obtain ⟨hleft, habs, hsum, hdual⟩ :=
    NonprincipalPoisson.mellinIntegrand_reflection_dual hF m hm η w h hh hcompact
      X hX (3 / 2) (by norm_num)
  have hline : (1 - (3 / 2 : ℝ)) = -1 / 2 := by norm_num
  rw [hline] at hleft hdual
  obtain ⟨hhol, hgrowth⟩ :=
    NonprincipalPoisson.mellinIntegrand_regularity hF m hm η w h hh hcompact
      X hX (-1 / 2) 2
  have hshift := Vendor.integral_eq_of_subquadratic_strip_growth
    (a := -1 / 2) (b := 2) (by norm_num)
    (NonprincipalPoisson.mellinIntegrand w h X)
    (fun s _ _ => hhol s) hleft hright hgrowth
  exact ⟨habs, hsum, hsource.trans (hshift.symm.trans hdual)⟩

end DedekindZetaZeroFree.LargeSieve

end

end

section

noncomputable section
open scoped NumberField Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve

theorem nonprincipalPoisson
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (hprim : η.IsPrimitive) (hnonprincipal : ¬ η.IsPrincipal) :
    let q : ℝ := Ideal.absNorm m
    let D : ℝ := ((|NumberField.discr F| : ℤ) : ℝ)
    let r : ℕ := NumberField.InfinitePlace.nrComplexPlaces F
    ∃ W : ℂ, ‖W‖ = 1 ∧
      ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
        ∀ X : ℝ, 0 < X →
          Summable (fun I : Ideal (𝓞 F) =>
            ‖if I = ⊥ then 0 else (starRingEnd ℂ) (η I) *
              fieldTransform D r h (X * (Ideal.absNorm I : ℝ) / q)‖) ∧
          Summable (fun I : Ideal (𝓞 F) =>
            if I = ⊥ then 0 else (starRingEnd ℂ) (η I) *
              fieldTransform D r h (X * (Ideal.absNorm I : ℝ) / q)) ∧
          (∑ᶠ I : Ideal (𝓞 F), idealMellinWeight η.toFun h X I) =
            (W * (X : ℂ) / (Real.sqrt q : ℂ)) *
              ∑' I : Ideal (𝓞 F),
                if I = ⊥ then 0 else (starRingEnd ℂ) (η I) *
                  fieldTransform D r h (X * (Ideal.absNorm I : ℝ) / q) := by
  obtain ⟨w⟩ := exists_entireHeckeWitness hF hm η hprim hnonprincipal
  exact ⟨w.W, w.norm_W, nonprincipalPoisson_of_witness hF m hm η w⟩

end DedekindZetaZeroFree.LargeSieve

end

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.DyadicLengthBounds
section







/-
https://github.com/openai/math
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: lean/OAI/NumberTheory/DirichletL/QuadraticSieve/DyadicColumns.lean.
-/

open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.Vendor

theorem dyadicLength_cover (X : ℝ) : X ≤ (2 : ℝ) ^ dyadicLength X := by
  rcases lt_or_ge X 1 with hX | hX
  · exact (le_of_lt hX).trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
    have hq : Real.log X / Real.log 2 ≤ (dyadicLength X : ℝ) := by
      rw [dyadicLength]; exact Nat.le_ceil _
    have h1 : Real.log X ≤ (dyadicLength X : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).1 hq
    have h2 : Real.log X ≤ Real.log ((2 : ℝ) ^ dyadicLength X) := by
      rw [Real.log_pow]; exact h1
    calc X = Real.exp (Real.log X) := (Real.exp_log hX0).symm
      _ ≤ Real.exp (Real.log ((2 : ℝ) ^ dyadicLength X)) := Real.exp_le_exp.2 h2
      _ = (2 : ℝ) ^ dyadicLength X := Real.exp_log (by positivity)

theorem pow_lt_of_lt_dyadicLength {X : ℝ} (hX : 1 ≤ X) {k : ℕ}
    (hk : k < dyadicLength X) : (2 : ℝ) ^ k < X := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hkq : (k : ℝ) < Real.log X / Real.log 2 := by
    rw [dyadicLength] at hk; exact (Nat.lt_ceil).1 hk
  have hkl : (k : ℝ) * Real.log 2 < Real.log X := (lt_div_iff₀ hlog2).1 hkq
  have hlog : Real.log ((2 : ℝ) ^ k) < Real.log X := by
    rw [Real.log_pow]; exact hkl
  exact (Real.log_lt_log_iff (by positivity) hX0).1 hlog

theorem dyadicLength_small_power_constant_pos {η : ℝ} (hη : 0 < η) :
    0 < 2 + 1 / (η * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h : 0 < η * Real.log 2 := mul_pos hη hlog2
  have := one_div_pos.2 h
  linarith

theorem dyadicLength_small_power {η X : ℝ} (hη : 0 < η) (hX : 1 ≤ X) :
    (dyadicLength X + 1 : ℝ) ≤ (2 + 1 / (η * Real.log 2)) * X ^ η := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hXη : 1 ≤ X ^ η := Real.one_le_rpow hX hη.le
  have hq0 : 0 ≤ Real.log X / Real.log 2 :=
    div_nonneg (Real.log_nonneg hX) hlog2.le
  have hceil : (dyadicLength X : ℝ) < Real.log X / Real.log 2 + 1 := by
    rw [dyadicLength]; exact Nat.ceil_lt_add_one hq0
  have hlog_le : Real.log X ≤ X ^ η / η := Real.log_le_rpow_div hX0.le hη
  have hdiv : Real.log X / Real.log 2 ≤ X ^ η / (η * Real.log 2) := by
    have := div_le_div_of_nonneg_right hlog_le hlog2.le
    rwa [div_div] at this
  have hfinal : X ^ η / (η * Real.log 2) + 2 * X ^ η
      = (2 + 1 / (η * Real.log 2)) * X ^ η := by
    have hne : η * Real.log 2 ≠ 0 := ne_of_gt (mul_pos hη hlog2)
    field_simp
    ring
  calc (dyadicLength X + 1 : ℝ) = (dyadicLength X : ℝ) + 1 := by push_cast; ring
    _ ≤ X ^ η / (η * Real.log 2) + 2 * X ^ η := by linarith
    _ = (2 + 1 / (η * Real.log 2)) * X ^ η := hfinal

end DedekindZetaZeroFree.LargeSieve.Vendor

end

-- Begin source: DedekindZetaZeroFree.Analysis.LocalDivisorExponentialBounds
section






namespace DedekindZetaZeroFree.LargeSieve.Vendor

theorem exists_local_exponential_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ k : ℕ,
      ((k : ℝ) + 1) ≤ B * (2 : ℝ) ^ (ε * (k : ℝ)) := by
  set r : ℝ := (2 : ℝ) ^ (-ε) with hrdef
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hrpos : 0 < r := by
    rw [hrdef]; exact Real.rpow_pos_of_pos h2 _
  have hrlt : r < 1 := by
    rw [hrdef, Real.rpow_neg h2.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hε)
  have hnorm : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hrpos]; exact hrlt
  have hbase := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hnorm
  have hsum : HasSum (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) (1 / (1 - r) ^ 2) := by
    simpa [Nat.choose_one_right, Nat.cast_add, Nat.cast_one] using hbase
  refine ⟨max 1 (1 / (1 - r) ^ 2), le_max_left _ _, fun k => ?_⟩
  have hsumm : Summable (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) := hsum.summable
  have hle : ((k : ℝ) + 1) * r ^ k ≤ 1 / (1 - r) ^ 2 := by
    have h := hsumm.sum_le_tsum {k} (fun i _ => by positivity)
    simpa [hsum.tsum_eq] using h
  have hb : ((k : ℝ) + 1) * r ^ k ≤ max 1 (1 / (1 - r) ^ 2) :=
    hle.trans (le_max_right _ _)
  have hrpow : r ^ k = (2 : ℝ) ^ (-(ε * (k : ℝ))) := by
    rw [hrdef, ← Real.rpow_natCast ((2 : ℝ) ^ (-ε)) k, ← Real.rpow_mul h2.le]
    ring_nf
  have hone : r ^ k * (2 : ℝ) ^ (ε * (k : ℝ)) = 1 := by
    rw [hrpow, ← Real.rpow_add h2]
    rw [neg_add_cancel, Real.rpow_zero]
  calc ((k : ℝ) + 1) = ((k : ℝ) + 1) * (r ^ k * (2 : ℝ) ^ (ε * (k : ℝ))) := by
        rw [hone, mul_one]
    _ = ((k : ℝ) + 1) * r ^ k * (2 : ℝ) ^ (ε * (k : ℝ)) := by ring
    _ ≤ max 1 (1 / (1 - r) ^ 2) * (2 : ℝ) ^ (ε * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hb (Real.rpow_pos_of_pos h2 _).le

theorem local_exponential_bound_of_two_le_rpow (ε : ℝ) (q : ℝ)
    (hq : 1 ≤ q) (hpow : 2 ≤ q ^ ε) (k : ℕ) :
    ((k : ℝ) + 1) ≤ q ^ (ε * (k : ℝ)) := by
  have hq0 : (0 : ℝ) ≤ q := le_trans zero_le_one hq
  have h1 : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ k := by
    have := Nat.succ_le_of_lt k.lt_two_pow_self
    exact_mod_cast this
  calc ((k : ℝ) + 1) ≤ (2 : ℝ) ^ k := h1
    _ = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
    _ ≤ (q ^ ε) ^ (k : ℝ) := Real.rpow_le_rpow (by norm_num) hpow (Nat.cast_nonneg k)
    _ = q ^ (ε * (k : ℝ)) := (Real.rpow_mul hq0 ε (k : ℝ)).symm

end DedekindZetaZeroFree.LargeSieve.Vendor

end

-- Begin source: DedekindZetaZeroFree.Analysis.FiniteMatrixDualityAndPhases
section






/-
https://github.com/openai/math
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: FiniteOperator.lean.
-/

noncomputable section

open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.Vendor.FiniteOperator

variable {r s k l : Type*} [Fintype r] [Fintype s]
  [DecidableEq r] [DecidableEq s]

theorem operator_conjTranspose_norm (A : Matrix r s ℂ) :
    ‖A.conjTranspose.toEuclideanLin.toContinuousLinearMap‖ =
      ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_toContinuousLinearMap]
  exact ContinuousLinearMap.adjoint.norm_map _

private theorem operator_conj_norm_le (A : Matrix r s ℂ) :
    ‖(Matrix.toEuclideanLin (fun i j => star (A i j) : Matrix r s ℂ)).toContinuousLinearMap‖ ≤
      ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  let y : EuclideanSpace ℂ s := WithLp.toLp 2 (fun j => star (x j))
  have hy : ‖y‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.norm_sq_eq, y]
  have heq (i : r) :
      (Matrix.toEuclideanLin (fun i j => star (A i j) : Matrix r s ℂ)).toContinuousLinearMap x i =
        star (A.toEuclideanLin.toContinuousLinearMap y i) := by
    change (∑ j, star (A i j) * x j) = star (∑ j, A i j * y j)
    simp [y]
  have hz :
      ‖(Matrix.toEuclideanLin (fun i j => star (A i j) : Matrix r s ℂ)).toContinuousLinearMap x‖ =
        ‖A.toEuclideanLin.toContinuousLinearMap y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.norm_sq_eq, heq, norm_star]
  rw [hz, ← hy]
  exact A.toEuclideanLin.toContinuousLinearMap.le_opNorm y

theorem operator_transpose_norm (A : Matrix r s ℂ) :
    ‖A.transpose.toEuclideanLin.toContinuousLinearMap‖ =
      ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  have h (B : Matrix r s ℂ) :
      ‖B.transpose.toEuclideanLin.toContinuousLinearMap‖ ≤
        ‖B.toEuclideanLin.toContinuousLinearMap‖ := by
    calc
      _ ≤ ‖B.conjTranspose.toEuclideanLin.toContinuousLinearMap‖ := by
        have h := operator_conj_norm_le B.conjTranspose
        have heq : (fun i j => star (B.conjTranspose i j) : Matrix s r ℂ) = B.transpose := by
          ext i j
          simp
        rw [heq] at h
        exact h
      _ = _ := operator_conjTranspose_norm B
  apply le_antisymm (h A)
  have h' := operator_conj_norm_le A.transpose.conjTranspose
  calc
    _ ≤ ‖A.transpose.conjTranspose.toEuclideanLin.toContinuousLinearMap‖ := by
      simpa [Matrix.transpose, Matrix.conjTranspose] using h'
    _ = _ := operator_conjTranspose_norm A.transpose

namespace Auxiliary

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

abbrev operator (A : Matrix m n ℂ) := A.toEuclideanLin.toContinuousLinearMap

omit [DecidableEq m] in
@[simp] theorem operator_apply (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) (i : m) :
    operator A x i = ∑ j, A i j * x j := rfl

omit [DecidableEq m] in
theorem operator_zero : operator (0 : Matrix m n ℂ) = 0 := by
  ext x i
  simp

omit [DecidableEq m] in
theorem operator_add (A B : Matrix m n ℂ) : operator (A + B) = operator A + operator B := by
  ext x i
  simp [add_mul, Finset.sum_add_distrib]

omit [DecidableEq m] in
theorem operator_smul (c : ℂ) (A : Matrix m n ℂ) : operator (c • A) = c • operator A := by
  ext x i
  simp [Finset.mul_sum, mul_assoc]

omit [DecidableEq m] in
theorem operator_sum {κ : Type*} (S : Finset κ) (A : κ → Matrix m n ℂ) :
    operator (∑ k ∈ S, A k) = ∑ k ∈ S, operator (A k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [operator_zero]
  | @insert a S ha ih => simp only [Finset.sum_insert ha, operator_add, ih]

omit [DecidableEq m] in
theorem diagonal_twist_norm_le (A : Matrix m n ℂ) (l : m → ℂ) (r : n → ℂ)
    (hl : ∀ i, ‖l i‖ ≤ 1) (hr : ∀ j, ‖r j‖ ≤ 1) :
    ‖operator (fun i j => l i * A i j * r j)‖ ≤ ‖operator A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  let y : EuclideanSpace ℂ n := WithLp.toLp 2 (fun j => r j * x j)
  have hy : ‖y‖ ≤ ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_le_sum
    intro j _
    change ‖r j * x j‖ ^ 2 ≤ ‖x j‖ ^ 2
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hr j)
  have heq (i : m) : operator (fun i j => l i * A i j * r j) x i = l i * operator A y i := by
    simp only [operator_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change l i * A i j * r j * x j = l i * (A i j * (r j * x j))
    ring
  have hz : ‖operator (fun i j => l i * A i j * r j) x‖ ≤ ‖operator A y‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_le_sum
    intro i _
    rw [heq, norm_mul]
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_of_le_one_left (norm_nonneg _) (hl i)
  exact hz.trans ((operator A).le_opNorm y |>.trans
    (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))

omit [DecidableEq m] in
theorem separated_decomposition_norm_le {κ : Type*} [Fintype κ]
    (A B : Matrix m n ℂ) (c : κ → ℂ) (l : κ → m → ℂ) (r : κ → n → ℂ)
    (hl : ∀ k i, ‖l k i‖ ≤ 1) (hr : ∀ k j, ‖r k j‖ ≤ 1)
    (heq : ∀ i j, A i j = ∑ k, c k * (l k i * B i j * r k j)) :
    ‖operator A‖ ≤ (∑ k, ‖c k‖) * ‖operator B‖ := by
  let T : κ → Matrix m n ℂ := fun k i j => l k i * B i j * r k j
  have hA : A = ∑ k, c k • T k := by
    ext i j
    rw [Matrix.sum_apply]
    exact heq i j
  have hOp : operator A = ∑ k, c k • operator (T k) := by
    calc
      _ = operator (∑ k, c k • T k) := congrArg operator hA
      _ = ∑ k, operator (c k • T k) := operator_sum _ _
      _ = _ := Finset.sum_congr rfl (fun k _ => operator_smul (c k) (T k))
  rw [hOp]
  calc
    _ ≤ ∑ k, ‖c k • operator (T k)‖ := norm_sum_le _ _
    _ ≤ ∑ k, ‖c k‖ * ‖operator B‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (diagonal_twist_norm_le B (l k) (r k) (hl k) (hr k))
        (norm_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

end Auxiliary

theorem separated_phase_norm_le [Fintype k]
    (A : Matrix r s ℂ) (A' : Matrix s r ℂ)
    (κ : r → k) (ν : s → l) (φ : k → l → ℂ)
    (hφ : ∀ a b, ‖φ a b‖ ≤ 1)
    (hA : ∀ i j, A i j = φ (κ i) (ν j) * A' j i) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
      (Fintype.card k : ℝ) ^ 2 * ‖A'.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
  classical
  have h := Auxiliary.separated_decomposition_norm_le A A'.transpose (fun _ : k => 1)
    (fun a i => if κ i = a then 1 else 0) (fun a j => φ a (ν j))
    (by intro a i; split_ifs <;> simp) (by intro a j; exact hφ a (ν j))
    (by
      intro i j
      simp only [one_mul, Matrix.transpose_apply]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simpa [mul_comm] using hA i j)
  have hn : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤
      (Fintype.card k : ℝ) * ‖A'.toEuclideanLin.toContinuousLinearMap‖ := by
    simpa [Auxiliary.operator, DedekindZetaZeroFree.LargeSieve.Vendor.FiniteOperator.operator_transpose_norm] using h
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2

end DedekindZetaZeroFree.LargeSieve.Vendor.FiniteOperator

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.PartitionedQuadraticForms
section






namespace DedekindZetaZeroFree.LargeSieve.Vendor

open scoped NumberField Classical

theorem finite_partition_quadratic_bound
    {α β ι κ : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq ι] [DecidableEq κ]
    (R : Finset α) (C : Finset β) (P : Finset ι) (Q : Finset κ)
    (row : ι → Finset α) (col : κ → Finset β)
    (hR : R = P.biUnion row) (hC : C = Q.biUnion col)
    (hrow : Set.PairwiseDisjoint (↑P : Set ι) row)
    (hcol : Set.PairwiseDisjoint (↑Q : Set κ) col)
    (K : β → α → ℂ) (lam : β → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hblock : ∀ i ∈ P, ∀ j ∈ Q,
      ∑ a ∈ row i, ‖∑ b ∈ col j, lam b * K b a‖ ^ 2 ≤
        B * (∑ b ∈ col j, ‖lam b‖ ^ 2)) :
    ∑ a ∈ R, ‖∑ b ∈ C, lam b * K b a‖ ^ 2 ≤
      (P.card : ℝ) * (Q.card : ℝ) * B * (∑ b ∈ C, ‖lam b‖ ^ 2) := by
  classical

  have hcolsum : ∀ a, (∑ b ∈ C, lam b * K b a) = ∑ j ∈ Q, ∑ b ∈ col j, lam b * K b a := by
    intro a
    rw [hC, Finset.sum_biUnion hcol]

  have hpoint : ∀ a ∈ R, ‖∑ b ∈ C, lam b * K b a‖ ^ 2 ≤
      (Q.card : ℝ) * ∑ j ∈ Q, ‖∑ b ∈ col j, lam b * K b a‖ ^ 2 := by
    intro a _
    rw [hcolsum a]
    calc ‖∑ j ∈ Q, ∑ b ∈ col j, lam b * K b a‖ ^ 2
        ≤ (∑ j ∈ Q, ‖∑ b ∈ col j, lam b * K b a‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Q _) 2
      _ ≤ (Q.card : ℝ) * ∑ j ∈ Q, ‖∑ b ∈ col j, lam b * K b a‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq

  have hfactor : (∑ i ∈ P, ∑ a ∈ row i,
        (Q.card : ℝ) * ∑ j ∈ Q, ‖∑ b ∈ col j, lam b * K b a‖ ^ 2)
      = (Q.card : ℝ) * ∑ i ∈ P, ∑ a ∈ row i,
          ∑ j ∈ Q, ‖∑ b ∈ col j, lam b * K b a‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]

  have hcollapse : (∑ i ∈ P, ∑ j ∈ Q, B * (∑ b ∈ col j, ‖lam b‖ ^ 2))
      = (P.card : ℝ) * (B * ∑ b ∈ C, ‖lam b‖ ^ 2) := by
    have hY : (∑ j ∈ Q, ∑ b ∈ col j, ‖lam b‖ ^ 2) = ∑ b ∈ C, ‖lam b‖ ^ 2 := by
      rw [hC]
      exact (Finset.sum_biUnion hcol).symm
    calc ∑ i ∈ P, ∑ j ∈ Q, B * (∑ b ∈ col j, ‖lam b‖ ^ 2)
        = ∑ i ∈ P, B * (∑ j ∈ Q, ∑ b ∈ col j, ‖lam b‖ ^ 2) :=
          Finset.sum_congr rfl fun i _ =>
            (Finset.mul_sum Q (fun j => ∑ b ∈ col j, ‖lam b‖ ^ 2) B).symm
      _ = (P.card : ℝ) * (B * (∑ j ∈ Q, ∑ b ∈ col j, ‖lam b‖ ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (P.card : ℝ) * (B * ∑ b ∈ C, ‖lam b‖ ^ 2) := by rw [hY]
  calc ∑ a ∈ R, ‖∑ b ∈ C, lam b * K b a‖ ^ 2
      = ∑ i ∈ P, ∑ a ∈ row i, ‖∑ b ∈ C, lam b * K b a‖ ^ 2 := by
        rw [hR, Finset.sum_biUnion hrow]
    _ ≤ ∑ i ∈ P, ∑ a ∈ row i,
          (Q.card : ℝ) * ∑ j ∈ Q, ‖∑ b ∈ col j, lam b * K b a‖ ^ 2 := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun a ha => ?_
        exact hpoint a (by rw [hR]; exact Finset.mem_biUnion.mpr ⟨i, hi, ha⟩)
    _ = (Q.card : ℝ) * ∑ i ∈ P, ∑ a ∈ row i,
          ∑ j ∈ Q, ‖∑ b ∈ col j, lam b * K b a‖ ^ 2 := hfactor
    _ = (Q.card : ℝ) * ∑ i ∈ P, ∑ j ∈ Q, ∑ a ∈ row i,
          ‖∑ b ∈ col j, lam b * K b a‖ ^ 2 := by
        congr 1
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ ≤ (Q.card : ℝ) * ∑ i ∈ P, ∑ j ∈ Q, B * (∑ b ∈ col j, ‖lam b‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hblock i hi j hj
    _ = (Q.card : ℝ) * ((P.card : ℝ) * (B * ∑ b ∈ C, ‖lam b‖ ^ 2)) := by
        rw [hcollapse]
    _ = (P.card : ℝ) * (Q.card : ℝ) * B * (∑ b ∈ C, ‖lam b‖ ^ 2) := by ring

end DedekindZetaZeroFree.LargeSieve.Vendor

end

-- Begin source: DedekindZetaZeroFree.Analysis.QuadraticFormRestriction
section






namespace DedekindZetaZeroFree.LargeSieve.Vendor

open scoped Classical

theorem finite_subrange_mask_sum_mul {α β : Type*} [DecidableEq β]
    (S S' : Finset β) (hS : S' ⊆ S) (K : β → α → ℂ) (lam : β → ℂ) (a : α) :
    (∑ b ∈ S, (if b ∈ S' then lam b else 0) * K b a) =
      ∑ b ∈ S', lam b * K b a := by
  have hzero : ∀ b ∈ S, b ∉ S' → (if b ∈ S' then lam b else 0) * K b a = 0 := by
    intro b _ hb
    simp [hb]
  rw [← Finset.sum_subset hS hzero]
  exact Finset.sum_congr rfl fun b hb => by simp [hb]

theorem finite_subrange_mask_sum_norm_sq {β : Type*} [DecidableEq β]
    (S S' : Finset β) (hS : S' ⊆ S) (lam : β → ℂ) :
    (∑ b ∈ S, ‖(if b ∈ S' then lam b else 0 : ℂ)‖ ^ 2) =
      ∑ b ∈ S', ‖lam b‖ ^ 2 := by
  have hzero : ∀ b ∈ S, b ∉ S' → ‖(if b ∈ S' then lam b else 0 : ℂ)‖ ^ 2 = 0 := by
    intro b _ hb
    simp [hb]
  rw [← Finset.sum_subset hS hzero]
  exact Finset.sum_congr rfl fun b hb => by simp [hb]

theorem finite_subrange_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (R R' : Finset α) (S S' : Finset β) (hR : R' ⊆ R) (hS : S' ⊆ S)
    (K : β → α → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ lam : β → ℂ,
      (∑ a ∈ R, ‖∑ b ∈ S, lam b * K b a‖ ^ 2) ≤
        B * ∑ b ∈ S, ‖lam b‖ ^ 2) :
    ∀ lam : β → ℂ,
      (∑ a ∈ R', ‖∑ b ∈ S', lam b * K b a‖ ^ 2) ≤
        B * ∑ b ∈ S', ‖lam b‖ ^ 2 := by
  intro lam
  set lam' : β → ℂ := fun b => if b ∈ S' then lam b else 0 with hlam'
  have hmul : ∀ a : α, (∑ b ∈ S, lam' b * K b a) = ∑ b ∈ S', lam b * K b a := by
    intro a
    simpa only [hlam'] using finite_subrange_mask_sum_mul S S' hS K lam a
  have hnorm : (∑ b ∈ S, ‖lam' b‖ ^ 2) = ∑ b ∈ S', ‖lam b‖ ^ 2 := by
    simpa only [hlam'] using finite_subrange_mask_sum_norm_sq S S' hS lam
  calc (∑ a ∈ R', ‖∑ b ∈ S', lam b * K b a‖ ^ 2)
      = ∑ a ∈ R', ‖∑ b ∈ S, lam' b * K b a‖ ^ 2 :=
        Finset.sum_congr rfl fun a _ => by rw [hmul a]
    _ ≤ ∑ a ∈ R, ‖∑ b ∈ S, lam' b * K b a‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hR
          (fun a _ _ => sq_nonneg ‖∑ b ∈ S, lam' b * K b a‖)
    _ ≤ B * ∑ b ∈ S, ‖lam' b‖ ^ 2 := hbound lam'
    _ = B * ∑ b ∈ S', ‖lam b‖ ^ 2 := by rw [hnorm]

end DedekindZetaZeroFree.LargeSieve.Vendor

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Exponents.FinitePrimeTransfer
section






open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.Vendor

private lemma norm_add_sq_le_two (x y : ℂ) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  have h2 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    sq_le_sq' (by nlinarith [norm_nonneg (x + y), norm_nonneg x, norm_nonneg y]) h1
  have h3 : (‖x‖ + ‖y‖) ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := add_sq_le
  linarith

private lemma sum_le_univ_of_injective {α β : Type*} [Fintype β] [DecidableEq β]
    (G : Finset α) (f : α → β) (hf : Function.Injective f) (φ : β → ℝ)
    (hφ : ∀ b, 0 ≤ φ b) : (∑ a ∈ G, φ (f a)) ≤ ∑ b : β, φ b := by
  have himg : (∑ a ∈ G, φ (f a)) = ∑ b ∈ G.image f, φ b :=
    (Finset.sum_image (s := G) (g := f) (f := φ) hf.injOn).symm
  rw [himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => hφ b

theorem exponent_finite_prime_transfer
    {r s t : Type*} [Fintype r] [Fintype s] [Fintype t]
    (A : Matrix r s ℂ) (H : Matrix t s ℂ) (R₀ : Finset r)
    (badRow : r → Prop) (badCol : s → Prop)
    [DecidablePred badRow] [DecidablePred badCol]
    (u : s → ℂ) (hu : ∀ b, ‖u b‖ ≤ 1)
    (f : {a : r // a ∈ R₀ ∧ ¬badRow a} → t)
    (hf : Function.Injective f)
    (htransport : ∀ (a : {a : r // a ∈ R₀ ∧ ¬badRow a}) (b : s),
      ¬badCol b → A a.val b = u b * H (f a) b)
    (Bs Bl : ℝ) (hBs : 0 ≤ Bs) (hBl : 0 ≤ Bl)
    (hA : ∀ v : s → ℂ,
      ∑ a : r, ‖∑ b : s, v b * A a b‖ ^ 2 ≤ Bs * ∑ b : s, ‖v b‖ ^ 2)
    (hH : ∀ v : s → ℂ,
      ∑ x : t, ‖∑ b : s, v b * H x b‖ ^ 2 ≤ Bl * ∑ b : s, ‖v b‖ ^ 2)
    (v : s → ℂ) :
    ∑ a ∈ R₀, ‖∑ b : s, v b * A a b‖ ^ 2 ≤
      (∑ a ∈ Finset.univ.filter badRow, ‖∑ b : s, v b * A a b‖ ^ 2) +
      2 * Bl * (∑ b : s, ‖v b‖ ^ 2) +
      2 * Bs * (∑ b ∈ Finset.univ.filter badCol, ‖v b‖ ^ 2) := by
  classical

  let good : Finset r := R₀.filter (fun a => ¬ badRow a)
  let F : {a : r // a ∈ good} → t := fun a => f ⟨a.val, Finset.mem_filter.mp a.2⟩
  let v' : s → ℂ := fun b => if badCol b then 0 else v b * u b
  let vbad : s → ℂ := fun b => if badCol b then v b else 0

  have hpoint : ∀ a : {a : r // a ∈ good},
      ‖∑ b : s, v b * A a.val b‖ ^ 2 ≤
        2 * ‖∑ b : s, v' b * H (F a) b‖ ^ 2 +
        2 * ‖∑ b : s, vbad b * A a.val b‖ ^ 2 := by
    intro a
    have hdecomp : (∑ b : s, v b * A a.val b) =
        (∑ b : s, v' b * H (F a) b) + ∑ b : s, vbad b * A a.val b := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : badCol b
      · simp [v', vbad, hb]
      · have htr := htransport ⟨a.val, Finset.mem_filter.mp a.2⟩ b hb
        simp only [v', vbad, if_neg hb]
        rw [htr]
        simp only [F]
        ring
    rw [hdecomp]
    exact norm_add_sq_le_two _ _

  have hgood_bound :
      (∑ a ∈ good, ‖∑ b : s, v b * A a b‖ ^ 2) ≤
        2 * Bl * (∑ b : s, ‖v b‖ ^ 2) +
        2 * Bs * (∑ b ∈ Finset.univ.filter badCol, ‖v b‖ ^ 2) := by
    rw [← Finset.sum_attach good (fun a => ‖∑ b : s, v b * A a b‖ ^ 2)]

    have hHpart : (∑ a ∈ good.attach, ‖∑ b : s, v' b * H (F a) b‖ ^ 2) ≤
        Bl * (∑ b : s, ‖v b‖ ^ 2) := by
      have ginj : Function.Injective
          (fun a : {a : r // a ∈ good} =>
            (⟨a.val, Finset.mem_filter.mp a.2⟩ : {a : r // a ∈ R₀ ∧ ¬badRow a})) := by
        intro x y h
        have hv : x.val = y.val :=
          congrArg (fun z : {a : r // a ∈ R₀ ∧ ¬badRow a} => z.val) h
        exact Subtype.ext hv
      have hinj : Function.Injective F := hf.comp ginj
      have h1 : (∑ a ∈ good.attach, ‖∑ b : s, v' b * H (F a) b‖ ^ 2) ≤
          ∑ x : t, ‖∑ b : s, v' b * H x b‖ ^ 2 :=
        sum_le_univ_of_injective good.attach F hinj
          (fun x => ‖∑ b : s, v' b * H x b‖ ^ 2) (fun x => sq_nonneg _)
      have h2 : (∑ x : t, ‖∑ b : s, v' b * H x b‖ ^ 2) ≤
          Bl * ∑ b : s, ‖v' b‖ ^ 2 := hH v'
      have h3 : (∑ b : s, ‖v' b‖ ^ 2) ≤ ∑ b : s, ‖v b‖ ^ 2 := by
        refine Finset.sum_le_sum fun b _ => ?_
        by_cases hb : badCol b
        · simp [v', hb]
        · simp only [v', if_neg hb]
          rw [norm_mul]
          have hc : ‖u b‖ ^ 2 ≤ 1 := by nlinarith [hu b, norm_nonneg (u b)]
          nlinarith [hc, sq_nonneg ‖v b‖]
      calc (∑ a ∈ good.attach, ‖∑ b : s, v' b * H (F a) b‖ ^ 2)
          ≤ ∑ x : t, ‖∑ b : s, v' b * H x b‖ ^ 2 := h1
        _ ≤ Bl * ∑ b : s, ‖v' b‖ ^ 2 := h2
        _ ≤ Bl * ∑ b : s, ‖v b‖ ^ 2 := mul_le_mul_of_nonneg_left h3 hBl

    have hApart : (∑ a ∈ good.attach, ‖∑ b : s, vbad b * A a b‖ ^ 2) ≤
        Bs * (∑ b ∈ Finset.univ.filter badCol, ‖v b‖ ^ 2) := by
      have h1 : (∑ a ∈ good.attach, ‖∑ b : s, vbad b * A a b‖ ^ 2) =
          ∑ a ∈ good, ‖∑ b : s, vbad b * A a b‖ ^ 2 :=
        Finset.sum_attach good (fun a => ‖∑ b : s, vbad b * A a b‖ ^ 2)
      have hvbad : (∑ b : s, ‖vbad b‖ ^ 2) =
          ∑ b ∈ Finset.univ.filter badCol, ‖v b‖ ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : badCol b <;> simp [vbad, hb]
      rw [h1]
      calc (∑ a ∈ good, ‖∑ b : s, vbad b * A a b‖ ^ 2)
          ≤ ∑ a : r, ‖∑ b : s, vbad b * A a b‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good)
              (fun a _ _ => sq_nonneg _)
        _ ≤ Bs * ∑ b : s, ‖vbad b‖ ^ 2 := hA vbad
        _ = Bs * (∑ b ∈ Finset.univ.filter badCol, ‖v b‖ ^ 2) := by rw [hvbad]
    calc (∑ a ∈ good.attach, ‖∑ b : s, v b * A a b‖ ^ 2)
        ≤ ∑ a ∈ good.attach, (2 * ‖∑ b : s, v' b * H (F a) b‖ ^ 2 +
            2 * ‖∑ b : s, vbad b * A a b‖ ^ 2) :=
          Finset.sum_le_sum fun a _ => hpoint a
      _ = 2 * (∑ a ∈ good.attach, ‖∑ b : s, v' b * H (F a) b‖ ^ 2) +
          2 * (∑ a ∈ good.attach, ‖∑ b : s, vbad b * A a b‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (Bl * (∑ b : s, ‖v b‖ ^ 2)) +
          2 * (Bs * (∑ b ∈ Finset.univ.filter badCol, ‖v b‖ ^ 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left hHpart (by norm_num))
            (mul_le_mul_of_nonneg_left hApart (by norm_num))
      _ = 2 * Bl * (∑ b : s, ‖v b‖ ^ 2) +
          2 * Bs * (∑ b ∈ Finset.univ.filter badCol, ‖v b‖ ^ 2) := by ring

  have hbadbound : (∑ a ∈ R₀.filter badRow, ‖∑ b : s, v b * A a b‖ ^ 2) ≤
      ∑ a ∈ Finset.univ.filter badRow, ‖∑ b : s, v b * A a b‖ ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => sq_nonneg _)
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_univ _, ha.2⟩

  have hsplit : (∑ a ∈ R₀, ‖∑ b : s, v b * A a b‖ ^ 2) =
      (∑ a ∈ R₀.filter badRow, ‖∑ b : s, v b * A a b‖ ^ 2) +
      (∑ a ∈ good, ‖∑ b : s, v b * A a b‖ ^ 2) := by
    have h := Finset.sum_filter_add_sum_filter_not R₀ badRow
      (fun a => ‖∑ b : s, v b * A a b‖ ^ 2)
    rw [← h]
  rw [hsplit]
  calc (∑ a ∈ R₀.filter badRow, ‖∑ b : s, v b * A a b‖ ^ 2) +
        (∑ a ∈ good, ‖∑ b : s, v b * A a b‖ ^ 2)
      ≤ (∑ a ∈ Finset.univ.filter badRow, ‖∑ b : s, v b * A a b‖ ^ 2) +
        (2 * Bl * (∑ b : s, ‖v b‖ ^ 2) +
          2 * Bs * (∑ b ∈ Finset.univ.filter badCol, ‖v b‖ ^ 2)) :=
        add_le_add hbadbound hgood_bound
    _ = (∑ a ∈ Finset.univ.filter badRow, ‖∑ b : s, v b * A a b‖ ^ 2) +
        2 * Bl * (∑ b : s, ‖v b‖ ^ 2) +
        2 * Bs * (∑ b ∈ Finset.univ.filter badCol, ‖v b‖ ^ 2) := by ring

end DedekindZetaZeroFree.LargeSieve.Vendor

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.IdealSeriesAbsoluteConvergence
section






namespace DedekindZetaZeroFree.LargeSieve.IdealEuler

open scoped NumberField Classical

variable {F : Type} [Field F] [NumberField F] {f : Ideal (𝓞 F)}

noncomputable def idealHeckeSummandHom
    (η : DedekindZetaZeroFree.RayClassCharacter F f) (s : ℂ) :
    Ideal (𝓞 F) →*₀ ℂ where
  toFun I := η I * (Ideal.absNorm I : ℂ) ^ (-s)
  map_zero' := by
    show η (⊥ : Ideal (𝓞 F)) * (Ideal.absNorm (⊥ : Ideal (𝓞 F)) : ℂ) ^ (-s) = 0
    rw [(η.eq_zero_iff' ⊥).mpr (Or.inl rfl), zero_mul]
  map_one' := by
    rw [Ideal.one_eq_top, η.map_top', Ideal.absNorm_top, Nat.cast_one, Complex.one_cpow, mul_one]
  map_mul' I J := by
    rw [η.map_mul' I J, map_mul Ideal.absNorm I J, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow]
    ring

theorem idealHeckeSummandHom_apply
    (η : DedekindZetaZeroFree.RayClassCharacter F f) (s : ℂ) (I : Ideal (𝓞 F)) :
    idealHeckeSummandHom η s I = η I * (Ideal.absNorm I : ℂ) ^ (-s) := rfl

theorem idealHeckeSummandHom_bot
    (η : DedekindZetaZeroFree.RayClassCharacter F f) (s : ℂ) :
    idealHeckeSummandHom η s ⊥ = 0 :=
  map_zero _

theorem idealHeckeSummandHom_top
    (η : DedekindZetaZeroFree.RayClassCharacter F f) (s : ℂ) :
    idealHeckeSummandHom η s ⊤ = 1 := by
  rw [← Ideal.one_eq_top]
  exact map_one _

theorem summable_norm_idealHeckeSummand
    (η : DedekindZetaZeroFree.RayClassCharacter F f) (s : ℂ)
    (hf : f ≠ ⊥) (hη : ∀ I, ‖η I‖ ≤ 1) (hs : 1 < s.re) :
    Summable (fun I => ‖idealHeckeSummandHom η s I‖) := by
  have hs0 : s.re ≠ 0 := by linarith

  have hsum : Summable (fun I : Ideal (𝓞 F) => (Ideal.absNorm I : ℝ) ^ (-s.re)) := by
    have hif : (fun I : Ideal (𝓞 F) =>
          if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-s.re))
        = fun I => (Ideal.absNorm I : ℝ) ^ (-s.re) := by
      funext I
      by_cases h : I = ⊥
      · rw [if_pos h, h, Ideal.absNorm_bot, Nat.cast_zero,
          Real.zero_rpow (neg_ne_zero.mpr hs0)]
      · rw [if_neg h]
    rw [← hif]
    exact summable_ideal_inverse_power F s.re hs
  refine Summable.of_nonneg_of_le (fun I => norm_nonneg _) (fun I => ?_) hsum
  by_cases hI : I = ⊥
  · rw [hI, idealHeckeSummandHom_bot, norm_zero, Ideal.absNorm_bot, Nat.cast_zero,
      Real.zero_rpow (neg_ne_zero.mpr hs0)]
  · rw [idealHeckeSummandHom_apply, norm_mul]
    have hpos : (0 : ℝ) < (Ideal.absNorm I : ℝ) := by
      have h0 : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
      exact_mod_cast Nat.pos_of_ne_zero h0
    have hnorm : ‖(Ideal.absNorm I : ℂ) ^ (-s)‖ = (Ideal.absNorm I : ℝ) ^ (-s.re) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos (-s),
        Complex.neg_re]
    rw [hnorm]
    calc ‖η I‖ * (Ideal.absNorm I : ℝ) ^ (-s.re)
        ≤ 1 * (Ideal.absNorm I : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hη I) (Real.rpow_nonneg hpos.le _)
      _ = (Ideal.absNorm I : ℝ) ^ (-s.re) := one_mul _

theorem summable_idealHeckeSummand
    (η : DedekindZetaZeroFree.RayClassCharacter F f) (s : ℂ)
    (hf : f ≠ ⊥) (hη : ∀ I, ‖η I‖ ≤ 1) (hs : 1 < s.re) :
    Summable (fun I => η I * (Ideal.absNorm I : ℂ) ^ (-s)) := by
  have h : Summable (fun I : Ideal (𝓞 F) => ‖η I * (Ideal.absNorm I : ℂ) ^ (-s)‖) := by
    simpa only [idealHeckeSummandHom_apply] using
      summable_norm_idealHeckeSummand η s hf hη hs
  exact Summable.of_norm h

end DedekindZetaZeroFree.LargeSieve.IdealEuler

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PrincipalUnitCharacter
section






namespace DedekindZetaZeroFree.LargeSieve

noncomputable section
open scoped NumberField Classical

def principalUnitRayCharacter (F : Type) [Field F] [NumberField F] :
    DedekindZetaZeroFree.RayClassCharacter F (⊤ : Ideal (𝓞 F)) where
  toFun I := if I = ⊥ then 0 else 1
  map_mul' := by
    intro I J
    by_cases hI : I = ⊥ <;> by_cases hJ : J = ⊥ <;>
      simp [hI, hJ, Ideal.mul_eq_bot]
  map_top' := by
    have h : (⊤ : Ideal (𝓞 F)) ≠ ⊥ := bot_lt_top.ne'
    simp [h]
  eq_zero_iff' := by
    intro I
    by_cases hI : I = ⊥ <;> simp [hI]
  map_span' := by
    intro α hα _ _
    simp [Ideal.span_singleton_eq_bot, hα]

theorem principalUnitRayCharacter_apply (F : Type) [Field F] [NumberField F]
    (I : Ideal (𝓞 F)) :
    principalUnitRayCharacter F I = if I = ⊥ then 0 else 1 := by
  rfl

@[simp] theorem principalUnitRayCharacter_bot (F : Type) [Field F] [NumberField F] :
    principalUnitRayCharacter F ⊥ = 0 := by
  rw [principalUnitRayCharacter_apply]
  simp

@[simp] theorem principalUnitRayCharacter_top (F : Type) [Field F] [NumberField F] :
    principalUnitRayCharacter F ⊤ = 1 := by
  rw [principalUnitRayCharacter_apply]
  simp [bot_lt_top.ne']

theorem principalUnitRayCharacter_isPrincipal (F : Type) [Field F] [NumberField F] :
    (principalUnitRayCharacter F).IsPrincipal := by
  intro I hI _
  rw [principalUnitRayCharacter_apply]
  simp [hI]

theorem principalUnitRayCharacter_isPrimitive (F : Type) [Field F] [NumberField F] :
    (principalUnitRayCharacter F).IsPrimitive := by
  intro 𝔣 h𝔣
  exact absurd h𝔣 (not_lt_of_ge le_top)

theorem exists_principalUnitHeckeWitness
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F) :
    Nonempty (PrincipalHeckeWitness (principalUnitRayCharacter F)) :=
  exists_principalHeckeWitness hF (f := ⊤) bot_lt_top.ne'
    (principalUnitRayCharacter F) (principalUnitRayCharacter_isPrimitive F)
    (principalUnitRayCharacter_isPrincipal F)

end

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.IdealSeriesEulerProducts
section









namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical

variable {F : Type} [Field F] [NumberField F] {f : Ideal (𝓞 F)}

theorem idealHeckeL_summable
    (η : DedekindZetaZeroFree.RayClassCharacter F f) (s : ℂ)
    (hf : f ≠ ⊥) (hη : ∀ I, ‖η I‖ ≤ 1) (hs : 1 < s.re) :
    Summable (fun I : Ideal (𝓞 F) => η I * (Ideal.absNorm I : ℂ) ^ (-s)) := by
  simpa only [IdealEuler.idealHeckeSummandHom_apply] using
    IdealEuler.summable_idealHeckeSummand η s hf hη hs

theorem idealHeckeL_euler_hasProd
    (η : DedekindZetaZeroFree.RayClassCharacter F f) (s : ℂ)
    (hf : f ≠ ⊥) (hη : ∀ I, ‖η I‖ ≤ 1) (hs : 1 < s.re) :
    HasProd (fun p : IsDedekindDomain.HeightOneSpectrum (𝓞 F) =>
      (1 - η p.asIdeal * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹)
      (idealHeckeL η s) := by
  classical
  have hnorm : Summable (fun I : Ideal (𝓞 F) =>
      ‖IdealEuler.idealHeckeSummandHom η s I‖) :=
    IdealEuler.summable_norm_idealHeckeSummand η s hf hη hs
  have hzero : IdealEuler.idealHeckeSummandHom η s
      ((IdealEuler.primeExponentEquiv (𝓞 F)) 0).val = 1 := by
    rw [IdealEuler.primeExponentEquiv_zero]
    exact IdealEuler.idealHeckeSummandHom_top η s
  have hadd : ∀ x y : IsDedekindDomain.HeightOneSpectrum (𝓞 F) →₀ ℕ,
      IdealEuler.idealHeckeSummandHom η s
          ((IdealEuler.primeExponentEquiv (𝓞 F)) (x + y)).val =
        IdealEuler.idealHeckeSummandHom η s
            ((IdealEuler.primeExponentEquiv (𝓞 F)) x).val *
          IdealEuler.idealHeckeSummandHom η s
            ((IdealEuler.primeExponentEquiv (𝓞 F)) y).val := by
    intro x y
    rw [IdealEuler.primeExponentEquiv_add, map_mul]
  have habs : Summable (fun d : IsDedekindDomain.HeightOneSpectrum (𝓞 F) →₀ ℕ =>
      ‖IdealEuler.idealHeckeSummandHom η s
        ((IdealEuler.primeExponentEquiv (𝓞 F)) d).val‖) :=
    ((IdealEuler.primeExponentEquiv (𝓞 F)).summable_iff).mpr (hnorm.subtype _)
  have h1 := IdealEuler.hasProd_finsupp_euler
    (fun d : IsDedekindDomain.HeightOneSpectrum (𝓞 F) →₀ ℕ =>
      IdealEuler.idealHeckeSummandHom η s
        ((IdealEuler.primeExponentEquiv (𝓞 F)) d).val)
    hzero hadd habs
  have hfac : (fun p : IsDedekindDomain.HeightOneSpectrum (𝓞 F) =>
      (1 - IdealEuler.idealHeckeSummandHom η s
        ((IdealEuler.primeExponentEquiv (𝓞 F)) (Finsupp.single p 1)).val)⁻¹) =
      (fun p : IsDedekindDomain.HeightOneSpectrum (𝓞 F) =>
      (1 - η p.asIdeal * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹) := by
    funext p
    rw [IdealEuler.primeExponentEquiv_single, pow_one, IdealEuler.idealHeckeSummandHom_apply]
  have hval : (∑' d : IsDedekindDomain.HeightOneSpectrum (𝓞 F) →₀ ℕ,
      IdealEuler.idealHeckeSummandHom η s
        ((IdealEuler.primeExponentEquiv (𝓞 F)) d).val) = idealHeckeL η s := by
    rw [(IdealEuler.primeExponentEquiv (𝓞 F)).tsum_eq
      (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} => IdealEuler.idealHeckeSummandHom η s I.val)]
    show (∑' I : {I : Ideal (𝓞 F) // I ∈ ({J : Ideal (𝓞 F) | J ≠ ⊥})},
      IdealEuler.idealHeckeSummandHom η s I.val) = idealHeckeL η s
    rw [tsum_subtype_eq_of_support_subset (s := {I : Ideal (𝓞 F) | I ≠ ⊥}) ?_]
    · rw [idealHeckeL]
      exact tsum_congr fun I => (IdealEuler.idealHeckeSummandHom_apply η s I).symm
    · intro I hI
      exact fun h => hI (by rw [h]; exact IdealEuler.idealHeckeSummandHom_bot η s)
  rw [hfac, hval] at h1
  exact h1

theorem principal_idealHeckeL_euler_hasProd
    (F : Type) [Field F] [NumberField F] (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun p : IsDedekindDomain.HeightOneSpectrum (𝓞 F) =>
      (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹)
      (idealHeckeL (principalUnitRayCharacter F) s) := by
  classical
  have hf : (⊤ : Ideal (𝓞 F)) ≠ ⊥ := top_ne_bot
  have hη : ∀ I : Ideal (𝓞 F), ‖principalUnitRayCharacter F I‖ ≤ 1 := by
    intro I
    rw [principalUnitRayCharacter_apply]
    split <;> simp
  have h := idealHeckeL_euler_hasProd (principalUnitRayCharacter F) s hf hη hs
  have hfac : (fun p : IsDedekindDomain.HeightOneSpectrum (𝓞 F) =>
      (1 - principalUnitRayCharacter F p.asIdeal *
        (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹) =
      (fun p : IsDedekindDomain.HeightOneSpectrum (𝓞 F) =>
      (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹) := by
    funext p
    rw [principalUnitRayCharacter_apply]
    simp [p.ne_bot]
  rw [hfac] at h
  exact h

theorem principal_idealHeckeL_eq_tsum_nonzero
    (F : Type) [Field F] [NumberField F] (s : ℂ) :
    idealHeckeL (principalUnitRayCharacter F) s =
      ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥}, (Ideal.absNorm I.val : ℂ) ^ (-s) := by
  classical
  have hpt : ∀ I : {I : Ideal (𝓞 F) // I ≠ ⊥},
      principalUnitRayCharacter F I.val * (Ideal.absNorm I.val : ℂ) ^ (-s) =
        (Ideal.absNorm I.val : ℂ) ^ (-s) := by
    intro I
    rw [principalUnitRayCharacter_apply, if_neg I.2, one_mul]
  rw [idealHeckeL]
  rw [← tsum_subtype_eq_of_support_subset (s := {I : Ideal (𝓞 F) | I ≠ ⊥})
    (f := fun I : Ideal (𝓞 F) =>
      principalUnitRayCharacter F I * (Ideal.absNorm I : ℂ) ^ (-s)) ?_]
  · refine tsum_congr fun I => ?_
    exact hpt I
  · intro I hI
    exact fun h => hI (by simp [h])

theorem principal_idealHeckeL_summable
    (F : Type) [Field F] [NumberField F] (s : ℂ) (hs : 1 < s.re) :
    Summable (fun I : Ideal (𝓞 F) =>
      principalUnitRayCharacter F I * (Ideal.absNorm I : ℂ) ^ (-s)) := by
  classical
  have hf : (⊤ : Ideal (𝓞 F)) ≠ ⊥ := top_ne_bot
  have hη : ∀ I : Ideal (𝓞 F), ‖principalUnitRayCharacter F I‖ ≤ 1 := by
    intro I
    rw [principalUnitRayCharacter_apply]
    split <;> simp
  exact idealHeckeL_summable (principalUnitRayCharacter F) s hf hη hs

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PrincipalNonvanishingAtTwo
section







namespace DedekindZetaZeroFree.LargeSieve

noncomputable section
open scoped NumberField Classical

 def principalRealSeries (F : Type) [Field F] [NumberField F]
    (I : Ideal (𝓞 F)) : ℝ :=
  if I = ⊥ then 0 else (Ideal.absNorm I : ℝ) ^ (-(2 : ℝ))

private theorem summable_principalRealSeries (F : Type) [Field F] [NumberField F] :
    Summable (principalRealSeries F) :=
  summable_ideal_inverse_power F 2 (by norm_num)

private theorem principalRealSeries_nonneg (F : Type) [Field F] [NumberField F]
    (I : Ideal (𝓞 F)) : 0 ≤ principalRealSeries F I := by
  rw [principalRealSeries]
  split
  · norm_num
  · positivity

private theorem tsum_principalRealSeries_ge_one (F : Type) [Field F] [NumberField F] :
    1 ≤ ∑' I : Ideal (𝓞 F), principalRealSeries F I := by
  have h := (summable_principalRealSeries F).sum_le_tsum ({⊤} : Finset (Ideal (𝓞 F)))
    (fun i _ => principalRealSeries_nonneg F i)
  have h1 : ∑ i ∈ ({⊤} : Finset (Ideal (𝓞 F))), principalRealSeries F i = 1 := by
    simp [principalRealSeries, Ideal.absNorm_top]
  linarith [h, h1]

private theorem principalUnit_term_eq (F : Type) [Field F] [NumberField F]
    (I : Ideal (𝓞 F)) :
    principalUnitRayCharacter F I * (Ideal.absNorm I : ℂ) ^ (-(2 : ℂ))
      = (principalRealSeries F I : ℂ) := by
  rw [principalRealSeries]
  by_cases hI : I = ⊥
  · subst hI
    rw [principalUnitRayCharacter_bot]
    simp
  · rw [principalUnitRayCharacter_apply]
    simp only [hI, if_false, if_neg hI, one_mul]
    rw [Complex.ofReal_cpow (Nat.cast_nonneg (Ideal.absNorm I))]
    norm_num

private theorem idealHeckeL_principalUnit_two_eq (F : Type) [Field F] [NumberField F] :
    idealHeckeL (principalUnitRayCharacter F) (2 : ℂ)
      = ((∑' I : Ideal (𝓞 F), principalRealSeries F I : ℝ) : ℂ) := by
  unfold idealHeckeL
  rw [show (fun I : Ideal (𝓞 F) =>
      principalUnitRayCharacter F I * (Ideal.absNorm I : ℂ) ^ (-(2 : ℂ)))
      = fun I => (principalRealSeries F I : ℂ) from funext (fun I => principalUnit_term_eq F I)]
  exact (Complex.ofReal_tsum (principalRealSeries F)).symm

private theorem heckeCompletionFactor_top_two_ne_zero (F : Type) [Field F] [NumberField F] :
    heckeCompletionFactor F ⊤ (2 : ℂ) ≠ 0 := by
  rw [heckeCompletionFactor, Ideal.absNorm_top, Nat.cast_one, mul_one]
  refine mul_ne_zero ?_ (pow_ne_zero _ ?_)
  · rw [show (2 : ℂ) / 2 = 1 by norm_num, Complex.cpow_one]
    exact Int.cast_ne_zero.mpr (abs_ne_zero.mpr (NumberField.discr_ne_zero F))
  · rw [Complex.Gammaℂ_def]
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_
    · exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num : (-(2 : ℂ)) ≠ 0)).mpr
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    · intro h
      rw [Complex.Gamma_eq_zero_iff] at h
      obtain ⟨m, hm⟩ := h
      have hm' : (2 : ℝ) = -(m : ℝ) := by exact_mod_cast hm
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith

theorem principalUnitRayCharacter_summable_two
    (F : Type) [Field F] [NumberField F] :
    Summable (fun I : Ideal (𝓞 F) =>
      principalUnitRayCharacter F I * (Ideal.absNorm I : ℂ) ^ (-(2 : ℂ))) := by
  have h : Summable (fun I : Ideal (𝓞 F) => (principalRealSeries F I : ℂ)) :=
    Complex.summable_ofReal.mpr (summable_principalRealSeries F)
  exact h.congr (fun I => (principalUnit_term_eq F I).symm)

theorem idealHeckeL_principalUnit_two_real_pos
    (F : Type) [Field F] [NumberField F] :
    (idealHeckeL (principalUnitRayCharacter F) (2 : ℂ)).im = 0 ∧
      0 < (idealHeckeL (principalUnitRayCharacter F) (2 : ℂ)).re := by
  rw [idealHeckeL_principalUnit_two_eq F]
  refine ⟨by simp, ?_⟩
  rw [Complex.ofReal_re]
  exact lt_of_lt_of_le zero_lt_one (tsum_principalRealSeries_ge_one F)

theorem principalUnitHeckeWitness_Lambda_two_ne_zero
    (F : Type) [Field F] [NumberField F]
    (p : PrincipalHeckeWitness (principalUnitRayCharacter F)) :
    p.Λ (2 : ℂ) ≠ 0 := by
  have hs : HasSum (fun I : Ideal (𝓞 F) =>
      principalUnitRayCharacter F I * (Ideal.absNorm I : ℂ) ^ (-(2 : ℂ)))
      (idealHeckeL (principalUnitRayCharacter F) (2 : ℂ)) :=
    (principalUnitRayCharacter_summable_two F).hasSum
  have h := p.hasSum (2 : ℂ) (by norm_num)
  have huniq := HasSum.unique h (hs.mul_left (heckeCompletionFactor F ⊤ (2 : ℂ)))
  rw [huniq]
  refine mul_ne_zero (heckeCompletionFactor_top_two_ne_zero F) ?_
  intro hzero
  have := (idealHeckeL_principalUnit_two_real_pos F).2
  rw [hzero] at this
  simp at this

theorem principalUnitHeckeWitness_U_two_ne_zero
    (F : Type) [Field F] [NumberField F]
    (p : PrincipalHeckeWitness (principalUnitRayCharacter F)) :
    p.U (2 : ℂ) ≠ 0 := by
  have h := p.poleClearing (2 : ℂ) (by norm_num) (by norm_num)
  rw [h]
  refine mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num)) ?_
  exact principalUnitHeckeWitness_Lambda_two_ne_zero F p

end

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.EulerProductGroupingByBasePrimes
section







namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical

universe u v

theorem hasProd_tprod_finite_fibers
    {P : Type u} {Q : Type v} (c : Q → P)
    (hfinite : ∀ p, Finite {q : Q // c q = p}) (A : Q → ℂ) (z : ℂ)
    (hA : HasProd A z) :
    HasProd (fun p : P => ∏' q : {q : Q // c q = p}, A q.val) z := by
  classical
  have hfib : ∀ p : P, HasProd (fun q : {q : Q // c q = p} => A q.val)
      (∏' q : {q : Q // c q = p}, A q.val) := by
    intro p
    letI : Fintype {q : Q // c q = p} := Fintype.ofFinite _
    simpa using hasProd_fintype (fun q : {q : Q // c q = p} => A q.val)
  have hsigma : HasProd (fun x : Σ p : P, {q : Q // c q = p} => A x.2.val) z :=
    ((Equiv.sigmaFiberEquiv c).hasProd_iff).mpr hA
  exact HasProd.sigma hsigma hfib

theorem principal_idealHeckeL_euler_grouped_hasProd
    (F E : Type) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun p : IsDedekindDomain.HeightOneSpectrum (𝓞 F) =>
      ∏' Q : {Q : IsDedekindDomain.HeightOneSpectrum (𝓞 E) //
        Q.asIdeal.LiesOver p.asIdeal},
        (1 - (Ideal.absNorm Q.val.asIdeal : ℂ) ^ (-s))⁻¹)
      (idealHeckeL (principalUnitRayCharacter E) s) := by
  classical
  have h := hasProd_tprod_finite_fibers
    (fun Q : IsDedekindDomain.HeightOneSpectrum (𝓞 E) => Q.under (𝓞 F))
    (fun p => IdealEuler.finite_prime_under_fiber p)
    (fun Q => (1 - (Ideal.absNorm Q.asIdeal : ℂ) ^ (-s))⁻¹)
    (idealHeckeL (principalUnitRayCharacter E) s)
    (principal_idealHeckeL_euler_hasProd E s hs)
  refine h.congr_fun fun p => ?_
  exact Equiv.tprod_eq
    (Equiv.subtypeEquivRight fun Q =>
      (IdealEuler.under_eq_iff_liesOver Q p).symm)
    (fun Q : {Q : IsDedekindDomain.HeightOneSpectrum (𝓞 E) //
        Q.under (𝓞 F) = p} =>
      (1 - (Ideal.absNorm Q.val.asIdeal : ℂ) ^ (-s))⁻¹)

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.AbsoluteEulerProducts
section






namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical

theorem idealHeckeL_absolute_euler_product
    {F : Type} [Field F] [NumberField F] {f : Ideal (𝓞 F)}
    (η : DedekindZetaZeroFree.RayClassCharacter F f) (s : ℂ)
    (hf : f ≠ ⊥) (hη : ∀ I, ‖η I‖ ≤ 1) (hs : 1 < s.re) :
    Summable (fun I : Ideal (𝓞 F) => η I * (Ideal.absNorm I : ℂ) ^ (-s)) ∧
      HasProd (fun p : IsDedekindDomain.HeightOneSpectrum (𝓞 F) =>
        (1 - η p.asIdeal * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹)
        (idealHeckeL η s) := by
  exact ⟨idealHeckeL_summable η s hf hη hs, idealHeckeL_euler_hasProd η s hf hη hs⟩

theorem principal_idealHeckeL_absolute_euler_product
    (F : Type) [Field F] [NumberField F] (s : ℂ) (hs : 1 < s.re) :
    Summable (fun I : Ideal (𝓞 F) =>
      principalUnitRayCharacter F I * (Ideal.absNorm I : ℂ) ^ (-s)) ∧
      HasProd (fun p : IsDedekindDomain.HeightOneSpectrum (𝓞 F) =>
        (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹)
        (idealHeckeL (principalUnitRayCharacter F) s) ∧
      idealHeckeL (principalUnitRayCharacter F) s =
        ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥}, (Ideal.absNorm I.val : ℂ) ^ (-s) := by
  exact ⟨principal_idealHeckeL_summable F s hs,
    principal_idealHeckeL_euler_hasProd F s hs,
    principal_idealHeckeL_eq_tsum_nonzero F s⟩

theorem principal_idealHeckeL_euler_finite_fibers_grouped
    (F E : Type) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] (s : ℂ) (hs : 1 < s.re) :
    (∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      Finite {Q : IsDedekindDomain.HeightOneSpectrum (𝓞 E) //
        Q.asIdeal.LiesOver p.asIdeal}) ∧
      HasProd (fun p : IsDedekindDomain.HeightOneSpectrum (𝓞 F) =>
        ∏' Q : {Q : IsDedekindDomain.HeightOneSpectrum (𝓞 E) //
          Q.asIdeal.LiesOver p.asIdeal},
          (1 - (Ideal.absNorm Q.val.asIdeal : ℂ) ^ (-s))⁻¹)
        (idealHeckeL (principalUnitRayCharacter E) s) := by
  exact ⟨fun p => IdealEuler.finite_prime_liesOver (F := F) (E := E) p,
    principal_idealHeckeL_euler_grouped_hasProd F E s hs⟩

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.CompletionScaling
section






namespace DedekindZetaZeroFree.LargeSieve

noncomputable section
open scoped NumberField Classical

def heckeCompletionLogScale (F E : Type) [Field F] [NumberField F]
    [Field E] [NumberField E] (f : Ideal (𝓞 F)) : ℝ :=
  (Real.log ((NumberField.discr E).natAbs : ℝ) -
    2 * Real.log ((NumberField.discr F).natAbs : ℝ) -
    Real.log (Ideal.absNorm f : ℝ)) / 2

theorem heckeCompletionFactor_scaling
    (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    (f : Ideal (𝓞 F)) (hf : f ≠ ⊥)
    (hcomplex : NumberField.InfinitePlace.nrComplexPlaces E =
      2 * NumberField.InfinitePlace.nrComplexPlaces F) :
    ∀ s : ℂ, heckeCompletionFactor E ⊤ s =
      Complex.exp ((heckeCompletionLogScale F E f : ℂ) * s) *
        heckeCompletionFactor F ⊤ s * heckeCompletionFactor F f s := by
  intro s
  have hdE : NumberField.discr E ≠ 0 := NumberField.discr_ne_zero E
  have hdF : NumberField.discr F ≠ 0 := NumberField.discr_ne_zero F
  have hN : Ideal.absNorm f ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hf
  have hxE : (0 : ℝ) < ((NumberField.discr E).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr hdE)
  have hxF : (0 : ℝ) < ((NumberField.discr F).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr hdF)
  have hxN : (0 : ℝ) < (Ideal.absNorm f : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hbaseE : ((|NumberField.discr E| : ℤ) : ℂ) =
      (((NumberField.discr E).natAbs : ℝ) : ℂ) := by
    rw [Int.abs_eq_natAbs]; simp only [Int.cast_natCast, Complex.ofReal_natCast]
  have hbaseF : ((|NumberField.discr F| : ℤ) : ℂ) =
      (((NumberField.discr F).natAbs : ℝ) : ℂ) := by
    rw [Int.abs_eq_natAbs]; simp only [Int.cast_natCast, Complex.ofReal_natCast]
  have hbaseN : (Ideal.absNorm f : ℂ) = ((Ideal.absNorm f : ℝ) : ℂ) := by
    norm_num

  have hcore : ((|NumberField.discr E| : ℤ) : ℂ) ^ (s / 2) =
      Complex.exp ((heckeCompletionLogScale F E f : ℂ) * s) *
        ((|NumberField.discr F| : ℤ) : ℂ) ^ (s / 2) *
        (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm f : ℂ)) ^ (s / 2) := by
    rw [hbaseE, hbaseF, hbaseN, ← Complex.ofReal_mul]
    have hxFN : (0 : ℝ) < (NumberField.discr F).natAbs * (Ideal.absNorm f : ℝ) :=
      mul_pos hxF hxN
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hxE.ne'),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hxF.ne'),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hxFN.ne'),
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    unfold heckeCompletionLogScale
    rw [← Complex.ofReal_log hxE.le, ← Complex.ofReal_log hxF.le,
      ← Complex.ofReal_log hxFN.le, Real.log_mul hxF.ne' hxN.ne']
    push_cast
    ring
  have hgam : Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces E =
      Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F *
        Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F := by
    rw [hcomplex, two_mul, pow_add]
  have htopE : (Ideal.absNorm (⊤ : Ideal (𝓞 E)) : ℂ) = 1 := by
    rw [Ideal.absNorm_top]; norm_num
  have htopF : (Ideal.absNorm (⊤ : Ideal (𝓞 F)) : ℂ) = 1 := by
    rw [Ideal.absNorm_top]; norm_num
  simp only [heckeCompletionFactor]
  rw [htopE, htopF, mul_one, mul_one, hgam, hcore]
  ring

end

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PrincipalPoleClearedReflection
section






namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical

variable {F : Type} [Field F] [NumberField F]
variable {f : Ideal (𝓞 F)} {η : DedekindZetaZeroFree.RayClassCharacter F f}

theorem PrincipalHeckeWitness.U_reflection (p : PrincipalHeckeWitness η) :
    ∀ s : ℂ, p.U s = p.U (1 - s) := by

  have h_agree : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → p.U s = p.U (1 - s) := by
    intro s hs0 hs1
    have hs0' : 1 - s ≠ 0 := by
      rw [sub_ne_zero]
      exact Ne.symm hs1
    have hs1' : 1 - s ≠ 1 := by
      intro h
      exact hs0 (by
        have h2 : (1 : ℂ) + 0 = 1 + s := by simpa using sub_eq_iff_eq_add.mp h
        exact (add_left_cancel h2).symm)
    rw [p.poleClearing s hs0 hs1, p.poleClearing (1 - s) hs0' hs1',
      p.functionalEquation s hs0 hs1]
    ring

  have hfg : p.U =ᶠ[nhds (2 : ℂ)] fun s => p.U (1 - s) := by
    filter_upwards [eventually_ne_nhds (by norm_num : (2 : ℂ) ≠ 0),
      eventually_ne_nhds (by norm_num : (2 : ℂ) ≠ 1)] with s hs0 hs1
    exact h_agree s hs0 hs1
  have hg : Differentiable ℂ fun s : ℂ => p.U (1 - s) :=
    p.differentiable_U.comp ((differentiable_const (1 : ℂ)).sub differentiable_id)
  have h := AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ)
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr p.differentiable_U)
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hg) hfg
  exact fun s => congrFun h s

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.QuadraticSelfDualFunctionalEquation
section






namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical Topology

variable {F : Type} [Field F] [NumberField F]
variable {f : Ideal (𝓞 F)} {η : DedekindZetaZeroFree.RayClassCharacter F f}

private lemma conj_eq_self_of_cube_eq_self {z : ℂ} (h : z ^ 3 = z) :
    (starRingEnd ℂ) z = z := by
  have hfac : z * (z - 1) * (z + 1) = z ^ 3 - z := by ring
  have hzero : z * (z - 1) * (z + 1) = 0 := by rw [hfac, sub_eq_zero.mpr h]
  rcases mul_eq_zero.mp hzero with h' | h'
  · rcases mul_eq_zero.mp h' with h' | h'
    · rw [h']; simp
    · rw [sub_eq_zero.mp h']; simp
  · rw [add_eq_zero_iff_eq_neg.mp h']; simp

theorem rayClassCharacter_conj_of_cube_eq_self
    (hη : ∀ I : Ideal (𝓞 F), η I ^ 3 = η I) :
    ∀ I : Ideal (𝓞 F), (starRingEnd ℂ) (η I) = η I :=
  fun I => conj_eq_self_of_cube_eq_self (hη I)

theorem EntireHeckeWitness.dual_eq_self (w : EntireHeckeWitness η)
    (hη : ∀ I : Ideal (𝓞 F), η I ^ 3 = η I) :
    w.Λdual = w.Λ := by
  have hconj := rayClassCharacter_conj_of_cube_eq_self hη

  have hhalf : ∀ s : ℂ, 1 < s.re → w.Λdual s = w.Λ s := by
    intro s hs
    have hterms : (fun I : Ideal (𝓞 F) =>
        heckeCompletionFactor F f s *
          ((starRingEnd ℂ) (η I) * (Ideal.absNorm I : ℂ) ^ (-s)))
        = (fun I : Ideal (𝓞 F) =>
        heckeCompletionFactor F f s * (η I * (Ideal.absNorm I : ℂ) ^ (-s))) := by
      funext I
      rw [hconj I]
    exact (hterms ▸ w.hasSum_dual s hs).unique (w.hasSum s hs)

  funext s
  have hU : ∀ᶠ z in 𝓝 (2 : ℂ), 1 < z.re := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    exact hopen.mem_nhds (by norm_num [Complex.ofReal_re])
  have hfg : w.Λdual =ᶠ[𝓝 (2 : ℂ)] w.Λ := hU.mono (fun z hz => hhalf z hz)
  have heq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr w.differentiable_dual)
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr w.differentiable)
    isPreconnected_univ (Set.mem_univ 2) hfg
  exact heq (Set.mem_univ s)

theorem EntireHeckeWitness.selfdual_functionalEquation (w : EntireHeckeWitness η)
    (hη : ∀ I : Ideal (𝓞 F), η I ^ 3 = η I) :
    ∀ s : ℂ, w.Λ s = w.W * w.Λ (1 - s) := by
  intro s
  rw [w.functionalEquation s, congrFun (w.dual_eq_self hη) (1 - s)]

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.QuadraticFamilies.NormalizedReciprocity
section






namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical

theorem algebra_normalized_reciprocity
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) (hcq : c ∣ q)
    (hsandwich : ∀ a : Ideal (𝓞 F), Squarefree a → a ⊔ q = ⊤ →
      a ∣ Q.cond a ∧ Q.cond a ∣ a * q) :
    (∀ a : Ideal (𝓞 F), Squarefree a → a ⊔ q = ⊤ →
      ∀ n : Ideal (𝓞 F), n ⊔ q = ⊤ →
        ((Q.χ a) n = 0 ↔ n = ⊥ ∨ n ⊔ a ≠ ⊤)) ∧
    (∀ a b : Ideal (𝓞 F), Squarefree a → a ⊔ q = ⊤ →
      Squarefree b → b ⊔ q = ⊤ →
      (Q.χ a) b = (Q.χ b) a * Q.C (Q.cls a) (Q.cls b)) ∧
    (∀ a b : Ideal (𝓞 F), Squarefree a → a ⊔ q = ⊤ →
      Squarefree b → b ⊔ q = ⊤ → a ⊔ b = ⊤ → Q.cls a = Q.cls b →
      ∃ ψ : DedekindZetaZeroFree.RayClassCharacter F (a * b), ψ.IsPrimitive ∧
        ∀ n : Ideal (𝓞 F), n ⊔ q = ⊤ →
          ψ n = (Q.χ a) n * (Q.χ b) n) := by
  classical

  have hqc : q ≤ c := Ideal.le_of_dvd hcq
  have hsupc : ∀ a : Ideal (𝓞 F), a ⊔ q = ⊤ → a ⊔ c = ⊤ := fun a haq =>
    eq_top_iff.mpr (haq ▸ sup_le_sup_left hqc a)

  have hcop_mul : ∀ n m f : Ideal (𝓞 F),
      (n ⊔ (m * f) = ⊤) ↔ (n ⊔ m = ⊤ ∧ n ⊔ f = ⊤) := fun n m f => by
    simp only [← Ideal.isCoprime_iff_sup_eq, IsCoprime.mul_right_iff]

  have hcond_coprime : ∀ a : Ideal (𝓞 F), Squarefree a → a ⊔ q = ⊤ →
      ∀ n : Ideal (𝓞 F), n ⊔ q = ⊤ → (n ⊔ Q.cond a = ⊤ ↔ n ⊔ a = ⊤) := by
    intro a ha haq n hnq
    obtain ⟨hac, hca⟩ := hsandwich a ha haq
    have hle : Q.cond a ≤ a := Ideal.le_of_dvd hac
    refine ⟨fun h => le_antisymm le_top (h ▸ sup_le_sup_left hle n), fun h => ?_⟩

    have h1 : n ⊔ (a * q) = ⊤ := (hcop_mul n a q).mpr ⟨h, hnq⟩
    obtain ⟨k, hk⟩ := hca
    rw [hk] at h1
    exact ((hcop_mul n (Q.cond a) k).mp h1).1

  have h1 : ∀ a : Ideal (𝓞 F), Squarefree a → a ⊔ q = ⊤ →
      ∀ n : Ideal (𝓞 F), n ⊔ q = ⊤ →
        ((Q.χ a) n = 0 ↔ n = ⊥ ∨ n ⊔ a ≠ ⊤) := by
    intro a ha haq n hnq
    rw [quadraticFamily_eq_zero_iff Q ha (hsupc a haq) n]
    simp only [ne_eq]
    rw [not_congr (hcond_coprime a ha haq n hnq)]

  have h2 : ∀ a b : Ideal (𝓞 F), Squarefree a → a ⊔ q = ⊤ →
      Squarefree b → b ⊔ q = ⊤ →
      (Q.χ a) b = (Q.χ b) a * Q.C (Q.cls a) (Q.cls b) := by
    intro a b ha haq hb hbq
    by_cases hab : a ⊔ b = ⊤
    · exact Q.reciprocity a b ha (hsupc a haq) hb (hsupc b hbq) hab
    · have hba : b ⊔ a ≠ ⊤ := by rw [sup_comm]; exact hab
      have hza : (Q.χ a) b = 0 := (h1 a ha haq b hbq).mpr (Or.inr hba)
      have hzb : (Q.χ b) a = 0 := (h1 b hb hbq a haq).mpr (Or.inr hab)
      rw [hza, hzb, zero_mul]
  refine ⟨h1, h2, ?_⟩

  intro a b ha haq hb hbq hab hcls
  obtain ⟨ψ, hψprim, hψagree⟩ :=
    Q.product_primitive a b ha (hsupc a haq) hb (hsupc b hbq) hab hcls
  refine ⟨ψ, hψprim, fun n hnq => ?_⟩
  by_cases hcop : n ⊔ (Q.cond a * Q.cond b) = ⊤
  ·
    rw [hψagree n hcop, quadraticFamily_conj Q hb (hsupc b hbq) n]
  ·
    have hcopab : (n ⊔ (a * b) = ⊤) ↔ (n ⊔ (Q.cond a * Q.cond b) = ⊤) := by
      rw [hcop_mul, hcop_mul, hcond_coprime a ha haq n hnq,
        hcond_coprime b hb hbq n hnq]
    have hnotab : n ⊔ (a * b) ≠ ⊤ := fun h => hcop (hcopab.mp h)
    have hψ0 : ψ n = 0 := (RayOperations.eq_zero_iff ψ n).mpr (Or.inr hnotab)
    have hna : n ⊔ a ≠ ⊤ ∨ n ⊔ b ≠ ⊤ := by
      by_cases hna' : n ⊔ a = ⊤
      · right
        intro hnb'
        exact hnotab ((hcop_mul n a b).mpr ⟨hna', hnb'⟩)
      · exact Or.inl hna'
    have hprod0 : (Q.χ a) n * (Q.χ b) n = 0 := by
      rcases hna with h | h
      · rw [(h1 a ha haq n hnq).mpr (Or.inr h), zero_mul]
      · rw [(h1 b hb hbq n hnq).mpr (Or.inr h), mul_zero]
    rw [hψ0, hprod0]

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.QuadraticFamilies.UniformNormalizationData
section







namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

structure AllIndexNormalizedFamilyData {F : Type} [Field F] [NumberField F]
    {c : Ideal (𝓞 F)} (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    extends NormalizedFamilyData Q where
  original_ne_bot : c ≠ ⊥
  all_conductor_dvd : ∀ a, Squarefree a → a ⊔ c = ⊤ → Q.cond a ∣ a * bad
  all_index_dvd : ∀ a, Squarefree a → a ⊔ c = ⊤ → a ∣ Q.cond a * bad

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.RootNumberFromPositiveScaling
section






namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical

theorem rootNumber_eq_one_of_positive_scaling
    (c : ℝ) (A B L : ℂ → ℂ) (W : ℂ)
    (hA : ∀ s : ℂ, A s = A (1 - s))
    (hB : ∀ s : ℂ, B s = B (1 - s))
    (hfactor : ∀ s : ℂ, A s = Complex.exp ((c : ℂ) * s) * B s * L s)
    (hL : ∀ s : ℂ, L s = W * L (1 - s))
    (hW : ‖W‖ = 1) (hA2 : A 2 ≠ 0) : W = 1 := by

  have hA21 : A 2 = A (-1) := by
    have h := hA 2
    norm_num at h
    exact h
  have hB21 : B 2 = B (-1) := by
    have h := hB 2
    norm_num at h
    exact h
  have hLm1 : L (-1) = W * L 2 := by
    have h := hL (-1)
    norm_num at h
    exact h

  have hprod : Complex.exp ((c : ℂ) * 2) * B 2 * L 2 ≠ 0 := by
    rw [← hfactor 2]
    exact hA2
  have hB2 : B 2 ≠ 0 := fun h => hprod (by rw [h]; ring)
  have hL2 : L 2 ≠ 0 := fun h => hprod (by rw [h]; ring)
  have hBL : B 2 * L 2 ≠ 0 := mul_ne_zero hB2 hL2

  have heq :
      Complex.exp ((c : ℂ) * 2) * B 2 * L 2 =
        Complex.exp ((c : ℂ) * (-1)) * B 2 * (W * L 2) := by
    calc Complex.exp ((c : ℂ) * 2) * B 2 * L 2 = A 2 := (hfactor 2).symm
      _ = A (-1) := hA21
      _ = Complex.exp ((c : ℂ) * (-1)) * B (-1) * L (-1) := hfactor (-1)
      _ = Complex.exp ((c : ℂ) * (-1)) * B 2 * (W * L 2) := by rw [← hB21, hLm1]
  have hc' : Complex.exp ((c : ℂ) * 2) = Complex.exp ((c : ℂ) * (-1)) * W := by
    have h := heq
    rw [show Complex.exp ((c : ℂ) * 2) * B 2 * L 2 =
          Complex.exp ((c : ℂ) * 2) * (B 2 * L 2) by ring,
        show Complex.exp ((c : ℂ) * (-1)) * B 2 * (W * L 2) =
          (Complex.exp ((c : ℂ) * (-1)) * W) * (B 2 * L 2) by ring] at h
    exact mul_right_cancel₀ hBL h

  have hW3 : W = Complex.exp ((3 * c : ℝ) : ℂ) := by
    have hm : Complex.exp (c : ℂ) * Complex.exp ((c : ℂ) * 2) =
        Complex.exp (c : ℂ) * (Complex.exp ((c : ℂ) * (-1)) * W) :=
      congrArg (fun z => Complex.exp (c : ℂ) * z) hc'
    have hLHS : Complex.exp (c : ℂ) * Complex.exp ((c : ℂ) * 2) =
        Complex.exp ((3 * c : ℝ) : ℂ) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hRHS : Complex.exp (c : ℂ) * (Complex.exp ((c : ℂ) * (-1)) * W) = W := by
      rw [← mul_assoc, ← Complex.exp_add,
        show (c : ℂ) + (c : ℂ) * (-1) = 0 by ring, Complex.exp_zero, one_mul]
    rw [hLHS, hRHS] at hm
    exact hm.symm
  have hexp1 : Real.exp (3 * c) = 1 := by
    have h := hW
    rw [hW3, Complex.norm_exp] at h
    simpa using h
  have hc : c = 0 := by
    have h3 := (Real.exp_eq_one_iff (3 * c)).mp hexp1
    linarith
  rw [hW3, hc]
  simp

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Tate.ComplexTraceFourierMellinNormalization
section






namespace DedekindZetaZeroFree

noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace

def complexTracePairing (x y : ℂ) : ℝ := 2 * (x * y).re

def complexTraceFourier (f : ℂ → ℂ) (y : ℂ) : ℂ :=
  2 * ∫ x : ℂ, f x * Complex.exp (((-4 * Real.pi * (x * y).re : ℝ) : ℂ) * Complex.I)

def complexNormMellinIntegrand (f : ℂ → ℂ) (s : ℝ) (x : ℂ) : ℂ :=
  if x = 0 then 0 else f x * ((‖x‖ ^ 2) ^ (s - 1) : ℝ)

def complexNormMellin (f : ℂ → ℂ) (s : ℝ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ x : ℂ, complexNormMellinIntegrand f s x

def IsComplexAnnular (f : ℂ → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      tsupport f ⊆ {x : ℂ | a ≤ ‖x‖ ∧ ‖x‖ ≤ b}

theorem complexTraceFourier_eq_fourier (f : ℂ → ℂ) (y : ℂ) :
    complexTraceFourier f y =
      2 * FourierTransform.fourier f (2 * (starRingEnd ℂ) y) := by
  rw [complexTraceFourier, Real.fourier_eq']
  congr 1
  apply integral_congr_ae
  filter_upwards with v

  have hinner : ⟪v, 2 * (starRingEnd ℂ) y⟫_ℝ = 2 * (v * y).re := by
    rw [Complex.inner]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    norm_num
    ring
  rw [hinner]
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 1
  congr 1
  push_cast
  ring

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Tate.ComplexFourierGaussianPairing
section






namespace DedekindZetaZeroFree

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

private theorem gaussInt (t : ℝ) (ht : 0 < t) :
    Integrable (fun y : ℂ => (Real.exp (-2 * Real.pi * t * ‖y‖ ^ 2) : ℂ)) volume := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := ℂ) (b := (2 * Real.pi * t : ℝ)) (by simp; positivity) 0 0
  simpa only [zero_mul, add_zero, Complex.ofReal_exp, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_pow, neg_mul] using h
private theorem kernelInt (f : ℂ → ℂ) (hf : IsComplexAnnular f) (t : ℝ) (ht : 0 < t) :
    Integrable (fun p : ℂ × ℂ => f p.1 *
      Complex.exp (((-4 * Real.pi * (p.1 * p.2).re : ℝ) : ℂ) * Complex.I) *
      (Real.exp (-2 * Real.pi * t * ‖p.2‖ ^ 2) : ℂ)) (volume.prod volume) := by
  have hfc : Continuous f := hf.1.continuous
  have hfi : Integrable f volume := hfc.integrable_of_hasCompactSupport hf.2.1
  apply (hfi.norm.mul_prod (gaussInt t ht).norm).mono
  · exact (by fun_prop : Continuous (fun p : ℂ × ℂ => f p.1 *
      Complex.exp (((-4 * Real.pi * (p.1 * p.2).re : ℝ) : ℂ) * Complex.I) *
      (Real.exp (-2 * Real.pi * t * ‖p.2‖ ^ 2) : ℂ))).aestronglyMeasurable
  · filter_upwards with p
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_norm]
    exact le_rfl
private theorem kernelEval (t : ℝ) (ht : 0 < t) (x : ℂ) :
    (∫ y : ℂ, Complex.exp (((-4 * Real.pi * (x * y).re : ℝ) : ℂ) * Complex.I) *
      (Real.exp (-2 * Real.pi * t * ‖y‖ ^ 2) : ℂ)) =
    (2 * (t : ℂ))⁻¹ * (Real.exp (-2 * Real.pi * ‖x‖ ^ 2 / t) : ℂ) := by
  have hinner (y : ℂ) : ⟪y, 2 * (starRingEnd ℂ) x⟫_ℝ = 2 * (x * y).re := by
    rw [Complex.inner]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    norm_num
    ring
  have hid : (fun y : ℂ => (Real.exp (-2 * Real.pi * t * ‖y‖ ^ 2) : ℂ)) =
    (fun y : ℂ => Complex.exp (-(2 * Real.pi * t : ℂ) * (‖y‖ : ℂ) ^ 2)) := by
    ext y
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hFour : (∫ y : ℂ, Complex.exp (((-4 * Real.pi * (x * y).re : ℝ) : ℂ) * Complex.I) *
      (Real.exp (-2 * Real.pi * t * ‖y‖ ^ 2) : ℂ)) =
    FourierTransform.fourier (fun y : ℂ => (Real.exp (-2 * Real.pi * t * ‖y‖ ^ 2) : ℂ))
      (2 * (starRingEnd ℂ) x) := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with y
    rw [hinner]
    simp only [smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [hFour, hid, fourier_gaussian_innerProductSpace (by simp; positivity)]
  have hn : ‖(2 : ℂ) * (starRingEnd ℂ) x‖ = 2 * ‖x‖ := by
    simp [norm_mul, Complex.norm_conj]
  rw [hn]
  simp only [Complex.finrank_real_complex]
  norm_num
  congr 1
  · have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp
  · congr 1
    push_cast
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp

theorem complexTraceFourier_gaussian_pairing (f : ℂ → ℂ) (hf : IsComplexAnnular f)
    (t : ℝ) (ht : 0 < t) :
    (∫ y : ℂ, complexTraceFourier f y *
      (Real.exp (-2 * Real.pi * t * ‖y‖ ^ 2) : ℂ) ∂(volume : Measure ℂ)) =
    (t : ℂ)⁻¹ * (∫ x : ℂ, f x *
      (Real.exp (-2 * Real.pi * ‖x‖ ^ 2 / t) : ℂ) ∂(volume : Measure ℂ)) := by
  calc
    _ = 2 * ∫ y : ℂ, ∫ x : ℂ, f x *
        Complex.exp (((-4 * Real.pi * (x * y).re : ℝ) : ℂ) * Complex.I) *
        (Real.exp (-2 * Real.pi * t * ‖y‖ ^ 2) : ℂ) := by
      simp only [integral_mul_const, complexTraceFourier]
      simp only [mul_assoc, integral_const_mul]
    _ = 2 * ∫ x : ℂ, ∫ y : ℂ, f x *
        Complex.exp (((-4 * Real.pi * (x * y).re : ℝ) : ℂ) * Complex.I) *
        (Real.exp (-2 * Real.pi * t * ‖y‖ ^ 2) : ℂ) := by
      rw [← integral_integral_swap (kernelInt f hf t ht)]
    _ = 2 * ∫ x : ℂ, f x * ((2 * (t : ℂ))⁻¹ *
        (Real.exp (-2 * Real.pi * ‖x‖ ^ 2 / t) : ℂ)) := by
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      rw [show (∫ y : ℂ, f x *
        Complex.exp (((-4 * Real.pi * (x * y).re : ℝ) : ℂ) * Complex.I) *
        (Real.exp (-2 * Real.pi * t * ‖y‖ ^ 2) : ℂ)) =
        f x * ∫ y : ℂ,
        Complex.exp (((-4 * Real.pi * (x * y).re : ℝ) : ℂ) * Complex.I) *
        (Real.exp (-2 * Real.pi * t * ‖y‖ ^ 2) : ℂ) by
          simp only [mul_assoc, integral_const_mul]]
      rw [kernelEval t ht x]
    _ = _ := by
      rw [show (fun x : ℂ => f x * ((2 * (t : ℂ))⁻¹ *
        (Real.exp (-2 * Real.pi * ‖x‖ ^ 2 / t) : ℂ))) =
        (fun x : ℂ => (2 * (t : ℂ))⁻¹ * (f x *
        (Real.exp (-2 * Real.pi * ‖x‖ ^ 2 / t) : ℂ))) by ext x; ring]
      rw [integral_const_mul, ← mul_assoc]
      congr 1
      simp only [mul_inv_rev]
      ring

end
end DedekindZetaZeroFree

end
