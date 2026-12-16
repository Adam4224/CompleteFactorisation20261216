-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0395
public import DZ436.P0362
public import DZ436.P0394
public import DZ436.P0323
public import DZ436.P0422
public import DZ436.P0249
public import DZ436.P0257
public import DZ436.P0343
public import DZ436.P0284

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.CuspCoordinatesAndTruncation
section








noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology ENNReal NNReal
open MeasureTheory

namespace DedekindZetaZeroFree
namespace KPMsClearedTruncationL2

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev G := KPGlobalTorusFunctionData.G F ζ hζ
abbrev X := KPSmoothLocalQuotientCharts.X F ζ hζ
abbrev Additive := KPGlobalTorusFunctionData.Adeles F
abbrev AdditiveQuotient := Additive F ⧸ NumberField.AdeleRing.principalSubgroup (NumberField.RingOfIntegers F) F
abbrev Level := KPMsRationalCompactCrossPairing.Level F ζ hζ
abbrev Iwasawa := KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ
abbrev ModelData := KPMsRationalCompactCrossPairing.ModelData F ζ hζ

variable (C : ModelData F ζ hζ) (D : Iwasawa F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (A : KPMsRationalCompactCrossPairing.RawCompactComparison F ζ hζ C D R P H)
variable (U : Level F ζ hζ)

abbrev Stage (T : KPGlobalEisensteinData.CompactTypeStage
    ((KPGlobalTorusFunctionData.borelRightTranslation F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0)).comp D.K.subtype)) :=
  KPMsRationalCompactCrossPairing.sourceStage F ζ hζ D U T

def stageToFixedPlus (T) : Stage F ζ hζ D U T →ₗ[ℂ]
    KPMsRationalCompactCrossPairing.fixedPlus F ζ hζ D U := by
  exact { toFun := fun v => ⟨⟨v.val, Submodule.mem_iSup_of_mem U (Submodule.mem_iSup_of_mem T v.property)⟩, by intro g u; obtain ⟨j, hj, heq⟩ := u.property; have hh := v.property.1.2 ⟨j, hj⟩; have h := congrArg (fun f => f.val g) hh; change v.val.val (g * j.val) = v.val.val g at h; change j.val = u.val at heq; rwa [heq] at h⟩, map_add' := by intros; rfl, map_smul' := by intros; rfl }

def smoothSpace : Submodule ℂ (X F ζ hζ → ℂ) where
  carrier := {f | KPSmoothActualFlowData.SmoothAutomorphic F ζ hζ f ∧
    (∀ g (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U),
      f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (g * u.val)) =
        f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) ∧
    (∀ g (ε : rootsOfUnity 3 F),
      f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (g * KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε)) =
      (KPSmoothLocalQuotientCharts.ordinaryGenuine F ζ hζ ε : ℂ) *
        f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g))}
  zero_mem' := by refine ⟨⟨continuous_const, fun x => contDiff_const⟩, ?_, ?_⟩ <;> simp
  add_mem' := by intro f g hf hg; exact ⟨⟨hf.1.1.add hg.1.1, fun x => (hf.1.2 x).add (hg.1.2 x)⟩, fun x u => congrArg₂ (· + ·) (hf.2.1 x u) (hg.2.1 x u), fun x ε => by change f _ + g _ = _ * (f _ + g _); rw [hf.2.2 x ε, hg.2.2 x ε, mul_add]⟩
  smul_mem' := by intro c f hf; exact ⟨⟨continuous_const.smul hf.1.1, fun x => contDiff_const.smul (hf.1.2 x)⟩, fun x u => congrArg (c • ·) (hf.2.1 x u), fun x ε => by change c * f _ = _ * (c * f _); rw [hf.2.2 x ε]; ring⟩

def smoothDerivatives : List (KPSmoothActualFlowData.B F) →
    smoothSpace F ζ hζ U →ₗ[ℂ] C(X F ζ hζ, ℂ) := fun w =>
  { toFun := fun v =>
      ⟨KPSmoothActualFlowData.wordDerivative F ζ hζ w v.val,
        ActualWordSpatial.word_continuous F ζ hζ U v.val v.property.1 v.property.2.1 w⟩
    map_add' := fun v u => ContinuousMap.ext fun x => congrFun
      (ActualWordLinearity.word_add F ζ hζ v.val u.val v.property.1 u.property.1 w) x
    map_smul' := fun c v => ContinuousMap.ext fun x => congrFun
      (ActualWordLinearity.word_smul F ζ hζ c v.val v.property.1 w) x }

def stageDerivatives (T) : List (KPSmoothActualFlowData.B F) →
    Stage F ζ hζ D U T →ₗ[ℂ] C(G F ζ hζ, ℂ) :=
  NativeStageJets.stageWords F ζ hζ D U T

def rationalLift (γ : Matrix.ProjGenLinGroup (Fin 2) F) : G F ζ hζ :=
  KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.rationalHom F ζ hζ
      (Classical.choose (Matrix.ProjGenLinGroup.mk_surjective γ)))

theorem rationalLift_mk (m : Matrix.GeneralLinearGroup (Fin 2) F) :
    rationalLift F ζ hζ (Matrix.ProjGenLinGroup.mk m) =
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.rationalHom F ζ hζ m) := by let n := Classical.choose (Matrix.ProjGenLinGroup.mk_surjective (Matrix.ProjGenLinGroup.mk m)); have hn : Matrix.ProjGenLinGroup.mk n = Matrix.ProjGenLinGroup.mk m := Classical.choose_spec (Matrix.ProjGenLinGroup.mk_surjective (Matrix.ProjGenLinGroup.mk m)); obtain ⟨z, hz⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hn; let φ := (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp (KPAdelicCoverRestrictedProduct.rationalHom F ζ hζ); have hscalar : φ (Matrix.GeneralLinearGroup.scalar (Fin 2) z) = 1 := KPRationalAdelicSplitting.rationalScalars_le_ker F ζ hζ ⟨z, rfl⟩; change φ n = φ m; rw [← hz, map_mul, hscalar, mul_one]

def rationalCosetLift (q : KPChamberBruhatTwoCells.RationalQuotient F) : G F ζ hζ :=
  rationalLift F ζ hζ (Quotient.out q)

structure Continuation (T) where
  dx : Measure (Additive F)
  dq : Measure (AdditiveQuotient F)
  additiveHaar : dx.IsAddHaarMeasure
  probability : IsProbabilityMeasure dq
  compatibleHaar : KPChamberAdditivePeriodization.CompatibleHaar F dx dq
  E : ℂ → Stage F ζ hζ D U T →ₗ[ℂ] (X F ζ hζ → ℂ)
  M : ℂ → Stage F ζ hζ D U T →ₗ[ℂ]
    KPMsRationalCompactCrossPairing.fixedMinus F ζ hζ D U
  chamber_summable : ∀ s : ℂ, (1 / 3 : ℝ) < s.re → ∀ v g,
    KPGlobalEisensteinData.EisensteinSummable (rationalCosetLift F ζ hζ)
      (A.sourceFlat s (stageToFixedPlus F ζ hζ D U T v).val).val g
  chamber_agreement : ∀ s : ℂ, ∀ hs : (1 / 3 : ℝ) < s.re, ∀ v g,
    E s v (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) =
      KPGlobalEisensteinData.eisenstein (rationalCosetLift F ζ hζ)
        (A.sourceFlat s (stageToFixedPlus F ζ hζ D U T v).val).val g
        (chamber_summable s hs v g)
  intertwiner_integrable : ∀ s : ℂ, (1 / 3 : ℝ) < s.re → ∀ v g,
    KPGlobalEisensteinData.IntertwinerIntegrable dx
      (rationalLift F ζ hζ
        (KPChamberBruhatTwoCells.rationalWeyl F))
      (KPGlobalTorusFunctionData.N F ζ hζ)
      (A.sourceFlat s (stageToFixedPlus F ζ hζ D U T v).val).val g
  intertwiner_agreement : ∀ s : ℂ, ∀ hs : (1 / 3 : ℝ) < s.re, ∀ v g,
    (A.targetFlat s (M s v).val).val g =
      KPGlobalEisensteinData.intertwiner dx
        (rationalLift F ζ hζ
          (KPChamberBruhatTwoCells.rationalWeyl F))
        (KPGlobalTorusFunctionData.N F ζ hζ)
        (A.sourceFlat s (stageToFixedPlus F ζ hζ D U T v).val).val g
        (intertwiner_integrable s hs v g)
  E_meromorphic : ∀ v x, MeromorphicOn (fun s => E s v x) KPContinuation.spectralDomain
  M_meromorphic : ∀ v g,
    MeromorphicOn (fun s => (A.targetFlat s (M s v).val).val g) KPContinuation.spectralDomain
  radius : ℝ
  radius_pos : 0 < radius
  ball_subset : Metric.ball (0 : ℂ) radius ⊆ KPContinuation.spectralDomain
  clearedE : ℂ → Stage F ζ hζ D U T →ₗ[ℂ] smoothSpace F ζ hζ U
  clearedM : ℂ → Stage F ζ hζ D U T →ₗ[ℂ]
    KPMsRationalCompactCrossPairing.fixedMinus F ζ hζ D U
  clearsE : ∀ s ∈ Metric.ball 0 radius, s ≠ 0 → ∀ v, (clearedE s v).val = s • E s v
  clearsM : ∀ s ∈ Metric.ball 0 radius, s ≠ 0 → ∀ v, clearedM s v = s • M s v
  smooth_holomorphic : ∀ f : ℂ → Stage F ζ hζ D U T,
    KPGlobalEisensteinData.SmoothHolomorphicOn (stageDerivatives F ζ hζ D U T) f
      (Metric.ball 0 radius) →
    KPGlobalEisensteinData.SmoothHolomorphicOn (smoothDerivatives F ζ hζ U)
      (fun s => clearedE s (f s)) (Metric.ball 0 radius)
  scattering_holomorphic : ∀ f : ℂ → Stage F ζ hζ D U T,
    KPGlobalEisensteinData.SmoothHolomorphicOn (stageDerivatives F ζ hζ D U T) f
      (Metric.ball 0 radius) → ∀ g,
    AnalyticOnNhd ℂ (fun s => (A.targetFlat s (clearedM s (f s)).val).val g)
      (Metric.ball 0 radius)

variable {F ζ hζ C D R P H A U}
variable {T} (B : Continuation F ζ hζ C D R P H A U T)

def g (f : ℂ → Stage F ζ hζ D U T) (s : ℂ) := B.clearedM s (f s)

abbrev Atlas := H.atlas (A.atlasLevel U)
abbrev Cusp := KPMsFixedHaarDisintegration.CuspIndex (Atlas (A := A) (U := U))

def cuspRepresentative (j : Cusp (A := A) (U := U)) : G F ζ hζ :=
  rationalLift F ζ hζ
    (((Atlas (A := A) (U := U)).cuspAtlas j.1).representative j.2)

def cuspEnd (j : Cusp (A := A) (U := U)) (Y : ℝ) : Set (X F ζ hζ) :=
  (P.projection (A.atlasLevel U)) ⁻¹'
    (KPFiniteCuspAtlas.componentMap F ζ hζ (A.atlasLevel U)
      ((Atlas (A := A) (U := U)).representative j.1) ''
      KPFiniteCuspAtlas.endSet F
        (KPCuspGenuineMonodromy.Component F ζ hζ (A.atlasLevel U)
          ((Atlas (A := A) (U := U)).representative j.1))
        (((Atlas (A := A) (U := U)).cuspAtlas j.1).representative j.2)
        (KPMsFixedHaarDisintegration.logHeight (F := F) Y))

theorem cuspLift_exists (j : Cusp (A := A) (U := U)) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff
      (Atlas (A := A) (U := U)) Y) (x : X F ζ hζ) (hx : x ∈ cuspEnd j Y) :
    ∃ g : G F ζ hζ,
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g = x ∧
      ∃ (a : KPSmoothActualFlowData.GInfinity F) (p : KPCuspCharts.Cross F)
        (t : ℝ) (ε : rootsOfUnity 3 F)
        (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U),
        KPMsFixedHaarDisintegration.logHeight (F := F) Y < t ∧
        KPMsFixedHaarDisintegration.archBasepoint F a =
          KPCuspSiegel.action F
            (((Atlas (A := A) (U := U)).cuspAtlas j.1).representative j.2)
            (KPCuspCharts.toArch F (p,t)) ∧
        g = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
          ((Atlas (A := A) (U := U)).representative j.1).val *
          KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val := by
  obtain ⟨g, hg, hframe⟩ := KPMsActualCuspSource.cusp_lift_exists (H := H) (A.atlasLevel U) (A.level_matching U) j Y x hx
  exact ⟨g, hg, hframe.2⟩

def cuspLift (j : Cusp (A := A) (U := U)) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff
      (Atlas (A := A) (U := U)) Y) (x : X F ζ hζ) : G F ζ hζ :=
  if hx : x ∈ cuspEnd j Y then Classical.choose (cuspLift_exists j Y hY x hx)
    else Quotient.out x

def cuspRadius (j : Cusp (A := A) (U := U)) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff
      (Atlas (A := A) (U := U)) Y) (x : X F ζ hζ) :
    KPMsFixedHaarDisintegration.Radius :=
  ⟨((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D
    ((cuspRepresentative j)⁻¹ * cuspLift j Y hY x) : ℝ≥0) : ℝ), by exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))⟩

 theorem iwasawaNorm_torus_mul (t : KPGlobalTorusFunctionData.E F ζ hζ)
    (g : G F ζ hζ) :
    KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D (t.val * g) =
      KPGlobalTorusFunctionData.delta F ζ hζ t *
      KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g := by
  let D' : KPGlobalTorusBorelNormTwistTransport.IwasawaData F ζ hζ :=
    ⟨D.K, D.compact, D.decomposition, D.overlap⟩
  have hh := KPGlobalTorusBorelNormTwistTransport.iwasawaNorm_borel_mul
    F ζ hζ D' t 0 g
  have hn : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
    (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  simpa only [hn, mul_one, KPGlobalTorusBorelNormTwistTransport.iwasawaNorm,
    KPGlobalTorusBorelTwistCompatibility.iwasawaNorm, D'] using hh

def cuspAngular (j : Cusp (A := A) (U := U)) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff
      (Atlas (A := A) (U := U)) Y) (x : X F ζ hζ) :
    KPMsRationalCompactCrossPairing.NormOne F ζ hζ D :=
  ⟨(KPMsFixedHaarDisintegration.radialSection F ζ hζ
      (H.disintegration (A.atlasLevel U)).radial.slot (cuspRadius j Y hY x))⁻¹ *
    (cuspRepresentative j)⁻¹ * cuspLift j Y hY x, by
    let rad := (H.disintegration (A.atlasLevel U)).radial
    let r := cuspRadius j Y hY x
    let t := KPGlobalTorusFunctionData.torusArchChart F ζ hζ
      (KPMsFixedHaarDisintegration.positiveSlots F rad.slot r)
    let g := (cuspRepresentative j)⁻¹ * cuspLift j Y hY x
    have hd : KPGlobalTorusFunctionData.delta F ζ hζ t =
        KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g := by
      apply Units.ext
      apply NNReal.eq
      change ((KPGlobalTorusFunctionData.ideleAbs F
        (KPGlobalTorusFunctionData.p F ζ hζ t) : ℝ≥0) : ℝ) = _
      rw [rad.lift_ratio r]
      exact rad.ell_norm r
    rw [mul_assoc]
    change KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D
      ((t⁻¹).val * g) = 1
    rw [iwasawaNorm_torus_mul (D := D), map_inv, hd, inv_mul_cancel]⟩

run_cmd Lean.Elab.Command.liftTermElabM do
  let _ ← Lean.Meta.getEqnsFor?
    ``DedekindZetaZeroFree.KPMsClearedTruncationL2.cuspAngular
  pure ()

end KPMsClearedTruncationL2
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Approximation.UpperRoots.ConjugatedLevelReduction
section






noncomputable section
open scoped Classical NumberField

namespace DedekindZetaZeroFree.KPMsResidualTailRestoration.SharpConstantTerm.FiberStability

variable {F : Type} [Field F] [NumberField F]
variable {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

theorem finite_root_reduction
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (σ c : KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (n : IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers F) F →
      KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (hn : Continuous n) (hn0 : n 0 = 1)
    (z : IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers F) F) :
    ∃ b : F, c⁻¹ * σ *
      n (z - algebraMap F
        (IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers F) F) b) *
      σ⁻¹ * c ∈ U.toOpenSubgroup := by
  let f := fun w => c⁻¹ * σ * n (z - w) * σ⁻¹ * c
  have hf : Continuous f := by
    fun_prop
  have hfz : f z = 1 := by
    dsimp [f]
    rw [sub_self, hn0]
    group
  have hopen : IsOpen (f ⁻¹' (U.toOpenSubgroup : Set _)) :=
    U.toOpenSubgroup.isOpen.preimage hf
  have hz : z ∈ f ⁻¹' (U.toOpenSubgroup : Set _) := by
    change f z ∈ U.toOpenSubgroup
    rw [hfz]
    exact U.toOpenSubgroup.one_mem
  obtain ⟨b, hb⟩ := (finiteAdele_dense F).exists_mem_open hopen ⟨z, hz⟩
  exact ⟨b, hb⟩

end DedekindZetaZeroFree.KPMsResidualTailRestoration.SharpConstantTerm.FiberStability

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.PGL.Horospheres.RationalRootAction
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Matrix

namespace DedekindZetaZeroFree.KPMsResidualTailRestoration.SharpConstantTerm.FiberStability

theorem upper_root_action (z : ℂ) (q : KPArch.H3) :
    KPArch.action (KubotaRankTwo.n ℂ z) q = (q.1 + z, q.2) := by
  apply Prod.ext
  · simp [KPArch.action, KPArch.actionDenominator, KubotaRankTwo.coe_n]
  · simp [KPArch.action, KPArch.actionDenominator, KPArch.height,
      KubotaRankTwo.coe_n, Matrix.det_fin_two]

theorem projective_action_mk (g : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (q : KPArch.H3) :
    KPArch.action (Matrix.ProjGenLinGroup.mk g).out q = KPArch.action g q := by
  have he : Matrix.ProjGenLinGroup.mk (Matrix.ProjGenLinGroup.mk g).out =
      Matrix.ProjGenLinGroup.mk g := Quotient.out_eq _
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp he
  calc
    _ = KPArch.action ((Matrix.ProjGenLinGroup.mk g).out *
        Matrix.GeneralLinearGroup.scalar (Fin 2) u) q := by
      rw [(KPArch.action_laws _ _ _).2, KPArch.scalar_action]
    _ = KPArch.action g q := congrArg (fun k => KPArch.action k q) hu

theorem projective_action_mul (g h : Matrix.ProjGenLinGroup (Fin 2) ℂ)
    (q : KPArch.H3) :
    KPArch.action (g * h).out q =
      KPArch.action g.out (KPArch.action h.out q) := by
  have he : g * h = Matrix.ProjGenLinGroup.mk (g.out * h.out) := by
    rw [map_mul]
    exact congrArg₂ (· * ·) (Quotient.out_eq g).symm (Quotient.out_eq h).symm
  rw [he, projective_action_mk, (KPArch.action_laws _ _ _).2]

variable {F : Type} [Field F] [NumberField F]

theorem archBasepoint_mul (g h : KPSmoothActualFlowData.GInfinity F) :
    KPMsFixedHaarDisintegration.archBasepoint F (g * h) = fun i =>
      KPArch.action (g (KPCusp.complexPlace F i)).out
        (KPMsFixedHaarDisintegration.archBasepoint F h i) := by
  funext i
  exact projective_action_mul _ _ _

def archRoot (z : NumberField.InfinitePlace F → ℂ) :
    KPSmoothActualFlowData.GInfinity F :=
  fun v => Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n ℂ (z v))

def translateCross (z : NumberField.InfinitePlace F → ℂ)
    (p : KPCuspCharts.Cross F) : KPCuspCharts.Cross F :=
  (fun i => p.1 i + z (KPCusp.complexPlace F i), p.2)

theorem projective_action_inv_cancel (g : Matrix.ProjGenLinGroup (Fin 2) ℂ)
    (q : KPArch.H3) :
    KPArch.action g⁻¹.out (KPArch.action g.out q) = q := by
  rw [← projective_action_mul, inv_mul_cancel]
  have he : (1 : Matrix.ProjGenLinGroup (Fin 2) ℂ) =
      Matrix.ProjGenLinGroup.mk 1 := (map_one _).symm
  rw [he, projective_action_mk]
  exact (KPArch.action_laws 1 1 q).1

theorem archBasepoint_conjugated_root
    (σ a : KPSmoothActualFlowData.GInfinity F)
    (z : NumberField.InfinitePlace F → ℂ) (p : KPCuspCharts.Cross F) (t : ℝ)
    (ha : KPMsFixedHaarDisintegration.archBasepoint F a = fun i =>
      KPArch.action (σ (KPCusp.complexPlace F i)).out
        (KPCuspCharts.toArch F (p,t) i)) :
    KPMsFixedHaarDisintegration.archBasepoint F
      (σ * archRoot z * σ⁻¹ * a) = fun i =>
      KPArch.action (σ (KPCusp.complexPlace F i)).out
        (KPCuspCharts.toArch F (translateCross z p,t) i) := by
  funext i
  rw [archBasepoint_mul]
  change KPArch.action ((σ (KPCusp.complexPlace F i) *
      archRoot z (KPCusp.complexPlace F i)) *
      (σ (KPCusp.complexPlace F i))⁻¹).out
    (KPMsFixedHaarDisintegration.archBasepoint F a i) = _
  rw [ha, projective_action_mul, projective_action_mul,
    projective_action_inv_cancel]
  congr 1
  rw [archRoot, projective_action_mk, upper_root_action]
  rfl

def archRational (σ : KPCuspArithmetic.PGL2 F) :
    KPSmoothActualFlowData.GInfinity F := fun v =>
  Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map v.embedding σ.out)

theorem archRational_action (σ : KPCuspArithmetic.PGL2 F)
    (q : KPFiniteCuspAtlas.SymmetricSpace F) :
    (fun i => KPArch.action (archRational σ (KPCusp.complexPlace F i)).out (q i)) =
      KPCuspSiegel.action F σ q := by
  have he : σ = Matrix.ProjGenLinGroup.mk σ.out := (Quotient.out_eq σ).symm
  conv_rhs => rw [he, KPCuspSiegel.action_mk]
  funext i
  exact projective_action_mk _ _

theorem archBasepoint_rational_conjugated_root
    (σ : KPCuspArithmetic.PGL2 F) (a : KPSmoothActualFlowData.GInfinity F)
    (z : NumberField.InfinitePlace F → ℂ) (p : KPCuspCharts.Cross F) (t : ℝ)
    (ha : KPMsFixedHaarDisintegration.archBasepoint F a =
      KPCuspSiegel.action F σ (KPCuspCharts.toArch F (p,t))) :
    KPMsFixedHaarDisintegration.archBasepoint F
      (archRational σ * archRoot z * (archRational σ)⁻¹ * a) =
        KPCuspSiegel.action F σ (KPCuspCharts.toArch F (translateCross z p,t)) := by
  rw [← archRational_action] at ha ⊢
  exact archBasepoint_conjugated_root _ _ _ _ _ ha

end DedekindZetaZeroFree.KPMsResidualTailRestoration.SharpConstantTerm.FiberStability

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cusps.FullFrameRootNormalization
section






noncomputable section
open scoped NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace DedekindZetaZeroFree.KPGlobalResidualKernel.RawStageL2.Measurability
open KPAdelicCoverRestrictedProduct

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem finiteProjection_local_infinite (v : NumberField.InfinitePlace F)
    (g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl v)) :
    KPCuspGenuineMonodromy.finiteProjection F ζ hζ
      (scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inl v) g)) = 1 := by
  classical
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (RingHom.snd _ _)
    (restrictedProjection F ζ hζ (localToRestricted F ζ hζ (Sum.inl v) g))) = 1
  have he : Matrix.GeneralLinearGroup.map (RingHom.snd _ _)
      (restrictedProjection F ζ hζ (localToRestricted F ζ hζ (Sum.inl v) g)) = 1 := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    apply Subtype.ext
    funext q
    have h := restrictedProjection_eval F ζ hζ (localToRestricted F ζ hζ (Sum.inl v) g) (Sum.inr q)
    have hn : localToRestricted F ζ hζ (Sum.inl v) g (Sum.inr q) = 1 := by
      exact RestrictedProduct.mulSingle_eq_of_ne' _ _ (by simp)
    rw [hn, map_one] at h
    convert congrArg (fun m => m i j) h using 1
    · rfl
    · by_cases hij : i = j <;> subst_vars <;> simp [Matrix.one_apply, *] <;> rfl
  rw [he, map_one]

theorem finiteProjection_archimedeanInsertion (a : KPSmoothActualFlowData.GInfinity F) :
    KPCuspGenuineMonodromy.finiteProjection F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a) = 1 := by
  unfold KPSmoothActualFlowData.archimedeanInsertion
  rw [map_list_prod]
  simp only [List.map_map, Function.comp_def, finiteProjection_local_infinite]
  simp

theorem finiteProjection_rationalLift (σ : KPCuspArithmetic.PGL2 F) :
    KPCuspGenuineMonodromy.finiteProjection F ζ hζ
      (KPMsClearedTruncationL2.rationalLift F ζ hζ σ) = KPFiniteComponents.diagonal F σ := by
  obtain ⟨m, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective σ
  rw [KPMsClearedTruncationL2.rationalLift_mk]
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (RingHom.snd _ _)
    (projection F ζ hζ (rationalHom F ζ hζ m))) = _
  exact congrArg (fun k => Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.map (RingHom.snd _ _) k))
      (projection_rationalSection F ζ hζ m)

variable {F ζ hζ}
local instance : MulAction (KPCuspArithmetic.PGL2 F) (KPArch.Space (KPCuspLogShape.dimension F)) :=
  KPCuspSiegel.instMulActionPGL2SpaceDimension F
open KPMsClearedTruncationL2
open KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent
variable {C : ModelData F ζ hζ} {D : Iwasawa F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable {A : KPMsRationalCompactCrossPairing.RawCompactComparison F ζ hζ C D R P H}
variable {U : Level F ζ hζ}

end DedekindZetaZeroFree.KPGlobalResidualKernel.RawStageL2.Measurability

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cusps.SphericalChartModulus
section






noncomputable section
open scoped Classical NumberField Topology NNReal

namespace DedekindZetaZeroFree.KPMsResidualTailRestoration.OutgoingTailL2.RadialComparison.SphericalModulus.NormalForm

open KPMsClearedTruncationL2

variable {F : Type} [Field F] [NumberField F]
variable {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {C : ModelData F ζ hζ} {D : Iwasawa F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable {A : KPMsRationalCompactCrossPairing.RawCompactComparison F ζ hζ C D R P H}
variable {U : Level F ζ hζ}

private theorem chart_projection_aux (j : Cusp (A := A) (U := U))
    (a : KPSmoothActualFlowData.GInfinity F) (ε : rootsOfUnity 3 F)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U) :
    P.projection (A.atlasLevel U) (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
        ((Atlas (A := A) (U := U)).representative j.1).val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val)) =
      Quotient.mk _ (KPMsFixedHaarDisintegration.archBasepoint F a,
        (Atlas (A := A) (U := U)).representative j.1) := by
  have hu := u.property
  simp only [A.level_matching U] at hu
  obtain ⟨uf, huf, heq⟩ := hu
  let uf' : (A.atlasLevel U).toOpenSubgroup := ⟨uf, huf⟩
  have heq' : uf'.val.val = u.val := heq
  have hcentre : (KPCuspGenuineMonodromy.central F ζ hζ ε).val =
      KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε := rfl
  rw [← heq', ← hcentre]
  simp only [mul_assoc]
  rw [← Subgroup.coe_mul, ← Subgroup.coe_mul, P.formula]
  apply Quotient.sound
  change (KPFiniteCuspAtlas.sphericalRelation F ζ hζ (A.atlasLevel U)).r _ _
  refine ⟨1, ε⁻¹, uf'⁻¹, by simp, ?_⟩
  simp only [map_one, one_mul, mul_assoc]
  have hc : KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹ *
      (Atlas (A := A) (U := U)).representative j.1 =
      (Atlas (A := A) (U := U)).representative j.1 *
        KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹ := by
    apply Subtype.ext
    exact (Subgroup.mem_center_iff.mp
      (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ
        ⟨ε⁻¹, rfl⟩) _).symm
  rw [← mul_assoc (KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹), hc]
  simp [map_inv, mul_assoc]

theorem spherical_modulus_of_cusp_basepoint
    (j : Cusp (A := A) (U := U)) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff
      (Atlas (A := A) (U := U)) Y)
    (a : KPSmoothActualFlowData.GInfinity F) (p : KPCuspCharts.Cross F)
    (t : ℝ) (ε : rootsOfUnity 3 F)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U)
    (ht : KPMsFixedHaarDisintegration.logHeight (F := F) Y < t)
    (ha : KPMsFixedHaarDisintegration.archBasepoint F a =
      KPCuspSiegel.action F
        (((Atlas (A := A) (U := U)).cuspAtlas j.1).representative j.2)
        (KPCuspCharts.toArch F (p,t))) :
    (H.disintegration (A.atlasLevel U)).modulus
      (P.projection (A.atlasLevel U)
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
          (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
            ((Atlas (A := A) (U := U)).representative j.1).val *
            KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val))) =
      Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t) := by
  have hd : (0 : ℝ) < (KPCuspLogShape.dimension F : ℝ) := by
    exact_mod_cast KPCuspLogShape.dimension_pos F H.totallyComplex
  have hd2 : (0 : ℝ) < 2 * (KPCuspLogShape.dimension F : ℝ) := by linarith
  have hlog : Real.log Y < 2 * (KPCuspLogShape.dimension F : ℝ) * t := by
    have h1 : Real.log Y < t * (2 * (KPCuspLogShape.dimension F : ℝ)) :=
      (div_lt_iff₀ hd2).mp ht
    linarith [mul_comm t (2 * (KPCuspLogShape.dimension F : ℝ))]
  have hYexp : Y < Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t) :=
    (Real.log_lt_iff_lt_exp hY.1).mp hlog
  let r : Set.Ioi Y := ⟨Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t), hYexp⟩
  have hrval : r.val = Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t) := rfl
  have hlh : KPMsFixedHaarDisintegration.logHeight (F := F) r.val = t := by
    rw [KPMsFixedHaarDisintegration.logHeight, hrval, Real.log_exp]
    exact mul_div_cancel_left₀ t (ne_of_gt hd2)
  have hproj := chart_projection_aux (A := A) (U := U) j a ε u
  rw [hproj, ha]
  set S : KPCuspCharts.Shape F :=
    KPMsFixedHaarDisintegration.sectionShape F H.totallyComplex
      ((H.disintegration (A.atlasLevel U)).radial.slot)
      ⟨r.val, lt_trans hY.1 r.property⟩ with hS
  let p₀ : KPCuspCharts.Cross F := (p.1, p.2 - S)
  have hcross : (p₀.1, p₀.2 + S) = p := by
    apply Prod.ext
    · rfl
    · dsimp only [p₀]; exact sub_add_cancel p.2 S
  have hcoord : ((p₀.1, p₀.2 + S),
      KPMsFixedHaarDisintegration.logHeight (F := F) r.val) = (p, t) := by
    rw [hcross, hlh]
  have hchart : (H.disintegration (A.atlasLevel U)).chart Y hY
      (⟨j, Quotient.mk _ p₀⟩, r) =
      Quotient.mk _ (KPCuspSiegel.action F
        (((Atlas (A := A) (U := U)).cuspAtlas j.1).representative j.2)
        (KPCuspCharts.toArch F (p,t)),
        (Atlas (A := A) (U := U)).representative j.1) := by
    rw [(H.disintegration (A.atlasLevel U)).chart_formula Y hY j p₀ r]
    simp only [KPFiniteCuspAtlas.componentMap, KPCuspSiegel.projection,
      Quotient.lift_mk]
    rw [← hS, hcoord]
    rfl
  rw [← hchart, (H.disintegration (A.atlasLevel U)).chart_modulus Y hY _ r]

end DedekindZetaZeroFree.KPMsResidualTailRestoration.OutgoingTailL2.RadialComparison.SphericalModulus.NormalForm

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Approximation.UpperRoots.FiniteRootReduction
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField

namespace DedekindZetaZeroFree.KPMsResidualTailRestoration.SharpConstantTerm.FiberStability
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def finiteParameter (z : IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers F) F) :
    KPMsClearedTruncationL2.Additive F := (0,z)

theorem finite_root_mem
    (z : IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers F) F) :
    KPGlobalTorusFunctionData.N F ζ hζ (finiteParameter F z) ∈
      KPFiniteCuspAtlas.FiniteCover F ζ hζ := by
  rw [MonoidHom.mem_ker]
  unfold KPGlobalTorusFunctionData.N KPAdelicCoverRestrictedProduct.scalarQuotient
    KPCuspGenuineMonodromy.archProjection
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply]
  rw [QuotientGroup.lift_mk']
  simp only [MonoidHom.comp_apply, KPAdelicCoverRestrictedProduct.projection_amalgamation]
  funext w
  change Matrix.ProjGenLinGroup.mk
    (KPAdelicCoverRestrictedProduct.matrixEval F (Sum.inl w)
      (KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ
        (KPGlobalTorusFunctionData.rootTuple F ζ hζ (finiteParameter F z)))) = 1
  change Matrix.ProjGenLinGroup.mk
    (KPLocalCover.projection F ζ hζ (Sum.inl w)
      (KPStandardLocalRootLifts.N F ζ hζ (Sum.inl w)
        (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inl w) (finiteParameter F z)))) = 1
  simp [finiteParameter, KPAdelicCoverRestrictedProduct.adeleEval,
    KPStandardLocalRootLifts.N, KPLocalCover.sectionMap, KPLocalCover.projection,
    KubotaRankTwo.n, RingHom.fst]
  have he : Matrix.GeneralLinearGroup.mkOfDetNeZero
      (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F (Sum.inl w)))
      (by simp [Matrix.det_fin_two]) = 1 := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
  change Matrix.GeneralLinearGroup.mkOfDetNeZero
      (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F (Sum.inl w))) _ ∈ _
  exact he.symm ▸ Subgroup.one_mem _

def finiteRoot
    (z : IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers F) F) :
    KPFiniteCuspAtlas.FiniteCover F ζ hζ :=
  ⟨KPGlobalTorusFunctionData.N F ζ hζ (finiteParameter F z), finite_root_mem F ζ hζ z⟩

@[simp] theorem finiteRoot_zero : finiteRoot F ζ hζ 0 = 1 := by
  apply Subtype.ext
  change KPGlobalTorusFunctionData.N F ζ hζ 0 = 1
  change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPRationalAdelicSplitting.N F ζ hζ 0) = 1
  rw [KPRationalAdelicSplitting.N_zero, map_one]

open KPAdelicCoverRestrictedProduct
attribute [local instance] localTopology

private theorem finiteRoot_integral_iff
    (q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
    (x : q.adicCompletion F) : x ∈ KPTameCompact.O F q ↔ x ∈ q.adicCompletionIntegers F := by
  letI : ValuativeRel (q.adicCompletion F) := ClassFieldTheory.finitePlaceCompletionValuativeRel F q
  change (ValuativeRel.valuation (q.adicCompletion F)) x ≤ 1 ↔ Valued.v x ≤ 1
  rw [← Valuation.vle_one_iff]
  letI : Valued.v.Compatible := Valuation.Compatible.ofValuation
    (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ)))
  exact Valuation.vle_one_iff Valued.v

private theorem finiteRoot_good
    (q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
    (hq : ¬ Bad F q) (t : KPTameCompact.O F q) :
    KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) t ∈ compact F ζ hζ (Sum.inr q) := by
  simp only [compact, finiteCompact, dif_neg hq]
  refine ⟨KPStandardLocalRootLifts.integralN F q t, ?_⟩
  exact (KPStandardLocalRootLifts.N_eq_compact F ζ hζ q
    (fun h3 => hq (Or.inr h3)) t).symm

 def finiteRootTupleHom :
    Multiplicative (IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers F) F) →*
      RestrictedCover F ζ hζ where
  toFun z := KPGlobalTorusFunctionData.rootTuple F ζ hζ (finiteParameter F z.toAdd)
  map_one' := by
    apply Subtype.ext
    funext v
    change KPStandardLocalRootLifts.N F ζ hζ v (adeleEval F v 0) = 1
    rw [map_zero, KPStandardLocalRootLifts.N_zero]
  map_mul' z w := by
    apply Subtype.ext
    funext v
    change KPStandardLocalRootLifts.N F ζ hζ v
      (adeleEval F v (finiteParameter F (z.toAdd + w.toAdd))) =
        KPStandardLocalRootLifts.N F ζ hζ v (adeleEval F v (finiteParameter F z.toAdd)) *
        KPStandardLocalRootLifts.N F ζ hζ v (adeleEval F v (finiteParameter F w.toAdd))
    have he : finiteParameter F (z.toAdd + w.toAdd) =
        finiteParameter F z.toAdd + finiteParameter F w.toAdd := by
      apply Prod.ext
      · exact (add_zero 0).symm
      · rfl
    rw [he, map_add, KPStandardLocalRootLifts.N_add]

private theorem finiteRootTupleHom_continuous : Continuous (finiteRootTupleHom F ζ hζ) := by
  letI : ∀ v : KPHilbert.Place F, IsTopologicalGroup (KPLocalCover.CubicGL2Raw F ζ hζ v) := by
    intro v
    cases v with
    | inl w => exact (KPLocalChartTopology.complex_topological_cover F ζ hζ w).2.2.1
    | inr q => exact (KPLocalChartTopology.finite_topological_group F ζ hζ q _
        (depth_admissible F ζ hζ q)).2.2
  letI : Fact (∀ v, IsOpen (compact F ζ hζ v : Set (KPLocalCover.CubicGL2Raw F ζ hζ v))) :=
    ⟨compact_open F ζ hζ⟩
  apply continuous_of_continuousAt_one (finiteRootTupleHom F ζ hζ)
  let U : Set (Multiplicative (IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers F) F)) :=
    {z | ∀ q, ¬ Bad F q → z.toAdd q ∈ q.adicCompletionIntegers F}
  have hO : ∀ q : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F),
      IsOpen (q.adicCompletionIntegers F : Set (q.adicCompletion F)) := by
    intro q
    exact Valued.isOpen_valuationSubring _
  have hU : IsOpen U :=
    (RestrictedProduct.isOpen_forall_imp_mem hO).preimage continuous_id
  have h1 : (1 : Multiplicative (IsDedekindDomain.FiniteAdeleRing
      (NumberField.RingOfIntegers F) F)) ∈ U := by
    intro q hq
    exact zero_mem _
  let S : Set (KPHilbert.Place F) := {v | match v with | .inl _ => True | .inr q => ¬Bad F q}
  have hS : Filter.cofinite ≤ Filter.principal S := by
    rw [Filter.le_principal_iff]
    change ∀ᶠ v in Filter.cofinite, v ∈ S
    rw [Filter.eventually_cofinite, ← Set.finite_preimage_inl_and_inr]
    constructor
    · exact Set.toFinite _
    · simpa [S] using bad_finite F
  let f : U → RestrictedProduct (fun v => KPLocalCover.CubicGL2Raw F ζ hζ v)
      (fun v => (compact F ζ hζ v : Set _)) (Filter.principal S) :=
    fun z => ⟨(finiteRootTupleHom F ζ hζ z.val).val, by
      intro v hv
      cases v with
      | inl w => exact Subgroup.mem_top ((finiteRootTupleHom F ζ hζ z.val).val (Sum.inl w))
      | inr q => exact finiteRoot_good F ζ hζ q hv ⟨z.val.toAdd q, (finiteRoot_integral_iff F q _).mpr (z.property q hv)⟩⟩
  have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr (by
    apply continuous_pi
    intro v
    cases v with
    | inl w =>
      change Continuous (fun z : U => KPStandardLocalRootLifts.N F ζ hζ (Sum.inl w) 0)
      exact continuous_const
    | inr q =>
      exact (KPStandardLocalRootLifts.finite_N_continuous F ζ hζ q _
        (depth_admissible F ζ hζ q)).comp
          ((RestrictedProduct.continuous_eval q).comp continuous_subtype_val))
  have hr : Continuous (U.domRestrict (finiteRootTupleHom F ζ hζ)) :=
    (RestrictedProduct.continuous_inclusion hS).comp hf
  exact (continuousOn_iff_continuous_restrict.mpr hr).continuousAt (hU.mem_nhds h1)

theorem finiteRoot_continuous : Continuous (finiteRoot F ζ hζ) := by
  apply Continuous.subtype_mk
  change Continuous (fun z => scalarQuotient F ζ hζ
    (amalgamation F ζ hζ (finiteRootTupleHom F ζ hζ (Multiplicative.ofAdd z))))
  have ha : Continuous (amalgamation F ζ hζ) := QuotientGroup.continuous_mk
  have hs : Continuous (scalarQuotient F ζ hζ) := QuotientGroup.continuous_mk
  exact hs.comp (ha.comp (finiteRootTupleHom_continuous F ζ hζ))

theorem canonical_finite_root_reduction
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (σ c : KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (z : IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers F) F) :
    ∃ b : F, c⁻¹ * σ *
      finiteRoot F ζ hζ (z - algebraMap F
        (IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers F) F) b) *
      σ⁻¹ * c ∈ U.toOpenSubgroup := by
  exact finite_root_reduction U σ c (finiteRoot F ζ hζ)
    (finiteRoot_continuous F ζ hζ) (finiteRoot_zero F ζ hζ) z

end DedekindZetaZeroFree.KPMsResidualTailRestoration.SharpConstantTerm.FiberStability

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Unipotent.RationalFrameConjugation
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField
namespace DedekindZetaZeroFree.KPMsResidualTailRestoration.SharpConstantTerm.FiberStability
open KPAdelicCoverRestrictedProduct
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem archProjection_compare (g : KPCubicCoverConstruction.AdelicPGL2Cover F ζ hζ)
    (w : NumberField.InfinitePlace F) :
    PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g w =
      Matrix.ProjGenLinGroup.map
        (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom
        (KPCuspGenuineMonodromy.archProjection F ζ hζ g w) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (splitScalarSubgroup F ζ hζ) g
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _ (projection F ζ hζ g)) =
    Matrix.ProjGenLinGroup.map _ (Matrix.ProjGenLinGroup.mk (matrixEval F (Sum.inl w) (projection F ζ hζ g)))
  rw [Matrix.ProjGenLinGroup.map_mk, Matrix.GeneralLinearGroup.map_comp]
  rfl

theorem insertion_commutes_cover (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    Commute (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a) c.val := by
  have hc : c.val ∈ (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ).ker := by
    rw [MonoidHom.mem_ker]
    funext w
    rw [archProjection_compare]
    have he := c.property
    rw [MonoidHom.mem_ker] at he
    rw [he]
    exact map_one _
  have hm := (PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ).choose_spec.2.2.2.1
  rw [hm] at hc
  exact RepresentationTheory.ArchFiniteSplitting.insertion_commutes_finite F ζ hζ a ⟨c.val, hc⟩

def complexParameter (a : NumberField.InfiniteAdeleRing F) : NumberField.InfinitePlace F → ℂ :=
  fun w => NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F ζ hζ w) (a w)

private theorem map_upper {K L : Type} [Field K] [Field L] (f : K →+* L) (t : K) :
    Matrix.GeneralLinearGroup.map f (KubotaRankTwo.n K t) = KubotaRankTwo.n L (f t) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map_apply, KubotaRankTwo.coe_n]

theorem root_arch_insertion (a : NumberField.InfiniteAdeleRing F) :
    KPGlobalTorusFunctionData.N F ζ hζ (a,0) =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (archRoot (complexParameter F ζ hζ a)) := by
  unfold archRoot
  rw [(KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.2.2]
  simp only [map_upper]
  have he : ∀ w, (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm (complexParameter F ζ hζ a w) = a w := by
    intro w
    exact RingEquiv.symm_apply_apply _ _
  simp only [complexParameter, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply]
  let l := (Finset.univ : Finset (NumberField.InfinitePlace F)).toList
  let f := fun w => localToRestricted F ζ hζ (Sum.inl w)
    (KPStandardLocalRootLifts.N F ζ hζ (Sum.inl w) (a w))
  have ht : KPGlobalTorusFunctionData.rootTuple F ζ hζ (a,0) = (l.map f).prod := by
    apply Subtype.ext
    funext v
    let p : RestrictedCover F ζ hζ →* KPLocalCover.CubicGL2Raw F ζ hζ v :=
      RestrictedProduct.evalMonoidHom (KPLocalCover.CubicGL2Raw F ζ hζ)
        (B := compact F ζ hζ) v
    change _ = p ((l.map f).prod)
    rw [map_list_prod]
    simp only [List.map_map, Function.comp_def]
    cases v with
    | inl w =>
      rw [List.prod_map_eq_pow_single w (fun v => p (f v)) (by
        intro v hv _
        simp [p, f, localToRestricted, RestrictedProduct.mulSingleMonoidHom_apply,
          RestrictedProduct.coe_mulSingle_apply, hv])]
      have hc : l.count w = 1 := List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp [l])
      rw [hc, pow_one]
      simp [p, f, localToRestricted, RestrictedProduct.mulSingleMonoidHom_apply,
        KPGlobalTorusFunctionData.rootTuple, adeleEval, RingHom.fst]
    | inr q =>
      have hf : ∀ w, p (f w) = 1 := by
        intro w
        simp [p, f, localToRestricted, RestrictedProduct.mulSingleMonoidHom_apply,
          RestrictedProduct.coe_mulSingle_apply]
      simp [hf, KPGlobalTorusFunctionData.rootTuple, adeleEval, RingHom.snd, KPStandardLocalRootLifts.N_zero]
      change KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) 0 = 1
      exact KPStandardLocalRootLifts.N_zero F ζ hζ (Sum.inr q)
  change scalarQuotient F ζ hζ (amalgamation F ζ hζ (KPGlobalTorusFunctionData.rootTuple F ζ hζ (a,0))) = _
  rw [ht, map_list_prod, map_list_prod]
  simp only [List.map_map]
  rfl

private theorem projective_equiv_injective {K L : Type} [Field K] [Field L]
    (e : K ≃+* L) : Function.Injective (Matrix.ProjGenLinGroup.map (n := Fin 2) e.toRingHom) := by
  intro x y h
  have h' := congrArg (Matrix.ProjGenLinGroup.map e.symm.toRingHom) h
  simp only [← MonoidHom.comp_apply, ← Matrix.ProjGenLinGroup.map_comp] at h'
  simpa using h'

theorem complex_kernel_mem {g : KPCubicCoverConstruction.AdelicPGL2Cover F ζ hζ}
    (hg : PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g = 1) :
    g ∈ KPFiniteCuspAtlas.FiniteCover F ζ hζ := by
  rw [MonoidHom.mem_ker]
  funext w
  apply projective_equiv_injective
    (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w))
  rw [← archProjection_compare, hg]
  exact (map_one _).symm

theorem rationalLift_archProjection (σ : KPCuspArithmetic.PGL2 F) :
    PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ
      (KPMsClearedTruncationL2.rationalLift F ζ hζ σ) = archRational σ := by
  have hs : σ = Matrix.ProjGenLinGroup.mk σ.out := (Quotient.out_eq σ).symm
  rw [hs, KPMsClearedTruncationL2.rationalLift_mk]
  funext w
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _
    (projection F ζ hζ (rationalSection F ζ hζ σ.out))) = _
  rw [projection_rationalSection]
  have hmap : (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom.comp
      ((adeleEval F (Sum.inl w)).comp (algebraMap F (Adeles F))) = w.embedding := by
    ext x
    change NumberField.InfinitePlace.Completion.extensionEmbedding w
      (algebraMap F w.Completion x) = w.embedding x
    rw [AbsoluteValue.Completion.algebraMap_def, WithAbs.algebraMap_right_apply,
      Algebra.algebraMap_self_apply]
    simp
  change Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.map _ (Matrix.GeneralLinearGroup.map _ σ.out)) = _
  simp only [← MonoidHom.comp_apply, ← Matrix.GeneralLinearGroup.map_comp]
  rw [RingHom.comp_assoc, hmap]
  unfold archRational
  simp only [MonoidHom.comp_apply]
  rw [← Matrix.ProjGenLinGroup.map_mk, ← Matrix.ProjGenLinGroup.map_mk]
  exact congrArg (Matrix.ProjGenLinGroup.map w.embedding)
    (Quotient.out_eq (Matrix.ProjGenLinGroup.mk σ.out)).symm

theorem rationalLift_split (σ : KPCuspArithmetic.PGL2 F) :
    ∃ s : KPFiniteCuspAtlas.FiniteCover F ζ hζ,
      KPMsClearedTruncationL2.rationalLift F ζ hζ σ =
        KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (archRational σ) * s.val := by
  let r := KPMsClearedTruncationL2.rationalLift F ζ hζ σ
  let i := KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (archRational σ)
  have hm : i⁻¹ * r ∈ KPFiniteCuspAtlas.FiniteCover F ζ hζ := by
    apply complex_kernel_mem
    rw [map_mul, map_inv]
    change (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ
      (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ (archRational σ)))⁻¹ *
      PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ r = 1
    rw [PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion, rationalLift_archProjection,
      inv_mul_cancel]
  exact ⟨⟨i⁻¹ * r, hm⟩, by change r = i * (i⁻¹ * r); group⟩

private theorem conjugation_split {G : Type} [Group G] (i s z n : G)
    (hsz : Commute s z) (his : Commute i s) (hin : Commute i n) :
    (i * s) * (z * n) * (i * s)⁻¹ =
      (i * z * i⁻¹) * (s * n * s⁻¹) := by
  rw [mul_inv_rev, hsz.mul_mul_mul_comm]
  have hsi : Commute (s * n) i⁻¹ := (his.symm.mul_left hin.symm).inv_right
  calc
    i * z * (s * n) * (s⁻¹ * i⁻¹) =
        (i * z) * (s * n) * (i⁻¹ * s⁻¹) := by rw [his.symm.inv_left.inv_right.eq]
    _ = (i * z) * i⁻¹ * ((s * n) * s⁻¹) := by
      exact (hsi.mul_mul_mul_comm (i * z) s⁻¹).trans (by group)
    _ = _ := by group

theorem conjugated_root_split (σ : KPCuspArithmetic.PGL2 F)
    (s : KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (hs : KPMsClearedTruncationL2.rationalLift F ζ hζ σ =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (archRational σ) * s.val)
    (a : NumberField.InfiniteAdeleRing F)
    (z : IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers F) F) :
    KPMsClearedTruncationL2.rationalLift F ζ hζ σ *
      KPGlobalTorusFunctionData.N F ζ hζ (a,z) *
      (KPMsClearedTruncationL2.rationalLift F ζ hζ σ)⁻¹ =
    KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (archRational σ * archRoot (complexParameter F ζ hζ a) * (archRational σ)⁻¹) *
      (s * finiteRoot F ζ hζ z * s⁻¹).val := by
  have he : (a,z) = (a, (0 : IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers F) F)) + (0,z) := by
    apply Prod.ext <;> simp
  rw [he, KPGlobalTorusFunctionData.N_add, root_arch_insertion, hs]
  change (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (archRational σ) * s.val) *
    (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (archRoot (complexParameter F ζ hζ a)) *
      (finiteRoot F ζ hζ z).val) *
    (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (archRational σ) * s.val)⁻¹ =
    _ * (s.val * (finiteRoot F ζ hζ z).val * s.val⁻¹)
  rw [conjugation_split _ _ _ _
    (insertion_commutes_cover F ζ hζ _ s).symm
    (insertion_commutes_cover F ζ hζ _ s)
    (insertion_commutes_cover F ζ hζ _ (finiteRoot F ζ hζ z))]
  congr 1
  obtain ⟨ih, hih⟩ := RepresentationTheory.ArchFiniteSplitting.insertion_hom F ζ hζ
  change _ = RepresentationTheory.ArchFiniteSplitting.insertion F ζ hζ _
  rw [← hih, map_mul, map_mul, map_inv]
  simp only [hih]
  rfl

end DedekindZetaZeroFree.KPMsResidualTailRestoration.SharpConstantTerm.FiberStability

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.SphericalProjectionProperness
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
open scoped Classical NumberField Topology
open Topology

namespace DedekindZetaZeroFree.KPGlobalResidualKernel.RawStageL2.TruncatedEstimate.CompactCore.ArchimedeanGeometry

open KPMsResidualTailRestoration.SharpConstantTerm.FiberStability
open KPGlobalResidualKernel.RawStageL2.Measurability

section ActualGeometry

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem actual_arch_finite_transport_homeomorph : ∃ e : (KPSmoothActualFlowData.GInfinity F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) ≃ₜ
    KPMsFixedHaarDisintegration.Cover F ζ hζ,
    ∀ a c, e (a,c) = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val := by
  obtain ⟨e, he, _, _, hker, _, _⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  have hf : PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ = KPFiniteCuspAtlas.FiniteCover F ζ hζ := by
    rw [← hker]
    ext g
    simp only [MonoidHom.mem_ker]
    constructor
    · intro h
      funext w
      have hw := congrFun h w
      rw [archProjection_compare] at hw
      let e := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)
      change Matrix.ProjGenLinGroup.map e.toRingHom
        (KPCuspGenuineMonodromy.archProjection F ζ hζ g w) = 1 at hw
      have hh := congrArg (Matrix.ProjGenLinGroup.map e.symm.toRingHom) hw
      simpa only [← MonoidHom.comp_apply, ← Matrix.ProjGenLinGroup.map_comp,
        RingEquiv.symm_toRingHom_comp_toRingHom, Matrix.ProjGenLinGroup.map_id, MonoidHom.id_apply,
        map_one, Pi.one_apply] using hh
    · intro h
      funext w
      rw [archProjection_compare, h]
      exact map_one _
  let ee : (KPSmoothActualFlowData.GInfinity F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) ≃ₜ
      KPMsFixedHaarDisintegration.Cover F ζ hζ :=
    (Homeomorph.prodCongr (Homeomorph.refl _)
      (Homeomorph.setCongr (congrArg (fun L : Subgroup (KPMsFixedHaarDisintegration.Cover F ζ hζ) =>
        (L : Set (KPMsFixedHaarDisintegration.Cover F ζ hζ))) hf.symm))).trans e.toHomeomorph
  exact ⟨ee, fun a c => he a _⟩

theorem rational_lift_finite_factor_mod_center (γ : KPCuspArithmetic.PGL2 F) :
    ∃ ε : rootsOfUnity 3 F,
      KPMsClearedTruncationL2.rationalLift F ζ hζ γ =
        KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (archRational γ) *
          ((KPCuspGenuineMonodromy.central F ζ hζ ε *
            KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ) : KPFiniteCuspAtlas.FiniteCover F ζ hζ) := by
  obtain ⟨s, hs⟩ := rationalLift_split F ζ hζ γ
  have hp := congrArg (KPCuspGenuineMonodromy.finiteProjection F ζ hζ) hs
  simp only [finiteProjection_rationalLift, map_mul, finiteProjection_archimedeanInsertion,
    one_mul] at hp
  have hf : KPCuspGenuineMonodromy.finiteBase F ζ hζ s =
      KPCuspGenuineMonodromy.finiteBase F ζ hζ
        (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ) := by
    rw [← MonoidHom.comp_apply, (KPCuspGenuineMonodromy.finite_cover_exact F ζ hζ).2.2.2.1]
    exact hp.symm
  have hm : s * (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ)⁻¹ ∈
      (KPCuspGenuineMonodromy.central F ζ hζ).range := by
    rw [(KPCuspGenuineMonodromy.finite_cover_exact F ζ hζ).2.1, MonoidHom.mem_ker,
      map_mul, map_inv, hf, mul_inv_cancel]
  obtain ⟨ε, hε⟩ := hm
  refine ⟨ε, ?_⟩
  have he : s = KPCuspGenuineMonodromy.central F ζ hζ ε *
      KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ := by
    rw [hε]
    group
  exact hs.trans (congrArg (fun c : KPFiniteCuspAtlas.FiniteCover F ζ hζ =>
    KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (archRational γ) * c.val) he)

private theorem basepoint_eq_smul (g : KPSmoothActualFlowData.GInfinity F) :
    KPMsFixedHaarDisintegration.archBasepoint F g =
      (fun i => g (KPCusp.complexPlace F i) • ((0,0) : KPArch.H3)) := by
  funext i
  have h := Matrix.ProjGenLinGroup.mk_smul KPArch.scalar_action
    (g (KPCusp.complexPlace F i)).out ((0,0) : KPArch.H3)
  have he : Matrix.ProjGenLinGroup.mk (g (KPCusp.complexPlace F i)).out =
      g (KPCusp.complexPlace F i) := Quotient.out_eq _
  rw [he] at h
  exact h.symm

private theorem local_basepoint_fiber_compact (x : KPArch.H3) :
    IsCompact {g : Matrix.ProjGenLinGroup (Fin 2) ℂ | g • ((0,0) : KPArch.H3) = x} := by
  have h := KPArithmeticAction.compact_transporter_of_section ((0,0) : KPArch.H3)
    KPArithmeticAction.hyperbolicProjectiveSection
    KPArithmeticAction.hyperbolicProjectiveSection_continuous
    (fun z => KPArithmeticAction.hyperbolicGLSection_action z)
    KPArithmeticAction.hyperbolic_origin_stabilizer_compact
    (isCompact_singleton (x := ((0,0) : KPArch.H3))) (isCompact_singleton (x := x))
  simpa only [Set.image_singleton, Set.singleton_inter_nonempty, Set.mem_singleton_iff,
    eq_comm] using h

theorem arch_basepoint_compact_fiber (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (x : KPFiniteCuspAtlas.SymmetricSpace F) :
    IsCompact (KPMsFixedHaarDisintegration.archBasepoint F ⁻¹' {x}) := by
  let ix : NumberField.InfinitePlace F → Fin (NumberField.InfinitePlace.nrComplexPlaces F) :=
    fun w => Fintype.equivFin {v : NumberField.InfinitePlace F // v.IsComplex}
      ⟨w, KPHilbert.infinite_isComplex F ζ hζ w⟩
  have hix : ∀ w, KPCusp.complexPlace F (ix w) = w := by
    intro w
    exact congrArg Subtype.val ((Fintype.equivFin _).symm_apply_apply _)
  have hi : ∀ i, ix (KPCusp.complexPlace F i) = i := by
    intro i
    unfold ix KPCusp.complexPlace
    convert (Fintype.equivFin {v : NumberField.InfinitePlace F // v.IsComplex}).apply_symm_apply i
  have he : KPMsFixedHaarDisintegration.archBasepoint F ⁻¹' {x} =
      {g : KPSmoothActualFlowData.GInfinity F | ∀ w, g w • ((0,0) : KPArch.H3) = x (ix w)} := by
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, basepoint_eq_smul,
      funext_iff]
    constructor
    · intro hg w
      simpa only [hix] using hg (ix w)
    · intro hg i
      simpa only [hi] using hg (KPCusp.complexPlace F i)
  rw [he]
  exact isCompact_pi_infinite fun w => local_basepoint_fiber_compact (x (ix w))

theorem arch_basepoint_continuous : Continuous (KPMsFixedHaarDisintegration.archBasepoint F) := by
  simp only [show KPMsFixedHaarDisintegration.archBasepoint F =
    (fun g i => g (KPCusp.complexPlace F i) • ((0,0) : KPArch.H3)) from funext (basepoint_eq_smul F)]
  change Continuous (fun g : KPSmoothActualFlowData.GInfinity F =>
    fun i => g (KPCusp.complexPlace F i) • ((0,0) : KPArch.H3))
  letI := KPArithmeticAction.hyperbolicContinuousSMul
  exact continuous_pi fun i => (continuous_apply _).smul continuous_const
private theorem local_bp_compact (C : Set KPArch.H3) (hC : IsCompact C) :
    IsCompact {g : Matrix.ProjGenLinGroup (Fin 2) ℂ | g • ((0,0) : KPArch.H3) ∈ C} := by
  have h := KPArithmeticAction.compact_transporter_of_section ((0,0) : KPArch.H3)
    KPArithmeticAction.hyperbolicProjectiveSection
    KPArithmeticAction.hyperbolicProjectiveSection_continuous
    (fun z => KPArithmeticAction.hyperbolicGLSection_action z)
    KPArithmeticAction.hyperbolic_origin_stabilizer_compact
    (isCompact_singleton (x := ((0,0) : KPArch.H3))) hC
  simpa only [Set.image_singleton, Set.singleton_inter_nonempty] using h

theorem arch_basepoint_compact_preimage (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (C : Set (KPFiniteCuspAtlas.SymmetricSpace F)) (hC : IsCompact C) :
    IsCompact (KPMsFixedHaarDisintegration.archBasepoint F ⁻¹' C) := by
  let ix : NumberField.InfinitePlace F → Fin (NumberField.InfinitePlace.nrComplexPlaces F) :=
    fun w => Fintype.equivFin {v : NumberField.InfinitePlace F // v.IsComplex}
      ⟨w, KPHilbert.infinite_isComplex F ζ hζ w⟩
  have hix : ∀ w, KPCusp.complexPlace F (ix w) = w := by
    intro w
    exact congrArg Subtype.val ((Fintype.equivFin _).symm_apply_apply _)
  let B : Set (KPSmoothActualFlowData.GInfinity F) :=
    {g | ∀ w, g w • ((0,0) : KPArch.H3) ∈ (fun x => x (ix w)) '' C}
  have hB : IsCompact B := isCompact_pi_infinite fun w =>
    local_bp_compact _ (hC.image (continuous_apply (ix w)))
  apply hB.of_isClosed_subset (hC.isClosed.preimage (arch_basepoint_continuous F))
  intro g hg w
  refine ⟨KPMsFixedHaarDisintegration.archBasepoint F g, hg, ?_⟩
  simp only [basepoint_eq_smul, hix]

theorem arch_basepoint_proper (ζ : F) (hζ : IsPrimitiveRoot ζ 12) : IsProperMap (KPMsFixedHaarDisintegration.archBasepoint F) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  exact ⟨arch_basepoint_continuous F, arch_basepoint_compact_preimage F ζ hζ⟩

local instance : MulAction (KPCuspArithmetic.PGL2 F) (KPFiniteCuspAtlas.SymmetricSpace F) :=
  KPCuspSiegel.instMulActionPGL2SpaceDimension F
private theorem cent_comm (ε : rootsOfUnity 3 F) (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    Commute (KPCuspGenuineMonodromy.central F ζ hζ ε) c := by
  apply Subtype.ext
  exact (Subgroup.mem_center_iff.mp
    (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨ε,rfl⟩) c).symm
private theorem q_rat (γ : KPCuspArithmetic.PGL2 F) (g : KPMsFixedHaarDisintegration.Cover F ζ hζ) :
    KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (KPMsClearedTruncationL2.rationalLift F ζ hζ γ * g) =
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g := by
  apply Eq.symm
  apply Quotient.sound
  change (QuotientGroup.rightRel (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ)) _ _
  rw [QuotientGroup.rightRel_apply]
  simp only [mul_assoc, mul_inv_cancel, mul_one]
  let m := Classical.choose (Matrix.ProjGenLinGroup.mk_surjective γ)
  exact ⟨KPRationalAdelicSplitting.rationalPGLQuotient F m,
    KPRationalAdelicSplitting.rationalPGLHom_mk F ζ hζ m⟩
private theorem remove_rat (γ : KPCuspArithmetic.PGL2 F)
    (ε : rootsOfUnity 3 F) (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    ∃ η : rootsOfUnity 3 F,
    KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
        ((KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ *
          KPCuspGenuineMonodromy.central F ζ hζ ε * c) : KPFiniteCuspAtlas.FiniteCover F ζ hζ)) =
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ ((archRational γ)⁻¹ * a) *
          ((KPCuspGenuineMonodromy.central F ζ hζ η * c) : KPFiniteCuspAtlas.FiniteCover F ζ hζ)) := by
  obtain ⟨δ,hδ⟩ := rational_lift_finite_factor_mod_center F ζ hζ γ
  refine ⟨δ⁻¹ * ε, ?_⟩
  let b := (archRational γ)⁻¹ * a
  let d := KPCuspGenuineMonodromy.central F ζ hζ (δ⁻¹ * ε) * c
  have hh : KPMsClearedTruncationL2.rationalLift F ζ hζ γ *
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ b * d.val) =
    KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
      ((KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ *
        KPCuspGenuineMonodromy.central F ζ hζ ε * c) : KPFiniteCuspAtlas.FiniteCover F ζ hζ) := by
    rw [hδ]
    have hc := insertion_commutes_cover F ζ hζ b
      (KPCuspGenuineMonodromy.central F ζ hζ δ * KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ)
    rw [mul_assoc, ← mul_assoc _ _ d.val, ← hc.eq, ← mul_assoc, ← mul_assoc,
      ← (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1, show archRational γ * b = a by dsimp [b]; group]
    rw [mul_assoc]
    congr 1
    change ((KPCuspGenuineMonodromy.central F ζ hζ δ * KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ) * d).val = _
    congr 1
    dsimp [d]
    rw [(cent_comm F ζ hζ δ _).eq, map_mul, map_inv]
    group
  rw [← hh]
  exact q_rat F ζ hζ γ _
private theorem bp_unrat (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (γ : KPCuspArithmetic.PGL2 F)
    (a : KPSmoothActualFlowData.GInfinity F) (x : KPFiniteCuspAtlas.SymmetricSpace F)
    (ha : KPMsFixedHaarDisintegration.archBasepoint F a = γ • x) :
    KPMsFixedHaarDisintegration.archBasepoint F ((archRational γ)⁻¹ * a) = x := by
  have he : (archRational γ)⁻¹ = archRational γ⁻¹ := by
    funext w
    have hh (δ : KPCuspArithmetic.PGL2 F) : archRational δ w = Matrix.ProjGenLinGroup.map w.embedding δ := by
      unfold archRational
      rw [← Matrix.ProjGenLinGroup.map_mk]
      exact congrArg (Matrix.ProjGenLinGroup.map w.embedding) (show Matrix.ProjGenLinGroup.mk δ.out = δ from Quotient.out_eq _)
    change (archRational γ w)⁻¹ = archRational γ⁻¹ w
    rw [hh, hh, map_inv]
  rw [he, archBasepoint_mul, ha, archRational_action]
  exact inv_smul_smul γ x

theorem spherical_projection_compact_fiber (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (x : KPFiniteCuspAtlas.SymmetricSpace F) (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    IsCompact (P.projection U ⁻¹' {Quotient.mk _ (x,c)}) := by
  let f := fun p : KPSmoothActualFlowData.GInfinity F × KPFiniteCuspAtlas.FiniteCover F ζ hζ =>
    KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ p.1 * p.2.val)
  have hf : Continuous f := continuous_quot_mk.comp
    (((KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd))
  let D := ⋃ ε : rootsOfUnity 3 F,
    (fun u : KPFiniteCuspAtlas.FiniteCover F ζ hζ => KPCuspGenuineMonodromy.central F ζ hζ ε * c * u) ''
      (U.toOpenSubgroup : Set (KPFiniteCuspAtlas.FiniteCover F ζ hζ))
  have hD : IsCompact D := isCompact_iUnion fun ε => U.isCompact.image
    ((continuous_const.mul continuous_const).mul continuous_id)
  have he : P.projection U ⁻¹' {Quotient.mk _ (x,c)} =
      f '' ((KPMsFixedHaarDisintegration.archBasepoint F ⁻¹' {x}) ×ˢ D) := by
    ext z
    constructor
    · intro hz
      obtain ⟨e,he⟩ := actual_arch_finite_transport_homeomorph F ζ hζ
      obtain ⟨g,rfl⟩ := Quotient.mk_surjective z
      obtain ⟨⟨a,d⟩,hd⟩ := e.surjective g
      rw [he] at hd
      subst g
      have hh : Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
          (KPMsFixedHaarDisintegration.archBasepoint F a,d) = Quotient.mk _ (x,c) := by
        change P.projection U (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ _) = _ at hz
        rw [P.formula] at hz
        exact hz
      obtain ⟨γ,ε,u,ha,hc⟩ := Quotient.exact hh.symm
      dsimp only at ha hc
      obtain ⟨η,hη⟩ := remove_rat F ζ hζ γ ε a (c * u.val)
      refine ⟨((archRational γ)⁻¹ * a, KPCuspGenuineMonodromy.central F ζ hζ η * c * u.val), ?_, ?_⟩
      · exact ⟨bp_unrat F ζ hζ γ a x ha,
          Set.mem_iUnion.mpr ⟨η, ⟨u.val,u.property,rfl⟩⟩⟩
      · dsimp only [f]
        rw [hc]
        simpa only [mul_assoc, KPSmoothLocalQuotientCharts.quotientMap] using hη.symm
    · rintro ⟨⟨a,d⟩,⟨ha,hd⟩,rfl⟩
      obtain ⟨ε,u,hu,rfl⟩ := Set.mem_iUnion.mp hd
      change P.projection U (f _) = _
      rw [P.formula]
      apply Quotient.sound
      apply (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U).symm
      refine ⟨1,ε,⟨u,hu⟩,?_,?_⟩
      · simpa only [one_smul, Set.mem_preimage, Set.mem_singleton_iff] using ha
      · simp
  rw [he]
  exact ((arch_basepoint_compact_fiber F ζ hζ x).prod hD).image hf
private theorem finite_saturation_closed
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (B : Set (KPFiniteCuspAtlas.SymmetricSpace F × KPFiniteCuspAtlas.FiniteCover F ζ hζ))
    (hB : IsClosed B) :
    IsClosed {p : KPFiniteCuspAtlas.SymmetricSpace F × KPFiniteCuspAtlas.FiniteCover F ζ hζ |
      ∃ ε : rootsOfUnity 3 F, ∃ u : U.toOpenSubgroup,
        (p.1, (KPCuspGenuineMonodromy.central F ζ hζ ε) * p.2 * u.val) ∈ B} := by
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  letI : DiscreteTopology (rootsOfUnity 3 F) := ⟨rfl⟩
  letI : CompactSpace U.toOpenSubgroup := isCompact_iff_compactSpace.mp U.isCompact
  let T := {q : (KPFiniteCuspAtlas.SymmetricSpace F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) ×
        (rootsOfUnity 3 F × U.toOpenSubgroup) |
    (q.1.1, (KPCuspGenuineMonodromy.central F ζ hζ q.2.1) * q.1.2 * q.2.2.val) ∈ B}
  have hc : Continuous (KPCuspGenuineMonodromy.central F ζ hζ) := continuous_of_discreteTopology
  have hT : IsClosed T := hB.preimage
    ((continuous_fst.comp continuous_fst).prodMk
      (((hc.comp (continuous_fst.comp continuous_snd)).mul
        (continuous_snd.comp continuous_fst)).mul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
  convert isClosedMap_fst_of_compactSpace T hT using 1
  ext p
  simp only [Set.mem_image, T, Set.mem_setOf_eq, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨ε,u,h⟩
    exact ⟨p.1,p.2,ε,u,h,rfl⟩
  · rintro ⟨x,c,ε,u,h,rfl⟩
    exact ⟨ε,u,h⟩

theorem spherical_projection_isClosedMap (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ) : IsClosedMap (P.projection U) := by
  intro A hA
  let f := fun p : KPSmoothActualFlowData.GInfinity F × KPFiniteCuspAtlas.FiniteCover F ζ hζ =>
    KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ p.1 * p.2.val)
  have hf : Continuous f := continuous_quot_mk.comp
    (((KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd))
  let H := Prod.map (KPMsFixedHaarDisintegration.archBasepoint F) (id : KPFiniteCuspAtlas.FiniteCover F ζ hζ → _)
  let B := H '' (f ⁻¹' A)
  have hB : IsClosed B := ((arch_basepoint_proper F ζ hζ).prodMap isProperMap_id).isClosedMap _ (hA.preimage hf)
  letI := KPFiniteCuspAtlas.sphericalRelation F ζ hζ U
  rw [← isQuotientMap_quotient_mk'.isClosed_preimage]
  have he : (Quotient.mk' : KPFiniteCuspAtlas.SymmetricSpace F × KPFiniteCuspAtlas.FiniteCover F ζ hζ →
      KPMsFixedHaarDisintegration.Spherical F ζ hζ U) ⁻¹' (P.projection U '' A) =
      {p : KPFiniteCuspAtlas.SymmetricSpace F × KPFiniteCuspAtlas.FiniteCover F ζ hζ |
        ∃ ε : rootsOfUnity 3 F, ∃ u : U.toOpenSubgroup,
          (p.1, KPCuspGenuineMonodromy.central F ζ hζ ε * p.2 * u.val) ∈ B} := by
    ext p
    constructor
    · rintro ⟨z,hz,hp⟩
      obtain ⟨e,he⟩ := actual_arch_finite_transport_homeomorph F ζ hζ
      obtain ⟨g,rfl⟩ := Quotient.mk_surjective z
      obtain ⟨⟨a,d⟩,hd⟩ := e.surjective g
      rw [he] at hd
      subst g
      have hh : Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
          (KPMsFixedHaarDisintegration.archBasepoint F a,d) = Quotient.mk _ p := by
        change P.projection U (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ _) = _ at hp
        rw [P.formula] at hp
        exact hp
      obtain ⟨γ,ε,u,ha,hc⟩ := Quotient.exact hh.symm
      dsimp only at ha hc
      obtain ⟨η,hη⟩ := remove_rat F ζ hζ γ ε a (p.2 * u.val)
      refine ⟨η,u,((archRational γ)⁻¹ * a, KPCuspGenuineMonodromy.central F ζ hζ η * p.2 * u.val), ?_, ?_⟩
      · change f _ ∈ A
        have hh : f ((archRational γ)⁻¹ * a, KPCuspGenuineMonodromy.central F ζ hζ η * p.2 * u.val) =
            KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
              (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * d.val) := by
          dsimp only [f]
          rw [hc]
          simpa only [mul_assoc] using hη.symm
        rw [hh]
        exact hz
      · exact Prod.ext (bp_unrat F ζ hζ γ a p.1 ha) rfl
    · rintro ⟨ε,u,⟨a,d⟩,had,he⟩
      have ha : KPMsFixedHaarDisintegration.archBasepoint F a = p.1 := congrArg Prod.fst he
      have hd : d = KPCuspGenuineMonodromy.central F ζ hζ ε * p.2 * u.val := congrArg Prod.snd he
      refine ⟨f (a,d),had,?_⟩
      change P.projection U (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ _) = _
      rw [P.formula]
      apply Quotient.sound
      apply (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U).symm
      exact ⟨1,ε,u,by simpa using ha,by simpa using hd⟩
  rw [he]
  exact finite_saturation_closed F ζ hζ U B hB

end ActualGeometry

variable {F : Type} [Field F] [NumberField F]
variable {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

theorem spherical_projection_compact_preimage
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (C : Set (KPMsFixedHaarDisintegration.Spherical F ζ hζ U))
    (hC : IsCompact C) :
    IsCompact (P.projection U ⁻¹' C) := by
  have hp : IsProperMap (P.projection U) :=
    isProperMap_iff_isClosedMap_and_compact_fibers.mpr
      ⟨P.continuous U, spherical_projection_isClosedMap F ζ hζ P U, fun y => by
        induction y using Quotient.inductionOn with
        | h p => exact spherical_projection_compact_fiber F ζ hζ P U p.1 p.2⟩
  exact hp.isCompact_preimage hC

end DedekindZetaZeroFree.KPGlobalResidualKernel.RawStageL2.TruncatedEstimate.CompactCore.ArchimedeanGeometry

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cusps.CuspDomainOpenness
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField NNReal
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent
open KPMsClearedTruncationL2
open KPMsResidualTailRestoration.SharpConstantTerm.FiberStability
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
theorem fullCusp_finiteSubgroup_eq :
    PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ = KPFiniteCuspAtlas.FiniteCover F ζ hζ := by
  obtain ⟨e,he,hi,hs,hker,hrest⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  rw [← hker]
  ext g
  constructor
  · intro hg
    exact complex_kernel_mem F ζ hζ hg
  · intro hg
    rw [MonoidHom.mem_ker]
    funext w
    rw [archProjection_compare]
    have h : KPCuspGenuineMonodromy.archProjection F ζ hζ g = 1 := hg
    rw [h]
    exact map_one _

theorem fullCusp_product_splitting :
    ∃ e : (KPSmoothActualFlowData.GInfinity F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) ≃ₜ* G F ζ hζ,
      ∀ a c, e (a,c) = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val := by
  obtain ⟨e,he,hrest⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  have hf := fullCusp_finiteSubgroup_eq F ζ hζ
  change ∃ e : (PGLComplex.AdelicSlicesRaw.ArchGroup F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) ≃ₜ* _, _
  rw [← hf]
  exact ⟨e,he⟩
variable {F ζ hζ}
variable {C : ModelData F ζ hζ} {D : Iwasawa F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable {A : KPMsRationalCompactCrossPairing.RawCompactComparison F ζ hζ C D R P H}
variable {U : Level F ζ hζ}

end DedekindZetaZeroFree.KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.RationalSplitting.ArchimedeanFiniteFactorization
section






noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.KPContinuation.RationalArchFiniteSplitting
open KPAdelicCoverRestrictedProduct
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
private theorem infinite_section_mul (w : NumberField.InfinitePlace F)
    (A B : KPLocalCover.LocalGL2 F (Sum.inl w)) :
    KPLocalCover.sectionMap F ζ hζ (Sum.inl w) (A * B) =
      KPLocalCover.sectionMap F ζ hζ (Sum.inl w) A *
        KPLocalCover.sectionMap F ζ hζ (Sum.inl w) B := by
  have hσ : KPLocalCover.sigmaTwo F ζ hζ (Sum.inl w) A B = 1 := by
    simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau,
      KPHilbert.B3, KPHilbert.B6_infinite]
  change KPLocalCover.CubicGL2Raw.mk (A * B) 1 =
    KPLocalCover.CubicGL2Raw.mk (A * B) (1 * 1 * KPLocalCover.sigmaTwo F ζ hζ (Sum.inl w) A B)
  rw [one_mul, one_mul, hσ]

private theorem local_section_congr (w : NumberField.InfinitePlace F)
    (A B : KPLocalCover.LocalGL2 F (Sum.inl w))
    (h : Matrix.ProjGenLinGroup.mk A = Matrix.ProjGenLinGroup.mk B) :
    scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inl w)
      (KPLocalCover.sectionMap F ζ hζ (Sum.inl w) A)) =
    scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inl w)
      (KPLocalCover.sectionMap F ζ hζ (Sum.inl w) B)) := by
  obtain ⟨z, hz⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
  rw [← hz, infinite_section_mul]
  rw [map_mul, map_mul]
  have hs : scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inl w)
      (KPLocalCover.sectionMap F ζ hζ (Sum.inl w) (Matrix.GeneralLinearGroup.scalar (Fin 2) z))) = 1 := by
    rw [← ActualFiniteFactor.localInsertion_coverQuotient]
    have hq : KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w)
        (KPLocalCover.sectionMap F ζ hζ (Sum.inl w) (Matrix.GeneralLinearGroup.scalar (Fin 2) z)) = 1 := by
      apply (QuotientGroup.eq_one_iff _).mpr
      exact ⟨z, rfl⟩
    rw [hq, map_one]
  rw [hs, mul_one]
private theorem rational_tuple_split (A : Matrix.GeneralLinearGroup (Fin 2) F) :
    rationalTuple F ζ hζ A =
      ((Finset.univ : Finset (NumberField.InfinitePlace F)).toList.map
        (fun w => localToRestricted F ζ hζ (Sum.inl w)
          (rationalCoordinates F ζ hζ A (Sum.inl w)))).prod *
      KPCuspGenuineMonodromy.finiteRationalTuple F ζ hζ A := by
  apply Subtype.ext
  funext v
  let l := (Finset.univ : Finset (NumberField.InfinitePlace F)).toList
  let f := fun w => localToRestricted F ζ hζ (Sum.inl w)
    (rationalCoordinates F ζ hζ A (Sum.inl w))
  let p : RestrictedCover F ζ hζ →* KPLocalCover.CubicGL2Raw F ζ hζ v :=
    RestrictedProduct.evalMonoidHom (KPLocalCover.CubicGL2Raw F ζ hζ)
      (B := compact F ζ hζ) v
  change rationalCoordinates F ζ hζ A v =
    p ((l.map f).prod) * (KPCuspGenuineMonodromy.finiteRationalTuple F ζ hζ A) v
  rw [map_list_prod]
  simp only [List.map_map, Function.comp_def]
  cases v with
  | inl w =>
    rw [List.prod_map_eq_pow_single w (fun v => p (f v)) (by
      intro v hv _
      simp [p, f, localToRestricted, RestrictedProduct.mulSingleMonoidHom_apply,
        RestrictedProduct.coe_mulSingle_apply, hv])]
    have hc : l.count w = 1 := List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp [l])
    rw [hc, pow_one]
    simp [p, f, localToRestricted, KPCuspGenuineMonodromy.finiteRationalTuple]
  | inr q =>
    have hf : ∀ w, p (f w) = 1 := by
      intro w
      simp [p, f, localToRestricted, RestrictedProduct.mulSingleMonoidHom_apply,
        RestrictedProduct.coe_mulSingle_apply]
    simp [hf, KPCuspGenuineMonodromy.finiteRationalTuple]

open KPMsResidualTailRestoration.SharpConstantTerm.FiberStability in
private theorem arch_local_rational (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (w : NumberField.InfinitePlace F) :
    scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inl w)
      (rationalCoordinates F ζ hζ A (Sum.inl w))) =
    scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inl w)
      (KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
        (Matrix.GeneralLinearGroup.map
          (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom
          (archRational (Matrix.ProjGenLinGroup.mk A) w).out))) := by
  apply local_section_congr
  let e := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F ζ hζ w)
  have hp := congrFun (rationalLift_archProjection F ζ hζ (Matrix.ProjGenLinGroup.mk A)) w
  rw [KPMsClearedTruncationL2.rationalLift_mk] at hp
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map e.toRingHom
    (Matrix.GeneralLinearGroup.map (algebraMap F (KPHilbert.Completion F (Sum.inl w))) A)) =
    archRational (Matrix.ProjGenLinGroup.mk A) w at hp
  have h := congrArg (Matrix.ProjGenLinGroup.map e.symm.toRingHom) hp
  rw [Matrix.ProjGenLinGroup.map_mk] at h
  have he : Matrix.GeneralLinearGroup.map e.symm.toRingHom
      (Matrix.GeneralLinearGroup.map e.toRingHom
        (Matrix.GeneralLinearGroup.map (algebraMap F (KPHilbert.Completion F (Sum.inl w))) A)) =
      Matrix.GeneralLinearGroup.map (algebraMap F (KPHilbert.Completion F (Sum.inl w))) A := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    simp [Matrix.GeneralLinearGroup.map_apply]
  rw [he] at h
  calc
    _ = Matrix.ProjGenLinGroup.map e.symm.toRingHom
        (archRational (Matrix.ProjGenLinGroup.mk A) w) := h
    _ = _ := by
      rw [← Matrix.ProjGenLinGroup.map_mk]
      exact congrArg (Matrix.ProjGenLinGroup.map e.symm.toRingHom)
        (Quotient.out_eq (archRational (Matrix.ProjGenLinGroup.mk A) w)).symm
open KPMsResidualTailRestoration.SharpConstantTerm.FiberStability in
private theorem rationalTuple_product (A : Matrix.GeneralLinearGroup (Fin 2) F) :
    scalarQuotient F ζ hζ (amalgamation F ζ hζ (rationalTuple F ζ hζ A)) =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (archRational (Matrix.ProjGenLinGroup.mk A)) *
      scalarQuotient F ζ hζ
        (amalgamation F ζ hζ (KPCuspGenuineMonodromy.finiteRationalTuple F ζ hζ A)) := by
  rw [rational_tuple_split, map_mul, map_mul, map_list_prod, map_list_prod]
  congr 1
  simp only [List.map_map, Function.comp_def]
  apply congrArg List.prod
  apply List.map_congr_left
  intro w hw
  exact arch_local_rational F ζ hζ A w

open KPMsResidualTailRestoration.SharpConstantTerm.FiberStability in

theorem rationalLift_product (σ : KPCuspArithmetic.PGL2 F) :
    KPMsClearedTruncationL2.rationalLift F ζ hζ σ =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (archRational σ) *
      (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ σ :
        KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) := by
  induction σ using Matrix.ProjGenLinGroup.induction_on with
  | mk A =>
    rw [KPMsClearedTruncationL2.rationalLift_mk,
      KPCuspGenuineMonodromy.finiteRationalLift_formula]
    exact rationalTuple_product F ζ hζ A

theorem rationalSubgroup_eq_lift_range :
    (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ :
      Set (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ)) =
      Set.range (KPMsClearedTruncationL2.rationalLift F ζ hζ) := by
  ext g
  constructor
  · intro hg
    obtain ⟨q, hq⟩ := hg
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨Matrix.ProjGenLinGroup.mk A,
      (KPMsClearedTruncationL2.rationalLift_mk F ζ hζ A).trans hq⟩
  · rintro ⟨σ, rfl⟩
    induction σ using Matrix.ProjGenLinGroup.induction_on with
    | mk A =>
      refine ⟨KPRationalAdelicSplitting.rationalPGLQuotient F A, ?_⟩
      rw [KPRationalAdelicSplitting.rationalPGLHom_mk,
        KPMsClearedTruncationL2.rationalLift_mk]
      rfl
end DedekindZetaZeroFree.KPContinuation.RationalArchFiniteSplitting

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.Quotients.CentralOrbitHomeomorphism
section








noncomputable section
open scoped Classical NumberField
open Topology

namespace DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison

open KPContSectorCoveredQuotientVocabulary

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : CompactOpenLevel (FiniteCover F ζ hζ))

 theorem doubleCoset_open {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Γ K : Subgroup G) : IsOpenMap (DoubleCoset.mk Γ K) := by
  intro s hs
  have hq : IsQuotientMap (DoubleCoset.mk Γ K) := isQuotientMap_quotient_mk'
  rw [← hq.isCoinducing.isOpen_preimage]
  have heq : DoubleCoset.mk Γ K ⁻¹' (DoubleCoset.mk Γ K '' s) =
      ⋃ (γ : Γ) (k : K), (fun x : G => (γ : G) * x * (k : G)) '' s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy, he⟩
      obtain ⟨γ, hγ, k, hk, rfl⟩ := DoubleCoset.eq.mp he
      exact ⟨⟨γ, hγ⟩, ⟨k, hk⟩, y, hy, rfl⟩
    · rintro ⟨γ, k, y, hy, rfl⟩
      exact ⟨y, hy, DoubleCoset.eq.mpr ⟨γ, γ.property, k, k.property, rfl⟩⟩
  rw [heq]
  exact isOpen_iUnion fun γ => isOpen_iUnion fun k =>
    ((Homeomorph.mulLeft (γ : G)).trans (Homeomorph.mulRight (k : G))).isOpenMap s hs

 def finiteEquiv : FiniteCover F ζ hζ ≃ₜ*
    PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ where
  toMulEquiv := MulEquiv.subgroupCongr
    (KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent.fullCusp_finiteSubgroup_eq F ζ hζ).symm
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

 def productEquiv : (KPSmoothActualFlowData.GInfinity F × FiniteCover F ζ hζ) ≃ₜ*
    ActualCover F ζ hζ :=
  (show (KPSmoothActualFlowData.GInfinity F × FiniteCover F ζ hζ) ≃ₜ*
      (KPSmoothActualFlowData.GInfinity F × PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ) from
    { toMulEquiv := (MulEquiv.refl _).prodCongr (finiteEquiv F ζ hζ).toMulEquiv
      continuous_toFun := continuous_fst.prodMk ((finiteEquiv F ζ hζ).continuous.comp continuous_snd)
      continuous_invFun := continuous_fst.prodMk ((finiteEquiv F ζ hζ).symm.continuous.comp continuous_snd) }).trans
    (PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ).choose

 theorem productEquiv_apply (a : KPSmoothActualFlowData.GInfinity F)
    (c : FiniteCover F ζ hζ) : productEquiv F ζ hζ (a, c) =
    KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c := by
  exact (PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ).choose_spec.1 a
    (finiteEquiv F ζ hζ c)

 theorem K_U_eq : K_U F ζ hζ U =
    ((KPContSectorArchSphericalFibers.KInfinity F).prod U.toOpenSubgroup.toSubgroup).map
      (productEquiv F ζ hζ).toMonoidHom := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro g (⟨a, ha, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact ⟨(a, 1), ⟨ha, U.toOpenSubgroup.one_mem⟩,
        by change productEquiv F ζ hζ (a, 1) = _
           rw [productEquiv_apply]; simp⟩
    · exact ⟨(1, c), ⟨(KPContSectorArchSphericalFibers.KInfinity F).one_mem, hc⟩,
        by change productEquiv F ζ hζ (1, c) = _
           have h := (productEquiv_apply F ζ hζ 1 c)
           have h1 := productEquiv_apply F ζ hζ 1 1
           have hi : KPSmoothActualFlowData.archimedeanInsertion F ζ hζ 1 = 1 := by
             change productEquiv F ζ hζ (1 : KPSmoothActualFlowData.GInfinity F × FiniteCover F ζ hζ) = _ at h1
             rw [map_one] at h1
             simpa using h1.symm
           simpa [hi] using h⟩
  · rintro g ⟨⟨a, c⟩, ⟨ha, hc⟩, rfl⟩
    change productEquiv F ζ hζ (a, c) ∈ K_U F ζ hζ U
    rw [productEquiv_apply]
    apply Subgroup.mul_mem
    · exact Subgroup.subset_closure (Set.mem_union_left _ ⟨a, ha, rfl⟩)
    · exact Subgroup.subset_closure (Set.mem_union_right _ ⟨c, hc, rfl⟩)

 theorem K_U_compact : IsCompact (K_U F ζ hζ U : Set (ActualCover F ζ hζ)) := by
  rw [K_U_eq]
  change IsCompact ((productEquiv F ζ hζ) ''
    ((KPContSectorArchSphericalFibers.KInfinity F : Set _) ×ˢ (U.toOpenSubgroup : Set _)))
  exact ((KPContSectorArchSphericalFibers.KInfinity_compact F ζ hζ).prod U.isCompact).image
    (productEquiv F ζ hζ).continuous

open KPMsResidualTailRestoration.SharpConstantTerm.FiberStability
open KPContinuation.RationalArchFiniteSplitting

private theorem archBasepoint_rational (σ : KPCuspArithmetic.PGL2 F)
    (a : KPSmoothActualFlowData.GInfinity F) :
    KPMsFixedHaarDisintegration.archBasepoint F (archRational σ * a) =
      σ • KPMsFixedHaarDisintegration.archBasepoint F a := by
  rw [archBasepoint_mul, archRational_action]
  rfl

private theorem productEquiv_rational (σ : KPCuspArithmetic.PGL2 F) :
    productEquiv F ζ hζ (archRational σ, KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ σ) =
      KPMsClearedTruncationL2.rationalLift F ζ hζ σ := by
  rw [productEquiv_apply, rationalLift_product]

 theorem relation_comparison (a b : KPSmoothActualFlowData.GInfinity F)
    (c d : FiniteCover F ζ hζ) :
    DoubleCoset.mk (Gamma F ζ hζ) (K_U F ζ hζ U) (productEquiv F ζ hζ (a,c)) =
      DoubleCoset.mk (Gamma F ζ hζ) (K_U F ζ hζ U) (productEquiv F ζ hζ (b,d)) ↔
    (coveredRelation F ζ hζ U)
      (KPMsFixedHaarDisintegration.archBasepoint F a,c)
      (KPMsFixedHaarDisintegration.archBasepoint F b,d) := by
  rw [DoubleCoset.eq]
  constructor
  · rintro ⟨g, hg, k, hk, he⟩
    obtain ⟨σ, rfl⟩ : ∃ σ, KPMsClearedTruncationL2.rationalLift F ζ hζ σ = g := by
      change g ∈ (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ : Set _) at hg
      rw [rationalSubgroup_eq_lift_range] at hg
      exact hg
    rw [K_U_eq] at hk
    obtain ⟨⟨t,u⟩, ⟨ht,hu⟩, rfl⟩ := hk
    change productEquiv F ζ hζ (b,d) =
      KPMsClearedTruncationL2.rationalLift F ζ hζ σ *
      productEquiv F ζ hζ (a,c) * productEquiv F ζ hζ (t,u) at he
    rw [← productEquiv_rational, ← map_mul, ← map_mul] at he
    have he' := (productEquiv F ζ hζ).injective he
    have ha := congrArg Prod.fst he'
    have hc := congrArg Prod.snd he'
    change b = (archRational σ * a) * t at ha
    change d = KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ σ * c * u at hc
    refine ⟨σ, ⟨u,hu⟩, ?_, hc⟩
    have hf := (KPContSectorArchSphericalFibers.archBasepoint_eq_iff F
      (archRational σ * a) b).mpr ⟨⟨t,ht⟩,ha⟩
    exact hf.symm.trans (archBasepoint_rational F σ a)
  · rintro ⟨σ,u,hx,hc⟩
    have hf : KPMsFixedHaarDisintegration.archBasepoint F (archRational σ * a) =
        KPMsFixedHaarDisintegration.archBasepoint F b := by
      rw [archBasepoint_rational]
      exact hx.symm
    obtain ⟨t,ht⟩ := (KPContSectorArchSphericalFibers.archBasepoint_eq_iff F _ _).mp hf
    refine ⟨KPMsClearedTruncationL2.rationalLift F ζ hζ σ, ?_,
      productEquiv F ζ hζ (t,u), ?_, ?_⟩
    · change KPMsClearedTruncationL2.rationalLift F ζ hζ σ ∈
        (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ : Set _)
      rw [rationalSubgroup_eq_lift_range]
      exact ⟨σ,rfl⟩
    · rw [K_U_eq]
      exact ⟨(t,u), ⟨t.property,u.property⟩, rfl⟩
    · rw [← productEquiv_rational, ← map_mul, ← map_mul]
      apply congrArg (productEquiv F ζ hζ)
      apply Prod.ext ht hc
 def presentationMap (g : ActualCover F ζ hζ) : CoveredSpherical F ζ hζ U :=
  Quotient.mk (coveredRelation F ζ hζ U)
    (KPMsFixedHaarDisintegration.archBasepoint F ((productEquiv F ζ hζ).symm g).1,
      ((productEquiv F ζ hζ).symm g).2)

 theorem presentationMap_product (a : KPSmoothActualFlowData.GInfinity F)
    (c : FiniteCover F ζ hζ) :
    presentationMap F ζ hζ U (productEquiv F ζ hζ (a,c)) =
      Quotient.mk (coveredRelation F ζ hζ U)
        (KPMsFixedHaarDisintegration.archBasepoint F a,c) := by
  simp [presentationMap]

 def sectionMap (p : SymmetricSpace F × FiniteCover F ζ hζ) : CoveredActual F ζ hζ U :=
  DoubleCoset.mk (Gamma F ζ hζ) (K_U F ζ hζ U)
    (productEquiv F ζ hζ (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ p.1,p.2))

def e : CoveredActual F ζ hζ U ≃ₜ CoveredSpherical F ζ hζ U where
  toFun := Quotient.lift (presentationMap F ζ hζ U) (by
    intro g h he
    obtain ⟨⟨a,c⟩,rfl⟩ := (productEquiv F ζ hζ).surjective g
    obtain ⟨⟨b,d⟩,rfl⟩ := (productEquiv F ζ hζ).surjective h
    rw [presentationMap_product, presentationMap_product]
    apply Quotient.sound
    exact (relation_comparison F ζ hζ U a b c d).mp (Quotient.sound he))
  invFun := Quotient.lift (sectionMap F ζ hζ U) (by
    intro p q he
    apply (relation_comparison F ζ hζ U _ _ _ _).mpr
    simpa only [KPContSectorArchSphericalFibers.archBasepoint_iwasawaSection] using he)
  left_inv := by
    intro y
    refine Quotient.inductionOn y (fun g => ?_)
    obtain ⟨⟨a,c⟩,rfl⟩ := (productEquiv F ζ hζ).surjective g
    change Quotient.lift (sectionMap F ζ hζ U) _
      (presentationMap F ζ hζ U (productEquiv F ζ hζ (a,c))) = _
    rw [presentationMap_product]
    change sectionMap F ζ hζ U
      (KPMsFixedHaarDisintegration.archBasepoint F a,c) = _
    apply (relation_comparison F ζ hζ U _ _ _ _).mpr
    rw [KPContSectorArchSphericalFibers.archBasepoint_iwasawaSection]
  right_inv := by
    intro y
    refine Quotient.inductionOn y (fun p => ?_)
    change presentationMap F ζ hζ U
      (productEquiv F ζ hζ (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ p.1,p.2)) = _
    rw [presentationMap_product, KPContSectorArchSphericalFibers.archBasepoint_iwasawaSection]
  continuous_toFun := by
    apply Continuous.quotient_lift
    apply continuous_quotient_mk'.comp
    exact ((KPContSectorArchSphericalFibers.archBasepoint_continuous F).comp
      (continuous_fst.comp (productEquiv F ζ hζ).symm.continuous)).prodMk
      (continuous_snd.comp (productEquiv F ζ hζ).symm.continuous)
  continuous_invFun := by
    apply Continuous.quotient_lift
    apply continuous_quotient_mk'.comp
    exact (productEquiv F ζ hζ).continuous.comp
      (((KPContSectorArchSphericalFibers.section_continuous F ζ hζ).comp continuous_fst).prodMk
        continuous_snd)

theorem e_mk (a : KPSmoothActualFlowData.GInfinity F) (c : FiniteCover F ζ hζ) :
    e F ζ hζ U
      (DoubleCoset.mk (Gamma F ζ hζ) (K_U F ζ hζ U)
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
          (c : ActualCover F ζ hζ))) =
      Quotient.mk (coveredRelation F ζ hζ U)
        (KPMsFixedHaarDisintegration.archBasepoint F a, c) := by
  rw [← productEquiv_apply]
  exact presentationMap_product F ζ hζ U a c

def piTilde : KPSmoothLocalQuotientCharts.X F ζ hζ → CoveredSpherical F ζ hζ U :=
  e F ζ hζ U ∘ coveredActualMap F ζ hζ U

theorem piTilde_quotientMap
    (a : KPSmoothActualFlowData.GInfinity F) (c : FiniteCover F ζ hζ) :
    piTilde F ζ hζ U
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
          (c : ActualCover F ζ hζ))) =
      Quotient.mk (coveredRelation F ζ hζ U)
        (KPMsFixedHaarDisintegration.archBasepoint F a, c) := by
  exact e_mk F ζ hζ U a c

theorem piTilde_continuous : Continuous (piTilde F ζ hζ U) := by
  rw [piTilde]
  apply (e F ζ hζ U).continuous.comp
  have hq : IsQuotientMap (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) :=
    isQuotientMap_quotient_mk'
  apply hq.continuous_iff.mpr
  have hcomp : coveredActualMap F ζ hζ U ∘
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ =
      DoubleCoset.mk (Gamma F ζ hζ) (K_U F ζ hζ U) := by
    funext g
    exact coveredActualMap_mk F ζ hζ U g
  rw [hcomp]
  exact continuous_quotient_mk'

theorem piTilde_isOpenMap : IsOpenMap (piTilde F ζ hζ U) := by
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  apply (e F ζ hζ U).isOpenMap.comp
  apply IsOpenMap.of_comp (f := KPSmoothLocalQuotientCharts.quotientMap F ζ hζ)
  · exact continuous_quotient_mk'
  · intro y
    obtain ⟨g, rfl⟩ := Quotient.exists_rep y
    exact ⟨g, rfl⟩
  · exact doubleCoset_open (Gamma F ζ hζ) (K_U F ζ hζ U)

theorem piTilde_surjective : Function.Surjective (piTilde F ζ hζ U) := by
  rw [piTilde]
  exact (e F ζ hζ U).surjective.comp (by
    intro y
    obtain ⟨g, rfl⟩ := Quotient.exists_rep y
    exact ⟨KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g, rfl⟩)

theorem q_continuous : Continuous (q F ζ hζ U) := by
  have hq : IsQuotientMap (Quotient.mk (coveredRelation F ζ hζ U)) :=
    isQuotientMap_quotient_mk'
  apply hq.continuous_iff.mpr
  have hcomp : q F ζ hζ U ∘ Quotient.mk (coveredRelation F ζ hζ U) =
      Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U) := by
    funext p
    exact q_mk F ζ hζ U p.1 p.2
  rw [hcomp]
  exact continuous_quotient_mk'

theorem q_surjective : Function.Surjective (q F ζ hζ U) := by
  intro y
  obtain ⟨p, rfl⟩ := Quotient.exists_rep y
  exact ⟨Quotient.mk _ p, rfl⟩

theorem q_eq_iff (v w : CoveredSpherical F ζ hζ U) :
    q F ζ hζ U v = q F ζ hζ U w ↔
      ∃ ε : rootsOfUnity 3 F, w = z F ζ hζ U ε v := by
  constructor
  · revert w
    refine Quotient.inductionOn v (fun p => ?_)
    intro w
    refine Quotient.inductionOn w (fun p' => ?_)
    intro h
    change Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U) p =
      Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U) p' at h
    have hs : (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U).r p p' := Quotient.exact h
    obtain ⟨γ, ε, u, hx, hc⟩ := hs
    refine ⟨ε, ?_⟩
    rw [z_mk]
    apply Eq.symm
    apply Quotient.sound
    refine ⟨γ, u, hx, ?_⟩
    rw [hc]
    simp only [mul_assoc]
  · rintro ⟨ε, rfl⟩
    rw [q_z]

 theorem q_isQuotientMap : IsQuotientMap (q F ζ hζ U) := by
  have hcomp : IsQuotientMap ((q F ζ hζ U) ∘ Quotient.mk (coveredRelation F ζ hζ U)) :=
    isQuotientMap_quotient_mk'
  exact hcomp.of_comp_of_isCoinducing isQuotientMap_quotient_mk'.isCoinducing

theorem q_isOpenMap : IsOpenMap (q F ζ hζ U) := by
  intro s hs
  rw [← (q_isQuotientMap F ζ hζ U).isCoinducing.isOpen_preimage]
  have heq : q F ζ hζ U ⁻¹' (q F ζ hζ U '' s) =
      ⋃ ε : rootsOfUnity 3 F, z F ζ hζ U ε '' s := by
    ext w
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨v, hv, h⟩
      obtain ⟨ε, hε⟩ := (q_eq_iff F ζ hζ U v w).mp h
      exact ⟨ε, v, hv, hε.symm⟩
    · rintro ⟨ε, v, hv, rfl⟩
      exact ⟨v, hv, (q_z F ζ hζ U ε v).symm⟩
  rw [heq]
  exact isOpen_iUnion (fun ε => (z F ζ hζ U ε).isOpenMap s hs)

abbrev CentralOrbitQuotient :=
  Quotient (MulAction.orbitRel (rootsOfUnity 3 F) (CoveredSpherical F ζ hζ U))

def centralOrbitHomeomorph :
    CentralOrbitQuotient F ζ hζ U ≃ₜ KPFiniteCuspAtlas.rawXU F ζ hζ U :=
  (Homeomorph.Quotient.congrRight (r' := Setoid.ker (q F ζ hζ U)) (fun v w => by
    change (MulAction.orbitRel (rootsOfUnity 3 F) (CoveredSpherical F ζ hζ U)) v w ↔
      q F ζ hζ U v = q F ζ hζ U w
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, eq_comm, q_eq_iff]
    exact exists_congr (fun ε => eq_comm))).trans
    (IsQuotientMap.homeomorph (f := ⟨q F ζ hζ U, q_continuous F ζ hζ U⟩)
      (q_isQuotientMap F ζ hζ U))

theorem centralOrbitHomeomorph_mk (v : CoveredSpherical F ζ hζ U) :
    centralOrbitHomeomorph F ζ hζ U
      (Quotient.mk
        (MulAction.orbitRel (rootsOfUnity 3 F) (CoveredSpherical F ζ hζ U)) v) =
      q F ζ hζ U v := rfl

instance instT2SpaceCoveredSpherical : T2Space (CoveredSpherical F ζ hζ U) := by
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  letI := ActualQuotient.actual_cover_secondCountable F ζ hζ
  have hp := ActualQuotient.proper_actionCorrespondence
    (Gamma F ζ hζ) (K_U F ζ hζ U)
    (ActualQuotient.actual_rational_closed_discrete F ζ hζ).1
    (ActualQuotient.actual_rational_closed_discrete F ζ hζ).2
    (K_U_compact F ζ hζ U)
  letI : T2Space (CoveredActual F ζ hζ U) :=
    (ActualQuotient.proper_doubleQuotient_certificate (Gamma F ζ hζ) (K_U F ζ hζ U) hp).hausdorff
  exact (e F ζ hζ U).t2Space

instance instLocallyCompactSpaceCoveredSpherical : LocallyCompactSpace (CoveredSpherical F ζ hζ U) := by
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  letI : LocallyCompactSpace (CoveredActual F ζ hζ U) :=
    (IsOpenQuotientMap.of_isOpenMap_isQuotientMap
      (doubleCoset_open (Gamma F ζ hζ) (K_U F ζ hζ U))
      isQuotientMap_quotient_mk').locallyCompactSpace
  exact (e F ζ hζ U).symm.isClosedEmbedding.locallyCompactSpace

instance instPolishSpaceCoveredSpherical : PolishSpace (CoveredSpherical F ζ hζ U) := by
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  letI := ActualQuotient.actual_cover_secondCountable F ζ hζ
  have ho : IsOpenMap (DoubleCoset.mk (Gamma F ζ hζ) (K_U F ζ hζ U)) :=
    doubleCoset_open _ _
  letI : SecondCountableTopology (CoveredActual F ζ hζ U) :=
    (IsOpenQuotientMap.of_isOpenMap_isQuotientMap ho isQuotientMap_quotient_mk').secondCountableTopology
  letI := (e F ζ hζ U).symm.secondCountableTopology
  exact ActualQuotient.lcsc_polish _

instance instBorelSpaceCoveredSpherical : BorelSpace (CoveredSpherical F ζ hζ U) :=
  ⟨rfl⟩

instance instMeasurableSpaceRawXU : MeasurableSpace (KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
  borel _

instance instT2SpaceRawXU : T2Space (KPFiniteCuspAtlas.rawXU F ζ hζ U) := by
  have hq := q_isQuotientMap F ζ hζ U
  apply (t2Space_iff_of_isOpenQuotientMap
    (IsOpenQuotientMap.of_isOpenMap_isQuotientMap (q_isOpenMap F ζ hζ U) hq)).mpr
  have heq : {p : CoveredSpherical F ζ hζ U × CoveredSpherical F ζ hζ U |
      q F ζ hζ U p.1 = q F ζ hζ U p.2} =
      ⋃ ε : rootsOfUnity 3 F, {p | p.2 = z F ζ hζ U ε p.1} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, q_eq_iff]
  rw [heq]
  exact isClosed_iUnion_of_finite (fun ε => isClosed_eq continuous_snd
    ((z F ζ hζ U ε).continuous.comp continuous_fst))

instance instLocallyCompactSpaceRawXU :
    LocallyCompactSpace (KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
  (IsOpenQuotientMap.of_isOpenMap_isQuotientMap (q_isOpenMap F ζ hζ U)
    (q_isQuotientMap F ζ hζ U)).locallyCompactSpace

instance instPolishSpaceRawXU : PolishSpace (KPFiniteCuspAtlas.rawXU F ζ hζ U) := by
  have hq := q_isQuotientMap F ζ hζ U
  letI : SecondCountableTopology (KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
    (IsOpenQuotientMap.of_isOpenMap_isQuotientMap (q_isOpenMap F ζ hζ U) hq).secondCountableTopology
  exact ActualQuotient.lcsc_polish _

instance instBorelSpaceRawXU : BorelSpace (KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
  ⟨rfl⟩

end DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.Complex.TraceFourierNormalization
section






namespace DedekindZetaZeroFree.ComplexWeil

noncomputable section
open MeasureTheory
open scoped ENNReal RealInnerProductSpace InnerProductSpace

def psi (β z : ℂ) : ℂ :=
  Complex.exp (((2 * Real.pi * (β * z).re : ℝ) : ℂ) * Complex.I)

def mu (β : ℂ) : Measure ℂ :=
  ENNReal.ofReal ‖β‖ • (volume : Measure ℂ)

def F (β : ℂ) (g : ℂ → ℂ) (y : ℂ) : ℂ :=
  ∫ x : ℂ, g x * psi β (-x * y) ∂mu β

def M (β a : ℂ) (g : ℂ → ℂ) (x : ℂ) : ℂ :=
  psi β (a * x ^ 2) * g x

def K (β : ℂ) (ε : ℝ) (a ξ : ℂ) : ℂ :=
  ∫ x : ℂ, Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) *
    psi β (a * x ^ 2 - x * ξ) ∂mu β

theorem norm_psi (β z : ℂ) : ‖psi β z‖ = 1 := by
  rw [psi, Complex.norm_exp_ofReal_mul_I]

def freqMap (β : ℂ) : ℂ →L[ℝ] ℂ :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.mul ℝ ℂ β)

private lemma freqMap_apply (β y : ℂ) : freqMap β y = (starRingEnd ℂ) (β * y) := rfl

private lemma re_neg_mul_eq_inner (β x y : ℂ) :
    (β * (-x * y)).re = -⟪x, (starRingEnd ℂ) (β * y)⟫_ℝ := by
  rw [Complex.inner]
  have hA : β * (-x * y) = -(β * x * y) := by ring
  have hB : (starRingEnd ℂ) (β * y) * (starRingEnd ℂ) x = (starRingEnd ℂ) (β * x * y) := by
    rw [← map_mul]
    congr 1
    ring
  rw [hA, hB, Complex.neg_re, Complex.conj_re]

private lemma psi_neg_mul_eq_fourierChar (β y x : ℂ) :
    psi β (-x * y) = (Real.fourierChar (-⟪x, (starRingEnd ℂ) (β * y)⟫_ℝ) : ℂ) := by
  rw [psi, Real.fourierChar_apply, re_neg_mul_eq_inner]

theorem F_eq_fourier (β : ℂ) (hβ : β ≠ 0) (g : ℂ → ℂ) (y : ℂ) :
    F β g y = (‖β‖ : ℂ) *
      FourierTransform.fourier g ((starRingEnd ℂ) (β * y)) := by
  rw [F, mu, integral_smul_measure, ENNReal.toReal_ofReal (norm_nonneg β),
    Complex.real_smul, Real.fourier_eq]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [psi_neg_mul_eq_fourierChar β y x, Circle.smul_def]
  ring

theorem integrable_schwartz_mu (β : ℂ) (f : SchwartzMap ℂ ℂ) :
    Integrable (⇑f) (mu β) := by
  rw [mu]
  exact f.integrable.smul_measure ENNReal.ofReal_ne_top

private lemma antilipschitzWith_freqMap {β : ℂ} (hβ : β ≠ 0) :
    AntilipschitzWith (‖β‖₊)⁻¹ (freqMap β) := by
  refine AntilipschitzWith.of_le_mul_nndist fun x y => ?_
  have h : nndist (freqMap β x) (freqMap β y) = ‖β‖₊ * nndist x y := by
    rw [freqMap_apply, freqMap_apply, nndist_eq_nnnorm, nndist_eq_nnnorm]
    rw [← map_sub, ← mul_sub, RCLike.nnnorm_conj, nnnorm_mul]
  rw [h, inv_mul_cancel_left₀]
  exact nnnorm_ne_zero_iff.mpr hβ

theorem integrable_F_schwartz_mu (β : ℂ) (f : SchwartzMap ℂ ℂ) :
    Integrable (F β (⇑f)) (mu β) := by
  rcases eq_or_ne β 0 with rfl | hβ
  · rw [mu]
    simp
  · have hsch : Integrable
        (fun y : ℂ => FourierTransform.fourier (⇑f) ((starRingEnd ℂ) (β * y)))
        (volume : Measure ℂ) := by
      have h := (SchwartzMap.compCLMOfAntilipschitz ℂ (freqMap β).hasTemperateGrowth
        (antilipschitzWith_freqMap hβ) (FourierTransform.fourier f)).integrable (μ := volume)
      simpa only [Function.comp_def, freqMap_apply, SchwartzMap.compCLMOfAntilipschitz_apply,
        SchwartzMap.fourier_coe] using h
    have h2 : Integrable
        (fun y : ℂ => (‖β‖ : ℂ) * FourierTransform.fourier (⇑f)
          ((starRingEnd ℂ) (β * y))) (volume : Measure ℂ) :=
      hsch.const_mul (‖β‖ : ℂ)
    have h3 : Integrable
        (fun y : ℂ => (‖β‖ : ℂ) * FourierTransform.fourier (⇑f)
          ((starRingEnd ℂ) (β * y))) (mu β) :=
      h2.smul_measure ENNReal.ofReal_ne_top
    refine h3.congr ?_
    filter_upwards with y
    exact (F_eq_fourier β hβ (⇑f) y).symm

theorem mu_two : mu (2 : ℂ) = (2 : ℝ≥0∞) • (volume : Measure ℂ) := by
  rw [mu]
  norm_num

end
end DedekindZetaZeroFree.ComplexWeil

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.Complex.DampedGaussianEvaluation
section







/-
The one-dimensional Gaussian integral API is imported from Mathlib's
`Analysis/SpecialFunctions/Gaussian/FourierTransform.lean`, by Sébastien Gouëzel
(Apache 2.0).
-/

namespace DedekindZetaZeroFree.ComplexWeil

noncomputable section
open MeasureTheory

theorem gaussian_principal_prefactor (ε r : ℝ) (hε : 0 < ε) (hr : 0 < r) :
    let bMinus : ℂ := (ε : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ)
    let bPlus : ℂ := (ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ)
    ((Real.pi : ℂ) / bMinus) ^ (1 / 2 : ℂ) *
        ((Real.pi : ℂ) / bPlus) ^ (1 / 2 : ℂ) =
      ((Real.pi / Real.sqrt (ε ^ 2 + 4 * Real.pi ^ 2 * r ^ 2) : ℝ) : ℂ) := by
  dsimp
  let b : ℂ := (ε : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ)
  have hb : Complex.normSq b = ε ^ 2 + 4 * Real.pi ^ 2 * r ^ 2 := by
    simp [b, Complex.normSq_apply]
    ring
  have hbpos : 0 < Complex.normSq b := by
    rw [hb]
    have : 0 < ε ^ 2 := sq_pos_of_pos hε
    positivity
  have harg : ((Real.pi : ℂ) / b).arg ≠ Real.pi := by
    rw [Ne, Complex.arg_eq_pi_iff]
    have hre : 0 < ((Real.pi : ℂ) / b).re := by
      simpa [Complex.div_re, b] using div_pos (mul_pos Real.pi_pos hε) hbpos
    exact fun h => (not_lt_of_ge hre.le) h.1
  have hc : (ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) =
      (starRingEnd ℂ) b := by simp [b, map_ofNat]
  change ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) *
    ((Real.pi : ℂ) / ((ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ))) ^
      (1 / 2 : ℂ) = _
  rw [hc]
  have hd : (Real.pi : ℂ) / (starRingEnd ℂ) b =
      (starRingEnd ℂ) ((Real.pi : ℂ) / b) := by simp
  rw [hd, Complex.conj_cpow _ _ harg]
  have hh : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp [map_ofNat]
  rw [hh, Complex.mul_conj']
  have he : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [he, Complex.norm_cpow_real, ← Real.sqrt_eq_rpow,
    ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _), norm_div,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_def, hb]

private theorem real_gaussian_eval (b : ℂ) (hb : 0 < b.re) (v : ℝ) :
    (∫ x : ℝ, Complex.exp (-b * (x : ℂ) ^ 2 +
      Complex.I * (2 * (Real.pi : ℂ) * (v : ℂ)) * (x : ℂ))) =
      ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) *
        Complex.exp (-(Real.pi : ℂ) ^ 2 * (v : ℂ) ^ 2 / b) := by
  simp_rw [Complex.exp_add]
  rw [show (fun x : ℝ => Complex.exp (-b * (x : ℂ) ^ 2) *
      Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (v : ℂ)) * (x : ℂ))) =
      (fun x : ℝ => Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (v : ℂ)) * (x : ℂ)) *
      Complex.exp (-b * (x : ℂ) ^ 2)) from by funext x; exact mul_comm _ _]
  rw [fourierIntegral_gaussian hb]
  congr 2
  have hn : b ≠ 0 := fun h => by simp [h] at hb
  field_simp
  ring

private theorem rotated_integrand (β a ξ : ℂ) (ε : ℝ) (u : ℂ) (hu : ‖u‖ = 1)
    (hrotate : β * a * u ^ 2 = (‖β * a‖ : ℂ)) (s t : ℝ) :
    Complex.exp (((-ε * ‖u * ((s : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)) *
      psi β (a * (u * ((s : ℂ) + (t : ℂ) * Complex.I)) ^ 2 -
        (u * ((s : ℂ) + (t : ℂ) * Complex.I)) * ξ) =
    Complex.exp (-((ε : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (‖β * a‖ : ℂ)) *
        (s : ℂ) ^ 2 + Complex.I * (2 * (Real.pi : ℂ) * (-((β * u * ξ).re : ℂ))) * (s : ℂ)) *
    Complex.exp (-((ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (‖β * a‖ : ℂ)) *
        (t : ℂ) ^ 2 + Complex.I * (2 * (Real.pi : ℂ) * ((β * u * ξ).im : ℂ)) * (t : ℂ)) := by
  unfold psi
  rw [← Complex.exp_add, ← Complex.exp_add, norm_sq_unit_coordinates u hu]
  congr 1
  have hquad := quadratic_re_unit_coordinates β a u hrotate s t
  have hlin := linear_re_unit_coordinates β u ξ s t
  rw [mul_sub, Complex.sub_re]
  have hq : (β * (a * (u * ((s : ℂ) + (t : ℂ) * Complex.I)) ^ 2)).re =
      ‖β * a‖ * (s ^ 2 - t ^ 2) := by simpa [mul_assoc] using hquad
  have hl : (β * (u * ((s : ℂ) + (t : ℂ) * Complex.I) * ξ)).re =
      (β * u * ξ).re * s - (β * u * ξ).im * t := by simpa [mul_assoc] using hlin
  rw [hq, hl]
  push_cast
  ring

theorem damped_gaussian_evaluation (β a ξ : ℂ) (hβ : β ≠ 0) (ha : a ≠ 0)
    (ε : ℝ) (hε : 0 < ε) (u : ℂ) (hu : ‖u‖ = 1)
    (hrotate : β * a * u ^ 2 = (‖β * a‖ : ℂ)) :
    let r : ℝ := ‖β * a‖
    let p : ℝ := (β * u * ξ).re
    let q : ℝ := (β * u * ξ).im
    let bMinus : ℂ := (ε : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ)
    let bPlus : ℂ := (ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ)
    K β ε a ξ =
      ((‖β‖ * Real.pi / Real.sqrt (ε ^ 2 + 4 * Real.pi ^ 2 * r ^ 2) : ℝ) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) ^ 2 * (p : ℂ) ^ 2 / bMinus -
          (Real.pi : ℂ) ^ 2 * (q : ℂ) ^ 2 / bPlus) := by
  dsimp
  let bm : ℂ := (ε : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (‖β * a‖ : ℂ)
  let bp : ℂ := (ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (‖β * a‖ : ℂ)
  have hm : 0 < bm.re := by simpa [bm] using hε
  have hp : 0 < bp.re := by simpa [bp] using hε
  let f : ℂ → ℂ := fun x => Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) *
    psi β (a * x ^ 2 - x * ξ)
  have hrot : (∫ x : ℂ, f x) = ∫ x : ℂ, f (u * x) := by
    symm
    exact (unitMulCLE_measurePreserving u hu).integral_comp
      (unitMulCLE u hu).toHomeomorph.measurableEmbedding f
  have hcoords : (∫ x : ℂ, f (u * x)) =
      ∫ x : ℝ × ℝ, f (u * ((x.1 : ℂ) + (x.2 : ℂ) * Complex.I)) := by
    symm
    convert (Complex.volume_preserving_equiv_real_prod.symm
      Complex.measurableEquivRealProd).integral_comp
      Complex.measurableEquivRealProd.symm.measurableEmbedding (fun x => f (u * x)) using 1
    congr 1
    funext x
    congr 2
    apply Complex.ext <;> simp
  unfold K mu
  rw [integral_smul_measure, ENNReal.toReal_ofReal (norm_nonneg β)]
  change (‖β‖ : ℂ) * (∫ x : ℂ, f x) = _
  rw [hrot, hcoords]
  have hsplit : (fun x : ℝ × ℝ => f (u * ((x.1 : ℂ) + (x.2 : ℂ) * Complex.I))) =
      fun x : ℝ × ℝ =>
        Complex.exp (-bm * (x.1 : ℂ) ^ 2 + Complex.I *
          (2 * (Real.pi : ℂ) * (-((β * u * ξ).re : ℂ))) * (x.1 : ℂ)) *
        Complex.exp (-bp * (x.2 : ℂ) ^ 2 + Complex.I *
          (2 * (Real.pi : ℂ) * ((β * u * ξ).im : ℂ)) * (x.2 : ℂ)) := by
    funext x
    exact rotated_integrand β a ξ ε u hu hrotate x.1 x.2
  rw [hsplit, Measure.volume_eq_prod]
  rw [integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (f := fun s : ℝ => Complex.exp (-bm * (s : ℂ) ^ 2 +
      Complex.I * (2 * (Real.pi : ℂ) * (-((β * u * ξ).re : ℂ))) * (s : ℂ)))
    (g := fun t : ℝ => Complex.exp (-bp * (t : ℂ) ^ 2 +
      Complex.I * (2 * (Real.pi : ℂ) * ((β * u * ξ).im : ℂ)) * (t : ℂ)))]
  have hgm := real_gaussian_eval bm hm (- (β * u * ξ).re)
  simp only [Complex.ofReal_neg, neg_sq] at hgm
  rw [hgm, real_gaussian_eval bp hp (β * u * ξ).im]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  have hpre := gaussian_principal_prefactor ε ‖β * a‖ hε
    (quadratic_radius_pos β a hβ ha)
  dsimp at hpre
  rw [hpre]
  dsimp [bm, bp]
  push_cast
  ring

end
end DedekindZetaZeroFree.ComplexWeil

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.Complex.DampedFourierComposition
section






namespace DedekindZetaZeroFree.ComplexWeil

noncomputable section
open MeasureTheory Filter
open scoped Topology

private lemma psi_add (β u v : ℂ) : psi β (u + v) = psi β u * psi β v := by
  unfold psi
  rw [← Complex.exp_add]
  congr 1
  rw [show β * (u + v) = β * u + β * v by ring, Complex.add_re]
  push_cast
  ring

private lemma norm_exp_damped (ε : ℝ) (x : ℂ) :
    ‖Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ))‖ = Real.exp (-ε * ‖x‖ ^ 2) := by
  rw [Complex.norm_exp, Complex.ofReal_re]

theorem norm_damped_fubini_integrand (β a : ℂ) (ε : ℝ)
    (f : SchwartzMap ℂ ℂ) (y x z : ℂ) :
    ‖Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) * f z *
      psi β (a * x ^ 2 - x * (y + z))‖ =
      Real.exp (-ε * ‖x‖ ^ 2) * ‖f z‖ := by
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.ofReal_re, norm_psi, mul_one]

theorem integrable_damped_fubini_integrand (β a : ℂ) (hβ : β ≠ 0)
    (ha : a ≠ 0) (ε : ℝ) (hε : 0 < ε) (f : SchwartzMap ℂ ℂ) (y : ℂ) :
    Integrable (fun p : ℂ × ℂ =>
      Complex.exp (((-ε * ‖p.1‖ ^ 2 : ℝ) : ℂ)) * f p.2 *
        psi β (a * p.1 ^ 2 - p.1 * (y + p.2)))
      ((mu β).prod (mu β)) := by
  haveI : SFinite (mu β) := by rw [mu]; infer_instance
  have hgaussvol : Integrable (fun v : ℂ => Real.exp (-ε * ‖v‖^2)) (volume : Measure ℂ) := by
    have hvol : Integrable (fun v : ℂ => Complex.exp (-(ε:ℂ) * ‖v‖^2)) (volume : Measure ℂ) := by
      have := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) (b := (ε:ℂ))
        (c := 0) (w := 0) (by simpa using hε)
      simpa using this
    refine (hvol.norm).congr ?_
    filter_upwards with v
    rw [Complex.norm_exp]
    have h : -(ε:ℂ) * (‖v‖:ℂ)^2 = ((-ε*‖v‖^2 : ℝ) : ℂ) := by push_cast; ring
    rw [h, Complex.ofReal_re]
  have hgauss : Integrable (fun x : ℂ => Real.exp (-ε * ‖x‖^2)) (mu β) := by
    have := hgaussvol.smul_measure (ENNReal.ofReal_ne_top (r := ‖β‖))
    simpa only [mu] using this
  have hfnorm : Integrable (fun z : ℂ => ‖f z‖) (mu β) := (integrable_schwartz_mu β f).norm
  have hprod := hgauss.mul_prod hfnorm
  have hcont : Continuous (fun p : ℂ × ℂ =>
      Complex.exp (((-ε * ‖p.1‖ ^ 2 : ℝ) : ℂ)) * f p.2 *
        psi β (a * p.1 ^ 2 - p.1 * (y + p.2))) := by
    have hpsi : Continuous fun z : ℂ => psi β z := by unfold psi; fun_prop
    fun_prop
  refine Integrable.mono' hprod hcont.aestronglyMeasurable ?_
  · filter_upwards with p
    rw [norm_damped_fubini_integrand]

theorem F_damped_M_F_eq_integral_K (β a : ℂ) (hβ : β ≠ 0)
    (ha : a ≠ 0) (ε : ℝ) (hε : 0 < ε) (f : SchwartzMap ℂ ℂ) (y : ℂ) :
    F β (fun x : ℂ =>
      Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) *
        psi β (a * x ^ 2) * F β (⇑f) x) y =
      ∫ z : ℂ, f z * K β ε a (y + z) ∂mu β := by
  haveI : SFinite (mu β) := by rw [mu]; infer_instance
  have hDint := integrable_damped_fubini_integrand β a hβ ha ε hε f y
  have hfac : ∀ x z : ℂ,
      Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) * f z * psi β (a * x ^ 2 - x * (y + z)) =
        Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) * psi β (a * x ^ 2) *
          psi β (-x * y) * (f z * psi β (-x * z)) := by
    intro x z
    rw [show a * x ^ 2 - x * (y + z) = a * x ^ 2 + (-x * y + -x * z) by ring]
    rw [psi_add, psi_add]
    ring
  have hinner : ∀ x : ℂ,
      (∫ z : ℂ, Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) * f z *
          psi β (a * x ^ 2 - x * (y + z)) ∂mu β) =
        (Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) * psi β (a * x ^ 2) *
          F β (⇑f) x) * psi β (-x * y) := by
    intro x
    calc ∫ z : ℂ, Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) * f z *
            psi β (a * x ^ 2 - x * (y + z)) ∂mu β
        = ∫ z : ℂ, Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) * psi β (a * x ^ 2) *
            psi β (-x * y) * (f z * psi β (-x * z)) ∂mu β :=
          integral_congr_ae (Eventually.of_forall (fun z => hfac x z))
      _ = (Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) * psi β (a * x ^ 2) * psi β (-x * y)) *
            ∫ z : ℂ, f z * psi β (-x * z) ∂mu β := by
          rw [integral_const_mul]
      _ = (Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) * psi β (a * x ^ 2) *
            F β (⇑f) x) * psi β (-x * y) := by
          have hF : (∫ z : ℂ, f z * psi β (-x * z) ∂mu β) = F β (⇑f) x := by
            rw [F]
            exact integral_congr_ae (Eventually.of_forall (fun z => by
              show f z * psi β (-x * z) = ⇑f z * psi β (-z * x)
              rw [show (-x) * z = (-z) * x by ring]))
          rw [hF]; ring
  have hinner2 : ∀ z : ℂ,
      (∫ x : ℂ, Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) * f z *
          psi β (a * x ^ 2 - x * (y + z)) ∂mu β) =
        f z * K β ε a (y + z) := by
    intro z
    calc ∫ x : ℂ, Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) * f z *
            psi β (a * x ^ 2 - x * (y + z)) ∂mu β
        = ∫ x : ℂ, f z * (Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) *
            psi β (a * x ^ 2 - x * (y + z))) ∂mu β :=
          integral_congr_ae (Eventually.of_forall (fun x => by ring))
      _ = f z * ∫ x : ℂ, Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) *
            psi β (a * x ^ 2 - x * (y + z)) ∂mu β := by
          rw [integral_const_mul]
      _ = f z * K β ε a (y + z) := by rw [K]
  rw [F]
  calc ∫ x : ℂ, (Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) * psi β (a * x ^ 2) *
          F β (⇑f) x) * psi β (-x * y) ∂mu β
      = ∫ x : ℂ, ∫ z : ℂ, Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) * f z *
          psi β (a * x ^ 2 - x * (y + z)) ∂mu β ∂mu β :=
        integral_congr_ae (Eventually.of_forall (fun x => (hinner x).symm))
    _ = ∫ z : ℂ, ∫ x : ℂ, Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) * f z *
          psi β (a * x ^ 2 - x * (y + z)) ∂mu β ∂mu β :=
        integral_integral_swap (f := fun x z : ℂ => Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) * f z *
          psi β (a * x ^ 2 - x * (y + z))) hDint
    _ = ∫ z : ℂ, f z * K β ε a (y + z) ∂mu β :=
        integral_congr_ae (Eventually.of_forall (fun z => hinner2 z))

theorem tendsto_F_damped_M_F (β a : ℂ) (hβ : β ≠ 0) (ha : a ≠ 0)
    (f : SchwartzMap ℂ ℂ) (y : ℂ) :
    Tendsto (fun ε : ℝ =>
      F β (fun x : ℂ =>
        Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) *
          psi β (a * x ^ 2) * F β (⇑f) x) y)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (F β (M β a (F β (⇑f))) y)) := by
  haveI : SFinite (mu β) := by rw [mu]; infer_instance
  have hpsi : Continuous fun z : ℂ => psi β z := by unfold psi; fun_prop
  have hFint : Integrable (fun x : ℂ => F β (⇑f) x) (mu β) := integrable_F_schwartz_mu β f
  have hFmeas : AEStronglyMeasurable (fun x : ℂ => F β (⇑f) x) (mu β) := hFint.aestronglyMeasurable
  have hbint : Integrable (fun x : ℂ => ‖F β (⇑f) x‖) (mu β) := hFint.norm
  change Tendsto (fun ε : ℝ => ∫ x : ℂ,
      (Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) * psi β (a * x ^ 2) * F β (⇑f) x) *
        psi β (-x * y) ∂mu β)
    (nhdsWithin 0 (Set.Ioi 0))
    (nhds (∫ x : ℂ, (psi β (a * x ^ 2) * F β (⇑f) x) * psi β (-x * y) ∂mu β))
  refine tendsto_integral_filter_of_dominated_convergence (fun x : ℂ => ‖F β (⇑f) x‖) ?_ ?_ hbint ?_
  · filter_upwards with ε
    have hcont : Continuous (fun x : ℂ =>
        Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) * psi β (a * x ^ 2) * psi β (-x * y)) := by
      fun_prop
    have hEq : (fun x : ℂ =>
        (Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) * psi β (a * x ^ 2) * F β (⇑f) x) *
          psi β (-x * y)) =
        fun x : ℂ => (Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) * psi β (a * x ^ 2) *
          psi β (-x * y)) * F β (⇑f) x := by
      funext x; ring
    rw [hEq]
    exact hcont.aestronglyMeasurable.mul hFmeas
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards with x
    have hle : Real.exp (-ε * ‖x‖ ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_mul]
      exact neg_nonpos.mpr (mul_nonneg hε.le (sq_nonneg ‖x‖))
    simp only [norm_mul, norm_exp_damped, norm_psi, mul_one, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hle
  · filter_upwards with x
    have hc0 : Tendsto (fun ε : ℝ => -(ε:ℂ) * (‖x‖:ℂ)^2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hcont : Continuous (fun ε : ℝ => -(ε:ℂ) * (‖x‖:ℂ)^2) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hc : Tendsto (fun ε : ℝ => Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hfun : (fun ε : ℝ => Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)))
          = (fun ε : ℝ => Complex.exp (-(ε:ℂ) * (‖x‖:ℂ)^2)) := by
        funext ε; congr 1; push_cast; ring
      rw [hfun]
      have hcomp := (Complex.continuous_exp.tendsto 0).comp hc0
      rw [Complex.exp_zero] at hcomp
      exact hcomp
    have hEq : (fun ε : ℝ =>
        (Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) * psi β (a * x ^ 2) * F β (⇑f) x) *
          psi β (-x * y))
        = fun ε : ℝ => Complex.exp (((-ε * ‖x‖ ^ 2 : ℝ) : ℂ)) *
          ((psi β (a * x ^ 2) * F β (⇑f) x) * psi β (-x * y)) := by
      funext ε; ring
    rw [hEq]
    simpa using hc.mul_const ((psi β (a * x ^ 2) * F β (⇑f) x) * psi β (-x * y))

end
end DedekindZetaZeroFree.ComplexWeil

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.Complex.SchwartzFourierModel
section






namespace DedekindZetaZeroFree.ComplexWeil

noncomputable section
open MeasureTheory

def FT (β : ℂ) (h : ℂ → ℂ) (y : ℂ) : ℂ :=
  (‖β‖ : ℂ) * ∫ z : ℂ, h z * psi β (-z * y) ∂(volume : Measure ℂ)

theorem FT_eq_F (β : ℂ) (h : ℂ → ℂ) (y : ℂ) :
    FT β h y = F β h y := by
  simp [FT, F, mu, integral_smul_measure, ENNReal.toReal_ofReal, norm_nonneg, smul_eq_mul]

end
end DedekindZetaZeroFree.ComplexWeil

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.Complex.AbelKernelConvergence
section






namespace DedekindZetaZeroFree.ComplexWeil

noncomputable section
open MeasureTheory Filter
open scoped Topology

def PK (β a : ℂ) (ε : ℝ) : ℂ :=
  ((‖β‖ * Real.pi / Real.sqrt (ε ^ 2 + 4 * Real.pi ^ 2 * ‖β * a‖ ^ 2) : ℝ) : ℂ)

def EK (β a u ξ : ℂ) (ε : ℝ) : ℂ :=
  -(Real.pi : ℂ) ^ 2 * ((β * u * ξ).re : ℂ) ^ 2 /
      ((ε : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (‖β * a‖ : ℂ)) -
    (Real.pi : ℂ) ^ 2 * ((β * u * ξ).im : ℂ) ^ 2 /
      ((ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (‖β * a‖ : ℂ))

private lemma K_eq (β a u ξ : ℂ) (hβ : β ≠ 0) (ha : a ≠ 0)
    (hu : ‖u‖ = 1) (hrot : β * a * u ^ 2 = (‖β * a‖ : ℂ))
    (ε : ℝ) (hε : 0 < ε) :
    K β ε a ξ = PK β a ε * Complex.exp (EK β a u ξ ε) := by
  simpa only [PK, EK] using damped_gaussian_evaluation β a ξ hβ ha ε hε u hu hrot

private lemma prefactor_le (β a : ℂ) (hβ : β ≠ 0) (ha : a ≠ 0) (ε : ℝ) :
    ‖β‖ * Real.pi / Real.sqrt (ε ^ 2 + 4 * Real.pi ^ 2 * ‖β * a‖ ^ 2) ≤ 1 / (2 * ‖a‖) := by
  have hbn : 0 < ‖β‖ := norm_pos_iff.mpr hβ
  have han : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hr : 0 < ‖β * a‖ := by rw [norm_mul]; positivity
  have h2πr : 0 ≤ 2 * Real.pi * ‖β * a‖ := by positivity
  have hsq : (2 * Real.pi * ‖β * a‖) ^ 2 ≤ ε ^ 2 + 4 * Real.pi ^ 2 * ‖β * a‖ ^ 2 := by
    nlinarith [sq_nonneg ε]
  have hs : 2 * Real.pi * ‖β * a‖ ≤ Real.sqrt (ε ^ 2 + 4 * Real.pi ^ 2 * ‖β * a‖ ^ 2) := by
    rw [← Real.sqrt_sq h2πr]
    exact Real.sqrt_le_sqrt hsq
  have hnum : 0 ≤ ‖β‖ * Real.pi := by positivity
  calc ‖β‖ * Real.pi / Real.sqrt (ε ^ 2 + 4 * Real.pi ^ 2 * ‖β * a‖ ^ 2)
      ≤ ‖β‖ * Real.pi / (2 * Real.pi * ‖β * a‖) :=
        div_le_div_of_nonneg_left hnum (by positivity) hs
    _ = 1 / (2 * ‖a‖) := by
        rw [norm_mul]
        have hb0 : ‖β‖ ≠ 0 := ne_of_gt hbn
        have hp0 : Real.pi ≠ 0 := Real.pi_ne_zero
        have ha0 : ‖a‖ ≠ 0 := ne_of_gt han
        field_simp

private lemma re_div_nonneg (s : ℝ) (hs : 0 ≤ s) (b : ℂ) (hb : 0 ≤ b.re) :
    0 ≤ ((s : ℂ) / b).re := by
  rw [div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re, ← mul_div_assoc]
  exact div_nonneg (mul_nonneg hs hb) (Complex.normSq_nonneg b)

private lemma re_div_nonpos (s : ℝ) (hs : s ≤ 0) (b : ℂ) (hb : 0 ≤ b.re) :
    ((s : ℂ) / b).re ≤ 0 := by
  rw [div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re, ← mul_div_assoc]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hs hb)
    (Complex.normSq_nonneg b)

private lemma EK_re_le_zero (β a u ξ : ℂ) (ε : ℝ) (hε : 0 < ε) :
    (EK β a u ξ ε).re ≤ 0 := by
  have hM : 0 ≤ ((ε : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (‖β * a‖ : ℂ)).re := by
    simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    linarith
  have hP : 0 ≤ ((ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (‖β * a‖ : ℂ)).re := by
    simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    linarith
  have h1 : ((-(Real.pi : ℂ) ^ 2 * ((β * u * ξ).re : ℂ) ^ 2 /
      ((ε : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (‖β * a‖ : ℂ)))).re ≤ 0 := by
    have hz : -(Real.pi : ℂ) ^ 2 * ((β * u * ξ).re : ℂ) ^ 2 =
        ((-(Real.pi ^ 2 * (β * u * ξ).re ^ 2) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hz]
    exact re_div_nonpos _ (by nlinarith [Real.pi_pos, sq_nonneg (β * u * ξ).re]) _ hM
  have h2 : 0 ≤ ((Real.pi : ℂ) ^ 2 * ((β * u * ξ).im : ℂ) ^ 2 /
      ((ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (‖β * a‖ : ℂ))).re := by
    have hz : (Real.pi : ℂ) ^ 2 * ((β * u * ξ).im : ℂ) ^ 2 =
        ((Real.pi ^ 2 * (β * u * ξ).im ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hz]
    exact re_div_nonneg _ (by positivity) _ hP
  simp only [EK, Complex.sub_re]
  linarith

theorem norm_K_le (β a : ℂ) (hβ : β ≠ 0) (ha : a ≠ 0)
    (ε : ℝ) (hε : 0 < ε) (ξ : ℂ) :
    ‖K β ε a ξ‖ ≤ 1 / (2 * ‖a‖) := by
  obtain ⟨u, hu, hrot⟩ := exists_quadratic_unit β a hβ ha
  rw [K_eq β a u ξ hβ ha hu hrot ε hε, norm_mul, Complex.norm_exp]
  have hPnn : 0 ≤ ‖β‖ * Real.pi / Real.sqrt (ε ^ 2 + 4 * Real.pi ^ 2 * ‖β * a‖ ^ 2) := by
    positivity
  have hnorm : ‖PK β a ε‖ =
      ‖β‖ * Real.pi / Real.sqrt (ε ^ 2 + 4 * Real.pi ^ 2 * ‖β * a‖ ^ 2) := by
    show ‖((‖β‖ * Real.pi / Real.sqrt (ε ^ 2 + 4 * Real.pi ^ 2 * ‖β * a‖ ^ 2) : ℝ) : ℂ)‖ =
        ‖β‖ * Real.pi / Real.sqrt (ε ^ 2 + 4 * Real.pi ^ 2 * ‖β * a‖ ^ 2)
    exact (RCLike.norm_ofReal _).trans (abs_of_nonneg hPnn)
  rw [hnorm]
  have hexp : Real.exp (EK β a u ξ ε).re ≤ 1 :=
    Real.exp_le_one_iff.mpr (EK_re_le_zero β a u ξ ε hε)
  calc ‖β‖ * Real.pi / Real.sqrt (ε ^ 2 + 4 * Real.pi ^ 2 * ‖β * a‖ ^ 2) *
        Real.exp (EK β a u ξ ε).re
      ≤ ‖β‖ * Real.pi / Real.sqrt (ε ^ 2 + 4 * Real.pi ^ 2 * ‖β * a‖ ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hexp hPnn
    _ = ‖β‖ * Real.pi / Real.sqrt (ε ^ 2 + 4 * Real.pi ^ 2 * ‖β * a‖ ^ 2) := mul_one _
    _ ≤ 1 / (2 * ‖a‖) := prefactor_le β a hβ ha ε

private lemma EK_continuous (β a u ξ : ℂ) (hβ : β ≠ 0) (ha : a ≠ 0) :
    Continuous (EK β a u ξ) := by
  have hr : 0 < ‖β * a‖ := norm_pos_iff.mpr (mul_ne_zero hβ ha)
  have hm (ε : ℝ) : ((ε : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (‖β * a‖ : ℂ)) ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp [Complex.mul_im, Complex.mul_re] at hi
    rcases hi with hi | hi
    · exact hβ hi
    · exact ha hi
  have hp (ε : ℝ) : ((ε : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (‖β * a‖ : ℂ)) ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp [Complex.mul_im, Complex.mul_re] at hi
    rcases hi with hi | hi
    · exact hβ hi
    · exact ha hi
  unfold EK
  fun_prop

private lemma PK_continuous (β a : ℂ) (hβ : β ≠ 0) (ha : a ≠ 0) :
    Continuous (PK β a) := by
  have hr : 0 < ‖β * a‖ := norm_pos_iff.mpr (mul_ne_zero hβ ha)
  have hs (ε : ℝ) : Real.sqrt (ε ^ 2 + 4 * Real.pi ^ 2 * ‖β * a‖ ^ 2) ≠ 0 := by
    apply ne_of_gt
    apply Real.sqrt_pos.mpr
    positivity
  unfold PK
  fun_prop

private lemma PK_zero (β a : ℂ) (hβ : β ≠ 0) (ha : a ≠ 0) :
    PK β a 0 = ((1 / (2 * ‖a‖) : ℝ) : ℂ) := by
  have hb0 : ‖β‖ ≠ 0 := norm_ne_zero_iff.mpr hβ
  have ha0 : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hs : 4 * Real.pi ^ 2 * ‖β * a‖ ^ 2 = (2 * Real.pi * ‖β * a‖) ^ 2 := by ring
  simp only [PK, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, hs,
    Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.pi * ‖β * a‖)]
  congr 1
  rw [norm_mul]
  field_simp

private lemma EK_zero (β a u ξ : ℂ) (hβ : β ≠ 0) (ha : a ≠ 0)
    (hrot : β * a * u ^ 2 = (‖β * a‖ : ℂ)) :
    EK β a u ξ 0 = (((2 * Real.pi * (β * (-ξ ^ 2 / (4 * a))).re : ℝ) : ℂ) * Complex.I) := by
  have hr : (‖β * a‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_ne_zero_iff.mpr (mul_ne_zero hβ ha))
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hRe : (β * (-ξ ^ 2 / (4 * a))).re =
      -(((β * u * ξ).re ^ 2 - (β * u * ξ).im ^ 2) / ‖β * a‖) / 4 := by
    rw [frequency_square_difference β a u ξ hβ ha hrot]
    have h : β * (-ξ ^ 2 / (4 * a)) = -(β * ξ ^ 2 / a) / 4 := by ring
    rw [h]
    simp
  rw [hRe]
  unfold EK
  push_cast
  simp only [Complex.ofReal_zero, zero_sub, zero_add]
  rw [div_neg_eq_neg_div, div_eq_mul_inv, div_eq_mul_inv]
  simp only [mul_inv_rev, Complex.inv_I]
  field_simp
  ring

theorem tendsto_K (β a : ℂ) (hβ : β ≠ 0) (ha : a ≠ 0) (ξ : ℂ) :
    Tendsto (fun ε : ℝ => K β ε a ξ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (((1 / (2 * ‖a‖) : ℝ) : ℂ) * psi β (-ξ ^ 2 / (4 * a)))) := by
  obtain ⟨u, hu, hrot⟩ := exists_quadratic_unit β a hβ ha
  have h : Tendsto (fun ε => PK β a ε * Complex.exp (EK β a u ξ ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (PK β a 0 * Complex.exp (EK β a u ξ 0))) :=
    ((PK_continuous β a hβ ha).continuousAt.tendsto.mul
      (Complex.continuous_exp.comp (EK_continuous β a u ξ hβ ha)).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  rw [PK_zero β a hβ ha, EK_zero β a u ξ hβ ha hrot] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (K_eq β a u ξ hβ ha hu hrot ε hε).symm

theorem norm_schwartz_mul_K_le (β a : ℂ) (hβ : β ≠ 0) (ha : a ≠ 0)
    (ε : ℝ) (hε : 0 < ε) (f : SchwartzMap ℂ ℂ) (y z : ℂ) :
    ‖f z * K β ε a (y + z)‖ ≤ (1 / (2 * ‖a‖)) * ‖f z‖ := by
  rw [norm_mul, mul_comm (1 / (2 * ‖a‖))]
  exact mul_le_mul_of_nonneg_left (norm_K_le β a hβ ha ε hε (y + z)) (norm_nonneg _)

theorem integrable_schwartz_kernel_bound (β a : ℂ) (f : SchwartzMap ℂ ℂ) :
    Integrable (fun z : ℂ => (1 / (2 * ‖a‖)) * ‖f z‖) (mu β) := by
  exact (integrable_schwartz_mu β f).norm.const_mul _

theorem tendsto_integral_schwartz_mul_K (β a : ℂ) (hβ : β ≠ 0) (ha : a ≠ 0)
    (f : SchwartzMap ℂ ℂ) (y : ℂ) :
    Tendsto (fun ε : ℝ => ∫ z : ℂ, f z * K β ε a (y + z) ∂mu β)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ z : ℂ, f z * ((1 / (2 * ‖a‖) : ℝ) : ℂ) *
        psi β (-(y + z) ^ 2 / (4 * a)) ∂mu β)) := by
  obtain ⟨u, hu, hrot⟩ := exists_quadratic_unit β a hβ ha
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z : ℂ => (1 / (2 * ‖a‖)) * ‖f z‖)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hc : Continuous (fun z : ℂ => f z * K β ε a (y + z)) := by
      have heq : (fun z : ℂ => f z * K β ε a (y + z)) =
          (fun z : ℂ => f z * (PK β a ε * Complex.exp (EK β a u (y + z) ε))) := by
        funext z
        rw [K_eq β a u (y + z) hβ ha hu hrot ε hε]
      rw [heq]
      unfold EK
      fun_prop
    exact hc.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Filter.Eventually.of_forall (fun z => norm_schwartz_mul_K_le β a hβ ha ε hε f y z)
  · exact integrable_schwartz_kernel_bound β a f
  · exact Filter.Eventually.of_forall fun z => by
      simpa only [mul_assoc] using (tendsto_K β a hβ ha (y + z)).const_mul (f z)

end
end DedekindZetaZeroFree.ComplexWeil

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.Quotients.HaarPushforwardsAndSupport
section






noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory

namespace DedekindZetaZeroFree.KPContSectorFixedPushforwardSupport

open KPContSectorCoveredQuotientVocabulary
open KPContSectorQuotientRelationsComparison

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

instance instMeasurableSpaceCentralOrbitQuotient
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ) :
    MeasurableSpace (CentralOrbitQuotient F ζ hζ U) := borel _

instance instBorelSpaceCentralOrbitQuotient
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ) :
    BorelSpace (CentralOrbitQuotient F ζ hζ U) := ⟨rfl⟩

def coveredMeasure (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ) :
    Measure (CoveredSpherical F ζ hζ U) :=
  Measure.map (piTilde F ζ hζ U) R.quotientHaar

def orbitProjection (U : KPMsFixedHaarDisintegration.Level F ζ hζ) :
    CoveredSpherical F ζ hζ U → CentralOrbitQuotient F ζ hζ U :=
  Quotient.mk (MulAction.orbitRel (rootsOfUnity 3 F) (CoveredSpherical F ζ hζ U))

def orbitMeasure (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ) :
    Measure (CentralOrbitQuotient F ζ hζ U) :=
  Measure.map (orbitProjection F ζ hζ U) (coveredMeasure F ζ hζ R U)

def coveredChartMeasure (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (V : Set (CoveredSpherical F ζ hζ U)) : Measure V :=
  (coveredMeasure F ζ hζ R U).comap Subtype.val

def sphericalChartMeasure (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (V : Set (KPMsFixedHaarDisintegration.Spherical F ζ hζ U)) : Measure V :=
  (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).comap Subtype.val

theorem commuting_square
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ) :
    q F ζ hζ U ∘ piTilde F ζ hζ U = P.projection U := by
  funext x
  obtain ⟨g, rfl⟩ := Quotient.mk_surjective x
  obtain ⟨e, he⟩ :=
    KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent.fullCusp_product_splitting
      F ζ hζ
  obtain ⟨p, hp⟩ : ∃ p : KPSmoothActualFlowData.GInfinity F × KPFiniteCuspAtlas.FiniteCover F ζ hζ,
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ p.1 * (p.2 : ActualCover F ζ hζ) = g :=
    ⟨e.symm g, by rw [← he (e.symm g).1 (e.symm g).2]; exact e.apply_symm_apply g⟩
  rw [← hp]
  simp only [Function.comp_apply]
  change q F ζ hζ U (piTilde F ζ hζ U
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ p.1 * (p.2 : ActualCover F ζ hζ)))) =
    P.projection U (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ p.1 * (p.2 : ActualCover F ζ hζ)))
  rw [KPContSectorQuotientRelationsComparison.piTilde_quotientMap F ζ hζ U p.1 p.2,
    P.formula U p.1 p.2]
  exact KPContSectorCoveredQuotientVocabulary.q_mk F ζ hζ U _ p.2

theorem map_q_coveredMeasure
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ) :
    Measure.map (q F ζ hζ U) (coveredMeasure F ζ hζ R U) =
      KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U := by
  rw [coveredMeasure, KPMsFixedHaarDisintegration.sphericalMeasure]
  rw [Measure.map_map
    (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U).measurable
    (KPContSectorQuotientRelationsComparison.piTilde_continuous F ζ hζ U).measurable]
  rw [commuting_square F ζ hζ P U]

structure LevelSupport (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ) : Prop where
  square : q F ζ hζ U ∘ piTilde F ζ hζ U = P.projection U
  pushforward : Measure.map (q F ζ hζ U) (coveredMeasure F ζ hζ R U) =
    KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U
  covered_open_positive : (coveredMeasure F ζ hζ R U).IsOpenPosMeasure
  spherical_open_positive :
    (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).IsOpenPosMeasure
  orbit_measure_preserving : MeasurePreserving (centralOrbitHomeomorph F ζ hζ U)
    (orbitMeasure F ζ hζ R U)
    (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U)
  covered_chart_open_positive : ∀ (V : Set (CoveredSpherical F ζ hζ U)),
    IsOpen V → (coveredChartMeasure F ζ hζ R U V).IsOpenPosMeasure
  spherical_chart_open_positive :
    ∀ (V : Set (KPMsFixedHaarDisintegration.Spherical F ζ hζ U)),
      IsOpen V → (sphericalChartMeasure F ζ hζ R P U V).IsOpenPosMeasure
  covered_relatively_open_positive : ∀ (V : Set (CoveredSpherical F ζ hζ U)),
    IsOpen V → ∀ (W : Set V), IsOpen W → W.Nonempty →
      0 < coveredChartMeasure F ζ hζ R U V W
  spherical_relatively_open_positive :
    ∀ (V : Set (KPMsFixedHaarDisintegration.Spherical F ζ hζ U)),
      IsOpen V → ∀ (W : Set V), IsOpen W → W.Nonempty →
        0 < sphericalChartMeasure F ζ hζ R P U V W

theorem levelSupport
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (hR : R.quotientHaar.IsOpenPosMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ) :
    LevelSupport F ζ hζ R P U := by
  have hcov : (coveredMeasure F ζ hζ R U).IsOpenPosMeasure := by
    haveI := hR
    exact Continuous.isOpenPosMeasure_map
      (KPContSectorQuotientRelationsComparison.piTilde_continuous F ζ hζ U)
      (KPContSectorQuotientRelationsComparison.piTilde_surjective F ζ hζ U)
  have hcovmap := map_q_coveredMeasure F ζ hζ R P U
  have hsph : (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).IsOpenPosMeasure := by
    rw [← hcovmap]
    haveI := hcov
    exact Continuous.isOpenPosMeasure_map
      (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U)
      (KPContSectorQuotientRelationsComparison.q_surjective F ζ hζ U)
  have hcovChart : ∀ V : Set (CoveredSpherical F ζ hζ U), IsOpen V →
      (coveredChartMeasure F ζ hζ R U V).IsOpenPosMeasure := by
    intro V hV
    haveI := hcov
    exact Measure.IsOpenPosMeasure.comap (coveredMeasure F ζ hζ R U) hV.isOpenEmbedding_subtypeVal
  have hsphChart : ∀ V : Set (KPMsFixedHaarDisintegration.Spherical F ζ hζ U), IsOpen V →
      (sphericalChartMeasure F ζ hζ R P U V).IsOpenPosMeasure := by
    intro V hV
    haveI := hsph
    exact Measure.IsOpenPosMeasure.comap
      (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U) hV.isOpenEmbedding_subtypeVal
  refine ⟨commuting_square F ζ hζ P U, hcovmap, hcov, hsph, ?_, hcovChart, hsphChart, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · exact (KPContSectorQuotientRelationsComparison.centralOrbitHomeomorph F ζ hζ U).continuous.measurable
    · have hg : Measurable (KPContSectorQuotientRelationsComparison.centralOrbitHomeomorph
          F ζ hζ U) :=
        (KPContSectorQuotientRelationsComparison.centralOrbitHomeomorph F ζ hζ U).continuous.measurable
      have hf : Measurable (orbitProjection F ζ hζ U) :=
        (continuous_quotient_mk' (s := MulAction.orbitRel (rootsOfUnity 3 F)
          (CoveredSpherical F ζ hζ U))).measurable
      rw [orbitMeasure, Measure.map_map hg hf]
      rw [show (KPContSectorQuotientRelationsComparison.centralOrbitHomeomorph F ζ hζ U) ∘
          orbitProjection F ζ hζ U = q F ζ hζ U from
        funext (KPContSectorQuotientRelationsComparison.centralOrbitHomeomorph_mk F ζ hζ U)]
      exact hcovmap
  · intro V hV W hW hne
    haveI := hcovChart V hV
    exact hW.measure_pos _ hne
  · intro V hV W hW hne
    haveI := hsphChart V hV
    exact hW.measure_pos _ hne

end DedekindZetaZeroFree.KPContSectorFixedPushforwardSupport

namespace DedekindZetaZeroFree

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.LineBundles.GenuineScalarDescent
section






noncomputable section
open scoped Classical NumberField

namespace DedekindZetaZeroFree.KPContSectorScalarLineAlgebra

open KPContSectorCoveredQuotientVocabulary

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)

def GenuineCoveredScalars :
    Submodule ℂ (CoveredSpherical F ζ hζ U → ℂ) where
  carrier := {f | ∀ (ε : rootsOfUnity 3 F) (v : CoveredSpherical F ζ hζ U),
    f (z F ζ hζ U ε v) = (chi F ζ hζ ε : ℂ) * f v}
  zero_mem' := by intro ε v; simp
  add_mem' := by
    intro f g hf hg ε v
    simp only [Pi.add_apply, hf ε v, hg ε v]
    ring
  smul_mem' := by
    intro c f hf ε v
    simp only [Pi.smul_apply, smul_eq_mul, hf ε v]
    ring

def J : GenuineCoveredScalars F ζ hζ U ≃ₗ[ℂ]
    KPFiniteCuspAtlas.genuineScalars F ζ hζ U where
  toFun f := ⟨fun p => f.val (Quotient.mk (coveredRelation F ζ hζ U) p), by
    refine ⟨?_, ?_, ?_⟩
    · intro x c γ
      change f.val (Quotient.mk (coveredRelation F ζ hζ U)
          (γ • x, KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ * c)) =
        f.val (Quotient.mk (coveredRelation F ζ hζ U) (x, c))
      rw [← Quotient.sound (show coveredRelation F ζ hζ U (x, c)
        (γ • x, KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ * c) from
          ⟨γ, 1, by simp, by simp⟩)]
    · intro x c ε
      change f.val (Quotient.mk (coveredRelation F ζ hζ U)
          (x, KPCuspGenuineMonodromy.central F ζ hζ ε * c)) =
        (chi F ζ hζ ε : ℂ) * f.val (Quotient.mk (coveredRelation F ζ hζ U) (x, c))
      rw [← z_mk F ζ hζ U ε x c]
      exact f.property ε _
    · intro x c u
      change f.val (Quotient.mk (coveredRelation F ζ hζ U)
          (x, c * (u : FiniteCover F ζ hζ))) =
        f.val (Quotient.mk (coveredRelation F ζ hζ U) (x, c))
      rw [← Quotient.sound (show coveredRelation F ζ hζ U (x, c)
        (x, c * (u : FiniteCover F ζ hζ)) from ⟨1, u, by simp, by simp⟩)]⟩
  invFun g := ⟨Quotient.lift g.val (by
    intro a b hab
    obtain ⟨x, c⟩ := a
    obtain ⟨y, d⟩ := b
    obtain ⟨γ, u, hy, hd⟩ := hab
    subst hy
    subst hd
    rw [mul_assoc, g.property.1 x (c * (u : FiniteCover F ζ hζ)) γ,
      g.property.2.2 x c u]), by
    intro ε v
    refine Quotient.inductionOn v ?_
    intro p
    obtain ⟨x, c⟩ := p
    rw [z_mk]
    exact g.property.2.1 x c ε⟩
  left_inv := by
    intro f
    apply Subtype.ext
    funext v
    refine Quotient.inductionOn v ?_
    intro p
    rfl
  right_inv := by
    intro g
    apply Subtype.ext
    funext p
    rfl
  map_add' := by
    intro f g
    apply Subtype.ext
    funext p
    rfl
  map_smul' := by
    intro c f
    apply Subtype.ext
    funext p
    rfl

theorem J_apply (f : GenuineCoveredScalars F ζ hζ U)
    (x : SymmetricSpace F) (c : FiniteCover F ζ hζ) :
    (J F ζ hζ U f).val (x, c) =
      f.val (Quotient.mk (coveredRelation F ζ hζ U) (x, c)) := by
  rfl

variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

def S : GenuineCoveredScalars F ζ hζ U ≃ₗ[ℂ]
    (∀ i : Fin (H.atlas U).componentCount,
      KPCuspGenuineMonodromy.sections F ζ hζ U
        ((H.atlas U).representative i) ((H.atlas U).line i).rho) :=
  (J F ζ hζ U).trans (H.atlas U).scalar_realization

theorem S_apply (f : GenuineCoveredScalars F ζ hζ U)
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F) :
    (S F ζ hζ U R P H f i).val x =
      f.val (Quotient.mk (coveredRelation F ζ hζ U)
        (x, (H.atlas U).representative i)) := by
  rw [S, LinearEquiv.trans_apply,
    (H.atlas U).scalar_realization_formula (J F ζ hζ U f) i x,
    J_apply]

theorem group_lift_formula (f : GenuineCoveredScalars F ζ hζ U)
    (a : KPSmoothActualFlowData.GInfinity F) (c : FiniteCover F ζ hζ) :
    f.val (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ U
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
          (c : ActualCover F ζ hζ)))) =
      (J F ζ hζ U f).val (KPMsFixedHaarDisintegration.archBasepoint F a, c) := by
  rw [KPContSectorQuotientRelationsComparison.piTilde_quotientMap, J_apply]

theorem S_equivariance (f : GenuineCoveredScalars F ζ hζ U)
    (i : Fin (H.atlas U).componentCount)
    (γ : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))
    (x : SymmetricSpace F) :
    (S F ζ hζ U R P H f i).val ((γ : KPCuspArithmetic.PGL2 F) • x) =
      (chi F ζ hζ (((H.atlas U).line i).rho γ) : ℂ) *
        (S F ζ hζ U R P H f i).val x := by
  exact (S F ζ hζ U R P H f i).property.2 γ x

end DedekindZetaZeroFree.KPContSectorScalarLineAlgebra

namespace DedekindZetaZeroFree

open KPContSectorCoveredQuotientVocabulary KPContSectorScalarLineAlgebra

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.Quotients.CentralHaarInvariance
section






noncomputable section
open scoped Classical NumberField
open MeasureTheory

namespace DedekindZetaZeroFree.KPContSectorCentralHaarInvariance

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def t (ε : rootsOfUnity 3 F) :
    KPSmoothLocalQuotientCharts.X F ζ hζ → KPSmoothLocalQuotientCharts.X F ζ hζ :=
  KPSmoothActualFlowData.rightTranslate F ζ hζ
    (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε)

theorem t_quotientMap (ε : rootsOfUnity 3 F)
    (g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :
    t F ζ hζ ε (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) =
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (g * KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε) := rfl

theorem t_measurePreserving
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (ε : rootsOfUnity 3 F) :
    MeasurePreserving (t F ζ hζ ε) R.quotientHaar R.quotientHaar := by
  have hq_meas : Measurable (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) :=
    continuous_quotient_mk'.measurable
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable (Matrix (Fin 2) (Fin 2) F) :=
    inferInstanceAs (Countable (Fin 2 → Fin 2 → F))
  letI : Countable (KubotaRankTwo.GL2 F) := Units.val_injective.countable
  letI : Countable (KPRationalAdelicSplitting.RationalPGL2 F) :=
    (Quotient.mk'_surjective (s := QuotientGroup.leftRel
      (KPRationalAdelicSplitting.rationalScalars F))).countable
  letI : Countable (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ) :=
    Set.Countable.to_subtype (Set.countable_range (KPSmoothLocalQuotientCharts.rationalSplit F ζ hζ))
  letI : IsTopologicalGroup (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  letI : BorelSpace (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) := ⟨rfl⟩
  letI := R.adelic_isHaar
  set c := KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε with hc
  have hmem : c ∈ Subgroup.center (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :=
    KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨ε, rfl⟩
  have hcentral : ∀ g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ, g * c = c * g :=
    fun g => Subgroup.mem_center_iff.mp hmem g
  have hmulc_meas : Measurable (fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) :=
    (continuous_id.mul continuous_const).measurable
  have hmp : MeasurePreserving (fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c)
      R.adelicHaar R.adelicHaar := by
    have heq : (fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) =
        fun g => c * g := by
      funext g; exact hcentral g
    rw [heq]
    exact measurePreserving_mul_left R.adelicHaar c
  have hmp_inv : MeasurePreserving (fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c⁻¹)
      R.adelicHaar R.adelicHaar := by
    have hmem' : c⁻¹ ∈ Subgroup.center (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :=
      Subgroup.inv_mem _ hmem
    have hc' : ∀ g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ, g * c⁻¹ = c⁻¹ * g :=
      fun g => Subgroup.mem_center_iff.mp hmem' g
    have heq : (fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c⁻¹) =
        fun g => c⁻¹ * g := by
      funext g; exact hc' g
    rw [heq]
    exact measurePreserving_mul_left R.adelicHaar c⁻¹
  have hD' : IsFundamentalDomain (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ)
      ((fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) '' R.domain) R.adelicHaar := by
    refine IsFundamentalDomain.image_of_equiv (ν := R.adelicHaar) (μ := R.adelicHaar)
      R.domain_fundamental (Equiv.mulRight c) ?_ (Equiv.refl _) ?_
    · exact hmp_inv.quasiMeasurePreserving
    · intro g x
      show ((g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) * x) * c =
        (g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) * (x * c)
      rw [mul_assoc]
  have hmap_mulc :
      Measure.map (fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c)
        (R.adelicHaar.restrict R.domain) =
      R.adelicHaar.restrict
        ((fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) '' R.domain) := by
    let e : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ ≃ᵐ
        KPSmoothLocalQuotientCharts.ActualCover F ζ hζ :=
      (Homeomorph.mulRight c).toMeasurableEquiv
    have he : ⇑e = (fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) := rfl
    have hmap_e : Measure.map (⇑e) R.adelicHaar = R.adelicHaar := by
      rw [he]; exact hmp.map_eq
    have hpre : ⇑e ⁻¹'
        ((fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) '' R.domain)
        = R.domain := by
      rw [he]
      ext x
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨y, hy, hyx⟩
        have : y = x := mul_right_cancel hyx
        rwa [← this]
      · intro hx
        exact ⟨x, hx, rfl⟩
    have h := MeasurableEquiv.restrict_map e R.adelicHaar
      ((fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) '' R.domain)
    rw [hmap_e, hpre] at h
    rw [h, he]
  have hcont : Continuous (KPSmoothActualFlowData.rightTranslate F ζ hζ
      (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε)) :=
    (continuous_id.mul continuous_const).quotient_map' _
  have ht_meas : Measurable (t F ζ hζ ε) := hcont.borel_measurable
  have hdom_eq : Measure.map (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ)
        (R.adelicHaar.restrict
          ((fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) '' R.domain)) =
      Measure.map (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ)
        (R.adelicHaar.restrict R.domain) := by
    ext A hA
    have hA₀ : MeasurableSet (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ ⁻¹' A) := hq_meas hA
    rw [Measure.map_apply hq_meas hA, Measure.map_apply hq_meas hA,
      Measure.restrict_apply hA₀, Measure.restrict_apply hA₀]
    refine IsFundamentalDomain.measure_set_eq hD' R.domain_fundamental hA₀ (fun γ => ?_)
    ext x
    simp only [Set.mem_preimage]
    have hsmul : (γ • x : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) =
        (γ : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) * x := rfl
    rw [hsmul]
    have h : KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        ((γ : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) * x) =
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ x := by
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      simpa using (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ).inv_mem γ.property
    rw [h]
  have hcomp : t F ζ hζ ε ∘ KPSmoothLocalQuotientCharts.quotientMap F ζ hζ =
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ ∘
        (fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) := by
    funext g
    exact t_quotientMap F ζ hζ ε g
  refine ⟨ht_meas, ?_⟩
  rw [← R.quotient_normalization]
  rw [Measure.map_map ht_meas hq_meas, hcomp,
    ← Measure.map_map hq_meas hmulc_meas, hmap_mulc, hdom_eq]

private theorem exists_arch_mul_finite
    (g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :
    ∃ (a : KPSmoothActualFlowData.GInfinity F)
      (c : KPContSectorCoveredQuotientVocabulary.FiniteCover F ζ hζ),
      g = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
        (c : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) := by
  obtain ⟨e, he, _, _, hker, _, _⟩ :=
    PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  let p := e.symm g
  have hp : (p.2 : PGLComplex.AdelicSlicesRaw.ActualCover F ζ hζ) ∈
      (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ).ker := by
    rw [hker]
    exact p.2.property
  have hc : (p.2 : PGLComplex.AdelicSlicesRaw.ActualCover F ζ hζ) ∈
      KPContSectorCoveredQuotientVocabulary.FiniteCover F ζ hζ :=
    KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.complex_kernel_mem
      F ζ hζ (MonoidHom.mem_ker.mp hp)
  refine ⟨p.1, ⟨p.2, hc⟩, ?_⟩
  have hg := he p.1 p.2
  rw [show e p = g from e.apply_symm_apply g] at hg
  exact hg

theorem piTilde_t (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (ε : rootsOfUnity 3 F) :
    KPContSectorQuotientRelationsComparison.piTilde F ζ hζ U ∘ t F ζ hζ ε =
      KPContSectorCoveredQuotientVocabulary.z F ζ hζ U ε ∘
        KPContSectorQuotientRelationsComparison.piTilde F ζ hζ U := by
  funext x
  refine Quotient.inductionOn x (fun g => ?_)
  change KPContSectorQuotientRelationsComparison.piTilde F ζ hζ U
    (t F ζ hζ ε (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) = _
  obtain ⟨a, c, rfl⟩ := exists_arch_mul_finite F ζ hζ g
  rw [t_quotientMap]
  have hcentral : (c : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) *
      KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε =
      KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * c :=
    Subgroup.mem_center_iff.mp
      (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨ε, rfl⟩) c
  rw [mul_assoc, hcentral]
  change KPContSectorQuotientRelationsComparison.piTilde F ζ hζ U
    (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
        ((KPCuspGenuineMonodromy.central F ζ hζ ε * c :
          KPContSectorCoveredQuotientVocabulary.FiniteCover F ζ hζ) :
            KPSmoothLocalQuotientCharts.ActualCover F ζ hζ))) = _
  rw [KPContSectorQuotientRelationsComparison.piTilde_quotientMap]
  change _ = KPContSectorCoveredQuotientVocabulary.z F ζ hζ U ε
    (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ U
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c)))
  rw [KPContSectorQuotientRelationsComparison.piTilde_quotientMap,
    KPContSectorCoveredQuotientVocabulary.z_mk]

theorem z_measurePreserving
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ) (ε : rootsOfUnity 3 F) :
    MeasurePreserving (KPContSectorCoveredQuotientVocabulary.z F ζ hζ U ε)
      (KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U)
      (KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U) := by
  have hz : Measurable (KPContSectorCoveredQuotientVocabulary.z F ζ hζ U ε) :=
    (KPContSectorCoveredQuotientVocabulary.z F ζ hζ U ε).continuous.borel_measurable
  have hp : Measurable (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ U) :=
    (KPContSectorQuotientRelationsComparison.piTilde_continuous F ζ hζ U).borel_measurable
  have ht : Measurable (t F ζ hζ ε) := (t_measurePreserving F ζ hζ R ε).measurable
  refine ⟨hz, ?_⟩
  rw [KPContSectorFixedPushforwardSupport.coveredMeasure]
  rw [Measure.map_map hz hp, ← piTilde_t F ζ hζ U ε,
    ← Measure.map_map hp ht, (t_measurePreserving F ζ hζ R ε).map_eq]

end DedekindZetaZeroFree.KPContSectorCentralHaarInvariance

namespace DedekindZetaZeroFree

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.Quotients.PhaseComponentCharts
section






noncomputable section
open scoped Classical NumberField

namespace DedekindZetaZeroFree.KPContSectorPhaseComponentCharts

open KPContSectorCoveredQuotientVocabulary

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)

def centralLevel : Subgroup (rootsOfUnity 3 F) :=
  U.toOpenSubgroup.toSubgroup.comap (KPCuspGenuineMonodromy.central F ζ hζ)

abbrev PhaseSheets := (rootsOfUnity 3 F) ⧸ centralLevel F ζ hζ U

instance instTopologicalSpacePhaseSheets : TopologicalSpace (PhaseSheets F ζ hζ U) := ⊥
instance instDiscreteTopologyPhaseSheets : DiscreteTopology (PhaseSheets F ζ hζ U) := ⟨rfl⟩
instance instFinitePhaseSheets : Finite (PhaseSheets F ζ hζ U) := by
  letI : NeZero (3 : ℕ) := ⟨by norm_num⟩
  infer_instance

def phaseClass : rootsOfUnity 3 F →* PhaseSheets F ζ hζ U :=
  QuotientGroup.mk' (centralLevel F ζ hζ U)

variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

abbrev Component (i : Fin (H.atlas U).componentCount) :=
  KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i)

instance instMulActionPhaseProduct (i : Fin (H.atlas U).componentCount) :
    MulAction (Component F ζ hζ U R P H i)
      (PhaseSheets F ζ hζ U × SymmetricSpace F) where
  smul γ p := (p.1 * phaseClass F ζ hζ U (((H.atlas U).line i).rho γ)⁻¹,
    (γ : KPCuspArithmetic.PGL2 F) • p.2)
  one_smul := by
    intro p
    apply Prod.ext
    · change p.1 * phaseClass F ζ hζ U (((H.atlas U).line i).rho 1)⁻¹ = p.1
      simp
    · exact one_smul _ _
  mul_smul := by
    intro γ δ p
    apply Prod.ext
    · change p.1 * phaseClass F ζ hζ U (((H.atlas U).line i).rho (γ * δ))⁻¹ =
        (p.1 * phaseClass F ζ hζ U (((H.atlas U).line i).rho δ)⁻¹) *
          phaseClass F ζ hζ U (((H.atlas U).line i).rho γ)⁻¹
      simp only [map_mul, mul_inv_rev, mul_assoc]
    · exact mul_smul (γ : KPCuspArithmetic.PGL2 F) (δ : KPCuspArithmetic.PGL2 F) p.2

abbrev PhaseComponent (i : Fin (H.atlas U).componentCount) :=
  Quotient (MulAction.orbitRel (Component F ζ hζ U R P H i)
    (PhaseSheets F ζ hζ U × SymmetricSpace F))

abbrev PhaseModel := Σ i : Fin (H.atlas U).componentCount,
  PhaseComponent F ζ hζ U R P H i

def forgetPhase (i : Fin (H.atlas U).componentCount) :
    PhaseComponent F ζ hζ U R P H i →
      KPCuspSiegel.OrbitQuotient F (Component F ζ hζ U R P H i) :=
  Quotient.map Prod.snd (by
    intro p q h
    change p ∈ MulAction.orbit (Component F ζ hζ U R P H i) q at h
    change p.2 ∈ MulAction.orbit (Component F ζ hζ U R P H i) q.2
    rw [MulAction.mem_orbit_iff] at h ⊢
    obtain ⟨γ, hγ⟩ := h
    refine ⟨γ, ?_⟩
    rw [← hγ]
    rfl)

 theorem phaseShift_rel (i : Fin (H.atlas U).componentCount)
    (ε : rootsOfUnity 3 F) (p q : PhaseSheets F ζ hζ U × SymmetricSpace F)
    (h : MulAction.orbitRel (Component F ζ hζ U R P H i)
      (PhaseSheets F ζ hζ U × SymmetricSpace F) p q) :
    MulAction.orbitRel (Component F ζ hζ U R P H i)
      (PhaseSheets F ζ hζ U × SymmetricSpace F)
      (phaseClass F ζ hζ U ε * p.1, p.2)
      (phaseClass F ζ hζ U ε * q.1, q.2) := by
  change p ∈ MulAction.orbit (Component F ζ hζ U R P H i) q at h
  change (phaseClass F ζ hζ U ε * p.1, p.2) ∈
    MulAction.orbit (Component F ζ hζ U R P H i)
      (phaseClass F ζ hζ U ε * q.1, q.2)
  rw [MulAction.mem_orbit_iff] at h ⊢
  obtain ⟨γ, hγ⟩ := h
  refine ⟨γ, ?_⟩
  rw [← hγ]
  apply Prod.ext
  · show phaseClass F ζ hζ U ε * q.1 *
        phaseClass F ζ hζ U (((H.atlas U).line i).rho γ)⁻¹ =
      phaseClass F ζ hζ U ε *
        (q.1 * phaseClass F ζ hζ U (((H.atlas U).line i).rho γ)⁻¹)
    rw [mul_assoc]
  · rfl

def residualPhase (ε : rootsOfUnity 3 F) (i : Fin (H.atlas U).componentCount) :
    PhaseComponent F ζ hζ U R P H i ≃ₜ PhaseComponent F ζ hζ U R P H i where
  toFun := Quotient.map (fun p => (phaseClass F ζ hζ U ε * p.1, p.2))
    (fun a b h => phaseShift_rel F ζ hζ U R P H i ε a b h)
  invFun := Quotient.map (fun p => (phaseClass F ζ hζ U ε⁻¹ * p.1, p.2))
    (fun a b h => phaseShift_rel F ζ hζ U R P H i ε⁻¹ a b h)
  left_inv := by
    intro x
    induction x using Quotient.inductionOn with
    | h p =>
      apply Quotient.sound
      change (phaseClass F ζ hζ U ε⁻¹ * (phaseClass F ζ hζ U ε * p.1), p.2) ∈
        MulAction.orbit (Component F ζ hζ U R P H i) p
      rw [MulAction.mem_orbit_iff]
      refine ⟨1, ?_⟩
      rw [one_smul]
      apply Prod.ext
      · show p.1 = phaseClass F ζ hζ U ε⁻¹ * (phaseClass F ζ hζ U ε * p.1)
        rw [← mul_assoc, map_inv, inv_mul_cancel, one_mul]
      · rfl
  right_inv := by
    intro x
    induction x using Quotient.inductionOn with
    | h p =>
      apply Quotient.sound
      change (phaseClass F ζ hζ U ε * (phaseClass F ζ hζ U ε⁻¹ * p.1), p.2) ∈
        MulAction.orbit (Component F ζ hζ U R P H i) p
      rw [MulAction.mem_orbit_iff]
      refine ⟨1, ?_⟩
      rw [one_smul]
      apply Prod.ext
      · show p.1 = phaseClass F ζ hζ U ε * (phaseClass F ζ hζ U ε⁻¹ * p.1)
        rw [← mul_assoc, map_inv, mul_inv_cancel, one_mul]
      · rfl
  continuous_toFun := continuous_quot_map
    (fun a b h => phaseShift_rel F ζ hζ U R P H i ε a b h) (by fun_prop)
  continuous_invFun := continuous_quot_map
    (fun a b h => phaseShift_rel F ζ hζ U R P H i ε⁻¹ a b h) (by fun_prop)

private theorem central_comm (ε : rootsOfUnity 3 F) (c : FiniteCover F ζ hζ) :
    KPCuspGenuineMonodromy.central F ζ hζ ε * c =
      c * KPCuspGenuineMonodromy.central F ζ hζ ε := by
  apply Subtype.ext
  exact (Subgroup.mem_center_iff.mp
    (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ
      ⟨ε, rfl⟩) c).symm

 theorem phase_rel_forward (i : Fin (H.atlas U).componentCount)
    (ε δ : rootsOfUnity 3 F) (x y : SymmetricSpace F)
    (h : MulAction.orbitRel (Component F ζ hζ U R P H i)
      (PhaseSheets F ζ hζ U × SymmetricSpace F)
      (phaseClass F ζ hζ U ε, x) (phaseClass F ζ hζ U δ, y)) :
    (coveredRelation F ζ hζ U).r
      (x, KPCuspGenuineMonodromy.central F ζ hζ ε * (H.atlas U).representative i)
      (y, KPCuspGenuineMonodromy.central F ζ hζ δ * (H.atlas U).representative i) := by
  obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp
    (MulAction.orbitRel_apply.mp ((MulAction.orbitRel _ _).symm h))
  have hm := congrArg Prod.fst hγ
  have hx := congrArg Prod.snd hγ
  change phaseClass F ζ hζ U ε * phaseClass F ζ hζ U (((H.atlas U).line i).rho γ)⁻¹ =
    phaseClass F ζ hζ U δ at hm
  rw [← map_mul] at hm
  change QuotientGroup.mk' (centralLevel F ζ hζ U) _ =
    QuotientGroup.mk' (centralLevel F ζ hζ U) δ at hm
  rw [QuotientGroup.mk'_eq_mk'] at hm
  obtain ⟨η, hη, he⟩ := hm
  obtain ⟨u, hu⟩ := ((H.atlas U).line i).finite_comparison γ
  let c : U.toOpenSubgroup := ⟨KPCuspGenuineMonodromy.central F ζ hζ η, hη⟩
  refine ⟨γ.val, u⁻¹ * c, hx.symm, ?_⟩
  change KPCuspGenuineMonodromy.central F ζ hζ δ * (H.atlas U).representative i =
    KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ *
      (KPCuspGenuineMonodromy.central F ζ hζ ε * (H.atlas U).representative i) * ↑(u⁻¹ * c)
  rw [← mul_assoc (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ)]
  rw [← central_comm F ζ hζ ε (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ)]
  rw [mul_assoc (KPCuspGenuineMonodromy.central F ζ hζ ε)
    (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ), hu]
  change _ = KPCuspGenuineMonodromy.central F ζ hζ ε *
    (KPCuspGenuineMonodromy.central F ζ hζ (((H.atlas U).line i).rho γ)⁻¹ *
      (H.atlas U).representative i * u) *
        ((↑u : FiniteCover F ζ hζ)⁻¹ * KPCuspGenuineMonodromy.central F ζ hζ η)
  simp only [mul_assoc, mul_inv_cancel_left]
  rw [← central_comm F ζ hζ η ((H.atlas U).representative i)]
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, he]

private theorem phase_rel_backward (i : Fin (H.atlas U).componentCount)
    (ε δ : rootsOfUnity 3 F) (x y : SymmetricSpace F)
    (h : (coveredRelation F ζ hζ U).r
      (x, KPCuspGenuineMonodromy.central F ζ hζ ε * (H.atlas U).representative i)
      (y, KPCuspGenuineMonodromy.central F ζ hζ δ * (H.atlas U).representative i)) :
    MulAction.orbitRel (Component F ζ hζ U R P H i)
      (PhaseSheets F ζ hζ U × SymmetricSpace F)
      (phaseClass F ζ hζ U ε, x) (phaseClass F ζ hζ U δ, y) := by
  obtain ⟨γ, u, hx, hc⟩ := h
  change y = γ • x at hx
  change KPCuspGenuineMonodromy.central F ζ hζ δ * (H.atlas U).representative i =
    KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ *
      (KPCuspGenuineMonodromy.central F ζ hζ ε * (H.atlas U).representative i) * u at hc
  have hz (η : rootsOfUnity 3 F) :
      KPCuspGenuineMonodromy.finiteBase F ζ hζ (KPCuspGenuineMonodromy.central F ζ hζ η) = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [← (KPCuspGenuineMonodromy.finite_cover_exact F ζ hζ).2.1]
    exact ⟨η, rfl⟩
  have hp := congrArg (KPCuspGenuineMonodromy.finiteBase F ζ hζ) hc
  simp only [map_mul, hz, one_mul] at hp
  rw [← MonoidHom.comp_apply,
    (KPCuspGenuineMonodromy.finite_cover_exact F ζ hζ).2.2.2.1] at hp
  have hγ : γ ∈ Component F ζ hζ U R P H i := by
    change KPFiniteComponents.diagonal F γ ∈
      (U.toOpenSubgroup.toSubgroup.map (KPCuspGenuineMonodromy.finiteBase F ζ hζ)).map
        (MulAut.conj (KPCuspGenuineMonodromy.finiteBase F ζ hζ ((H.atlas U).representative i))).toMonoidHom
    refine ⟨KPCuspGenuineMonodromy.finiteBase F ζ hζ u⁻¹, ⟨u⁻¹, u⁻¹.property, rfl⟩, ?_⟩
    change KPCuspGenuineMonodromy.finiteBase F ζ hζ ((H.atlas U).representative i) *
      KPCuspGenuineMonodromy.finiteBase F ζ hζ u⁻¹ *
        (KPCuspGenuineMonodromy.finiteBase F ζ hζ ((H.atlas U).representative i))⁻¹ = _
    rw [map_inv]
    have he := congrArg (fun z => z *
      (KPCuspGenuineMonodromy.finiteBase F ζ hζ u)⁻¹ *
        (KPCuspGenuineMonodromy.finiteBase F ζ hζ ((H.atlas U).representative i))⁻¹) hp
    simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using he
  let g : Component F ζ hζ U R P H i := ⟨γ, hγ⟩
  obtain ⟨v, hv⟩ := ((H.atlas U).line i).finite_comparison g
  have he : KPCuspGenuineMonodromy.central F ζ hζ δ =
      KPCuspGenuineMonodromy.central F ζ hζ (ε * (((H.atlas U).line i).rho g)⁻¹) *
        ((v : FiniteCover F ζ hζ) * u) := by
    rw [← mul_assoc (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ),
      ← central_comm F ζ hζ ε] at hc
    rw [mul_assoc (KPCuspGenuineMonodromy.central F ζ hζ ε)
      (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ), hv] at hc
    rw [← mul_assoc, ← mul_assoc, ← map_mul] at hc
    rw [central_comm F ζ hζ (ε * (((H.atlas U).line i).rho g)⁻¹),
      central_comm F ζ hζ δ ((H.atlas U).representative i), mul_assoc] at hc
    exact mul_left_cancel (by simpa only [mul_assoc] using hc)
  have hm : phaseClass F ζ hζ U ε *
      phaseClass F ζ hζ U (((H.atlas U).line i).rho g)⁻¹ = phaseClass F ζ hζ U δ := by
    rw [← map_mul]
    apply (QuotientGroup.mk'_eq_mk' (centralLevel F ζ hζ U)).mpr
    refine ⟨(ε * (((H.atlas U).line i).rho g)⁻¹)⁻¹ * δ, ?_, mul_inv_cancel_left _ _⟩
    change KPCuspGenuineMonodromy.central F ζ hζ _ ∈ U.toOpenSubgroup
    rw [map_mul, map_inv, he, inv_mul_cancel_left]
    exact U.toOpenSubgroup.mul_mem v.property u.property
  apply (MulAction.orbitRel _ _).symm
  apply MulAction.orbitRel_apply.mpr
  apply MulAction.mem_orbit_iff.mpr
  refine ⟨g, ?_⟩
  apply Prod.ext
  · exact hm
  · exact hx.symm

 theorem out_class (m : PhaseSheets F ζ hζ U) :
    phaseClass F ζ hζ U m.out = m := Quotient.out_eq m

 def forward (i : Fin (H.atlas U).componentCount) :
    PhaseComponent F ζ hζ U R P H i → CoveredSpherical F ζ hζ U :=
  Quotient.lift (fun p => Quotient.mk (coveredRelation F ζ hζ U)
    (p.2, KPCuspGenuineMonodromy.central F ζ hζ p.1.out * (H.atlas U).representative i)) (by
      intro p r h
      apply Quotient.sound
      apply phase_rel_forward F ζ hζ U R P H i
      simpa only [out_class] using h)

private theorem forward_mk (i : Fin (H.atlas U).componentCount) (ε : rootsOfUnity 3 F)
    (x : SymmetricSpace F) :
    forward F ζ hζ U R P H i (Quotient.mk _ (phaseClass F ζ hζ U ε,x)) =
      Quotient.mk (coveredRelation F ζ hζ U)
        (x, KPCuspGenuineMonodromy.central F ζ hζ ε * (H.atlas U).representative i) := by
  apply Quotient.sound
  apply phase_rel_forward F ζ hζ U R P H i
  rw [out_class]

 theorem forward_continuous (i : Fin (H.atlas U).componentCount) :
    Continuous (forward F ζ hζ U R P H i) := by
  apply Continuous.quotient_lift
  apply continuous_quot_mk.comp
  apply Continuous.prodMk continuous_snd
  have ho : Continuous (fun m : PhaseSheets F ζ hζ U =>
      KPCuspGenuineMonodromy.central F ζ hζ m.out * (H.atlas U).representative i) :=
    continuous_of_discreteTopology
  exact ho.comp continuous_fst

 theorem forward_forget (i : Fin (H.atlas U).componentCount)
    (v : PhaseComponent F ζ hζ U R P H i) :
    q F ζ hζ U (forward F ζ hζ U R P H i v) =
      (H.atlas U).components ⟨i, forgetPhase F ζ hζ U R P H i v⟩ := by
  induction v using Quotient.inductionOn with
  | h p =>
    change q F ζ hζ U (Quotient.mk _ (p.2,
      KPCuspGenuineMonodromy.central F ζ hζ p.1.out * (H.atlas U).representative i)) = _
    rw [← z_mk, q_z, q_mk, (H.atlas U).components_formula]
    rfl

 def globalForward : PhaseModel F ζ hζ U R P H → CoveredSpherical F ζ hζ U :=
  fun v => forward F ζ hζ U R P H v.1 v.2

 theorem global_injective : Function.Injective (globalForward F ζ hζ U R P H) := by
  rintro ⟨i,v⟩ ⟨j,w⟩ he
  have hf := congrArg (q F ζ hζ U) he
  rw [globalForward, globalForward, forward_forget, forward_forget] at hf
  have hij := congrArg Sigma.fst ((H.atlas U).components.injective hf)
  dsimp at hij
  subst j
  congr 1
  induction v using Quotient.inductionOn with
  | h p =>
    induction w using Quotient.inductionOn with
    | h r =>
      apply Quotient.sound
      have hr := Quotient.exact he
      have hp := phase_rel_backward F ζ hζ U R P H i p.1.out r.1.out p.2 r.2 hr
      simpa only [out_class] using hp

 theorem global_surjective : Function.Surjective (globalForward F ζ hζ U R P H) := by
  intro w
  obtain ⟨⟨i,v⟩, hv⟩ := (H.atlas U).components.surjective (q F ζ hζ U w)
  induction v using Quotient.inductionOn with
  | h x =>
    let v : PhaseComponent F ζ hζ U R P H i := Quotient.mk _ (phaseClass F ζ hζ U 1,x)
    have hq : q F ζ hζ U (forward F ζ hζ U R P H i v) = q F ζ hζ U w := by
      rw [forward_forget]
      exact hv
    obtain ⟨ε, hε⟩ := (KPContSectorQuotientRelationsComparison.q_eq_iff F ζ hζ U _ _).mp hq
    refine ⟨⟨i, Quotient.mk _ (phaseClass F ζ hζ U ε,x)⟩, ?_⟩
    rw [globalForward, forward_mk, hε]
    rw [show forward F ζ hζ U R P H i v =
      Quotient.mk (coveredRelation F ζ hζ U) (x,(H.atlas U).representative i) by
        rw [forward_mk]; simp, z_mk]
private theorem forget_continuous (i : Fin (H.atlas U).componentCount) :
    Continuous (forgetPhase F ζ hζ U R P H i) :=
  by
    apply Continuous.quotient_lift
    exact continuous_quot_mk.comp continuous_snd

private theorem forget_closed (i : Fin (H.atlas U).componentCount) :
    IsClosedMap (forgetPhase F ζ hζ U R P H i) := by
  intro s hs
  letI := MulAction.orbitRel (Component F ζ hζ U R P H i) (SymmetricSpace F)
  letI := MulAction.orbitRel (Component F ζ hζ U R P H i)
    (PhaseSheets F ζ hζ U × SymmetricSpace F)
  apply (isQuotientMap_quotient_mk'.isCoinducing.isClosed_preimage).mp
  have he : (Quotient.mk' : SymmetricSpace F → KPCuspSiegel.OrbitQuotient F
      (Component F ζ hζ U R P H i)) ⁻¹' (forgetPhase F ζ hζ U R P H i '' s) =
      Prod.snd '' ((Quotient.mk' : PhaseSheets F ζ hζ U × SymmetricSpace F →
        PhaseComponent F ζ hζ U R P H i) ⁻¹' s) := by
    ext x
    constructor
    · rintro ⟨v, hv, he⟩
      induction v using Quotient.inductionOn with
      | h p =>
        obtain ⟨γ, hγ⟩ := Quotient.exact he.symm
        refine ⟨γ • p, ?_, ?_⟩
        · have hq : Quotient.mk' (γ • p) = Quotient.mk' p :=
            Quotient.sound ⟨γ, rfl⟩
          change Quotient.mk' (γ • p) ∈ s
          rw [hq]
          exact hv
        · exact hγ
    · rintro ⟨p, hp, rfl⟩
      exact ⟨Quotient.mk' p, hp, rfl⟩
  rw [he]
  exact isClosedMap_snd_of_compactSpace _ (hs.preimage continuous_quot_mk)

private theorem forget_fiber_finite (i : Fin (H.atlas U).componentCount)
    (v : KPCuspSiegel.OrbitQuotient F (Component F ζ hζ U R P H i)) :
    (forgetPhase F ζ hζ U R P H i ⁻¹' {v}).Finite := by
  induction v using Quotient.inductionOn with
  | h x =>
    letI := MulAction.orbitRel (Component F ζ hζ U R P H i)
      (PhaseSheets F ζ hζ U × SymmetricSpace F)
    apply (Set.finite_range (fun m : PhaseSheets F ζ hζ U =>
      (Quotient.mk' (m,x) : PhaseComponent F ζ hζ U R P H i))).subset
    intro w hw
    induction w using Quotient.inductionOn with
    | h p =>
      obtain ⟨γ, hγ⟩ := Quotient.exact (Set.mem_singleton_iff.mp hw).symm
      refine ⟨(γ • p).1, ?_⟩
      have hpair : ((γ • p).1,x) = γ • p := Prod.ext rfl hγ.symm
      change Quotient.mk' ((γ • p).1,x) = Quotient.mk' p
      rw [hpair]
      exact Quotient.sound ⟨γ,rfl⟩

 def globalForget : PhaseModel F ζ hζ U R P H → KPFiniteCuspAtlas.rawXU F ζ hζ U :=
  fun v => (H.atlas U).components ⟨v.1, forgetPhase F ζ hζ U R P H v.1 v.2⟩

 theorem globalForget_proper : IsProperMap (globalForget F ζ hζ U R P H) := by
  let f : PhaseModel F ζ hζ U R P H →
      (Σ i : Fin (H.atlas U).componentCount,
        KPCuspSiegel.OrbitQuotient F (Component F ζ hζ U R P H i)) :=
    fun v => ⟨v.1, forgetPhase F ζ hζ U R P H v.1 v.2⟩
  have hfc : Continuous f := by
    apply continuous_sigma
    intro i
    exact continuous_sigmaMk.comp (forget_continuous F ζ hζ U R P H i)
  have hfcl : IsClosedMap f := by
    intro s hs
    rw [isClosed_sigma_iff]
    intro i
    have he : Sigma.mk i ⁻¹' (f '' s) =
        forgetPhase F ζ hζ U R P H i '' (Sigma.mk i ⁻¹' s) := by
      ext v
      constructor
      · rintro ⟨⟨j,w⟩, hw, he⟩
        have hij := congrArg Sigma.fst he
        dsimp [f] at hij
        subst j
        exact ⟨w, hw, eq_of_heq (Sigma.mk.inj he).2⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨i,w⟩, hw, rfl⟩
    rw [he]
    exact forget_closed F ζ hζ U R P H i _ (hs.preimage continuous_sigmaMk)
  have hff (v : Σ i : Fin (H.atlas U).componentCount,
      KPCuspSiegel.OrbitQuotient F (Component F ζ hζ U R P H i)) :
      (f ⁻¹' {v}).Finite := by
    obtain ⟨i,v⟩ := v
    apply ((forget_fiber_finite F ζ hζ U R P H i v).image (Sigma.mk i)).subset
    rintro ⟨j,w⟩ hw
    have he := Set.mem_singleton_iff.mp hw
    have hij := congrArg Sigma.fst he
    dsimp [f] at hij
    subst j
    exact ⟨w, eq_of_heq (Sigma.mk.inj he).2, rfl⟩
  have hfp : IsProperMap f := isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hfc, hfcl, fun v => (hff v).isCompact⟩
  exact (H.atlas U).components.isProperMap.comp hfp

 def actualHomeomorph : PhaseModel F ζ hζ U R P H ≃ₜ CoveredSpherical F ζ hζ U := by
  have hf : Continuous (globalForward F ζ hζ U R P H) := by
    apply continuous_sigma
    intro i
    exact forward_continuous F ζ hζ U R P H i
  have hp : IsProperMap (globalForward F ζ hζ U R P H) := by
    apply isProperMap_of_comp_of_t2 hf (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U)
    convert globalForget_proper F ζ hζ U R P H using 1
    funext v
    exact forward_forget F ζ hζ U R P H v.1 v.2
  exact (Equiv.ofBijective (globalForward F ζ hζ U R P H)
    ⟨global_injective F ζ hζ U R P H, global_surjective F ζ hζ U R P H⟩).toHomeomorphOfContinuousClosed hf hp.isClosedMap

def componentHomeomorph : PhaseModel F ζ hζ U R P H ≃ₜ CoveredSpherical F ζ hζ U :=
  actualHomeomorph F ζ hζ U R P H

theorem componentHomeomorph_mk (i : Fin (H.atlas U).componentCount)
    (ε : rootsOfUnity 3 F) (x : SymmetricSpace F) :
    componentHomeomorph F ζ hζ U R P H
      ⟨i, Quotient.mk _ (phaseClass F ζ hζ U ε, x)⟩ =
        Quotient.mk (coveredRelation F ζ hζ U)
          (x, KPCuspGenuineMonodromy.central F ζ hζ ε * (H.atlas U).representative i) := by
  exact forward_mk F ζ hζ U R P H i ε x

theorem componentHomeomorph_forget (i : Fin (H.atlas U).componentCount)
    (v : PhaseComponent F ζ hζ U R P H i) :
    q F ζ hζ U (componentHomeomorph F ζ hζ U R P H ⟨i,v⟩) =
      (H.atlas U).components ⟨i, forgetPhase F ζ hζ U R P H i v⟩ := by
  induction v using Quotient.inductionOn with
  | h p =>
    obtain ⟨m, x⟩ := p
    induction m using Quotient.inductionOn with
    | h ε =>
      change q F ζ hζ U (componentHomeomorph F ζ hζ U R P H
        ⟨i, Quotient.mk _ (phaseClass F ζ hζ U ε, x)⟩) = _
      rw [componentHomeomorph_mk]
      rw [← z_mk, q_z, q_mk]
      rw [(H.atlas U).components_formula]
      rfl

def complexProjectiveEmbedding : KPCuspArithmetic.PGL2 F →*
    KPArithmeticAction.ProjectiveGroup (KPCuspLogShape.dimension F) where
  toFun γ j := Matrix.ProjGenLinGroup.map (KPCusp.complexPlace F j).embedding γ
  map_one' := by funext j; simp
  map_mul' γ δ := by funext j; simp

theorem complexProjectiveEmbedding_smul (γ : KPCuspArithmetic.PGL2 F)
    (x : SymmetricSpace F) :
    complexProjectiveEmbedding F γ • x = γ • x := by
  obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective γ
  funext j
  show Matrix.ProjGenLinGroup.mk
      (Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F j).embedding A) • x j =
    (KPCuspSiegel.action F (Matrix.ProjGenLinGroup.mk A) x) j
  rw [KPCuspSiegel.action_mk, KPCuspSiegel.glAction, KPArch.productAction]
  rfl

private theorem pglmap_inj (f : F →+* ℂ) :
    Function.Injective (Matrix.ProjGenLinGroup.map (n := Fin 2) f) := by
  have hi : Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin 2) f) := by
    intro a b h
    apply Units.ext
    ext i j
    apply f.injective
    exact congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℂ => g i j) h
  apply (Matrix.ProjGenLinGroup.map f).ker_eq_bot_iff.mp
  apply bot_unique
  intro g hg
  obtain ⟨a, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  change Matrix.ProjGenLinGroup.map f (Matrix.ProjGenLinGroup.mk a) = 1 at hg
  rw [Matrix.ProjGenLinGroup.map_mk, Matrix.ProjGenLinGroup.mk_eq_one] at hg
  have ha : a ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) F) := by
    rw [Subgroup.mem_center_iff]
    intro b
    apply hi
    simpa only [map_mul] using
      (Subgroup.mem_center_iff.mp hg (Matrix.GeneralLinearGroup.map f b))
  simpa only [Subgroup.mem_bot, Matrix.ProjGenLinGroup.mk_eq_one] using ha

include ζ hζ in
theorem complexProjectiveEmbedding_injective :
    Function.Injective (complexProjectiveEmbedding F) := by
  have hd : 0 < KPCuspLogShape.dimension F :=
    KPCuspLogShape.dimension_pos F
      (NumberField.nrRealPlaces_eq_zero_iff.mpr
        (primitive12_totallyComplex F ζ hζ))
  intro γ δ h
  exact pglmap_inj F (KPCusp.complexPlace F ⟨0, hd⟩).embedding
    (congrFun h ⟨0, hd⟩)

abbrev ArchComponent (i : Fin (H.atlas U).componentCount) :=
  (Component F ζ hζ U R P H i).map (complexProjectiveEmbedding F)

abbrev OrbifoldChart (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F) :=
  KPArithmeticAction.OrbifoldChart (KPCuspLogShape.dimension F)
    (ArchComponent F ζ hζ U R P H i) x

private theorem archproper (i : Fin (H.atlas U).componentCount) :
    ProperlyDiscontinuousSMul (ArchComponent F ζ hζ U R P H i) (SymmetricSpace F) := by
  letI : ProperlyDiscontinuousSMul (Component F ζ hζ U R P H i) (SymmetricSpace F) :=
    KPFiniteAdelicCuspEnds.FundamentalDomainGeometry.arithmeticStabilizer_properlyDiscontinuous_of_compact
      F H.totallyComplex _ (KPCuspGenuineMonodromy.finiteBase_level_compact F ζ hζ U) _
  let e := (Component F ζ hζ U R P H i).equivMapOfInjective
    (complexProjectiveEmbedding F) (complexProjectiveEmbedding_injective F ζ hζ)
  constructor
  intro K L hK hL
  have hs := ProperlyDiscontinuousSMul.finite_disjoint_inter_image
    (Γ := Component F ζ hζ U R P H i) hK hL
  apply (hs.image e).subset
  intro γ hγ
  refine ⟨e.symm γ, ?_, e.apply_symm_apply γ⟩
  have he : complexProjectiveEmbedding F (e.symm γ).val = γ.val :=
    congrArg Subtype.val (e.apply_symm_apply γ)
  have ha : (fun y : SymmetricSpace F => (e.symm γ : KPCuspArithmetic.PGL2 F) • y) =
      fun y => γ • y := by
    funext y
    rw [← complexProjectiveEmbedding_smul, he]
    rfl
  change ((fun y => (e.symm γ : KPCuspArithmetic.PGL2 F) • y) '' K ∩ L).Nonempty
  rw [ha]
  exact hγ
private theorem chart_from_proper (d : ℕ) (Γ : Subgroup (KPArithmeticAction.ProjectiveGroup d))
    [ProperlyDiscontinuousSMul Γ (KPArch.Space d)] (z : KPArch.Space d) :
    Nonempty (KPArithmeticAction.OrbifoldChart d Γ z) := by
  letI : Finite (MulAction.stabilizer Γ z) := ProperlyDiscontinuousSMul.finite_stabilizer z
  let H := MulAction.stabilizer Γ z
  letI : ContinuousConstSMul Γ (KPArch.Space (d)) :=
    ⟨fun g => continuous_const_smul (Γ := KPArithmeticAction.ProjectiveGroup (d)) g.val⟩
  letI : ContinuousConstSMul H (KPArch.Space (d)) :=
    ⟨fun h => continuous_const_smul (Γ := Γ) h.val⟩
  obtain ⟨W, hW, hsep⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self Γ z
  obtain ⟨V, hVW, hVo, hzV⟩ := mem_nhds_iff.1 hW
  let U : Set (KPArch.Space (d)) := ⋂ h : H, (fun w => h • w) ⁻¹' V
  have hUo : IsOpen U := isOpen_iInter_of_finite (fun h => hVo.preimage (continuous_const_smul h))
  have hzU : z ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_preimage]
    intro h
    change h.val • z ∈ V
    rw [MulAction.mem_stabilizer_iff.1 h.property]
    exact hzV
  have hUV : U ⊆ V := by
    intro w hw
    simpa using Set.mem_iInter.1 hw (1 : H)
  have hUi (h : H) : (fun w : KPArch.Space (d) => h • w) '' U = U := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      apply Set.mem_iInter.2
      intro k
      simpa only [Set.mem_preimage, mul_smul] using Set.mem_iInter.1 hv (k * h)
    · intro hw
      refine ⟨h⁻¹ • w, ?_, by simp⟩
      apply Set.mem_iInter.2
      intro k
      simpa only [Set.mem_preimage, mul_smul] using Set.mem_iInter.1 hw (k * h⁻¹)
  have hUs (g : Γ) (hg : ((fun w => g • w) '' U ∩ U).Nonempty) : g ∈ H := by
    apply hsep g
    exact hg.mono (Set.inter_subset_inter (Set.image_mono (hUV.trans hVW)) (hUV.trans hVW))
  let q := KPArithmeticAction.orbitProjection (d) Γ
  have hqo : IsOpenMap q := isOpenMap_quotient_mk'_mul
  let f : U → q '' U := fun w => ⟨q w.val, Set.mem_image_of_mem _ w.property⟩
  have hfo : IsOpenMap f := (hqo.comp hUo.isOpenMap_subtype_val).subtype_mk _
  have hfc : Continuous f := (continuous_quot_mk.comp continuous_subtype_val).subtype_mk _
  have hfs : Function.Surjective f := by
    rintro ⟨y, w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, rfl⟩
  have hker : KPArithmeticAction.localOrbitRel (d) Γ z U = Setoid.ker f := by
    ext v w
    change (∃ h : H, h • w.val = v.val) ↔ f v = f w
    constructor
    · rintro ⟨h, hh⟩
      apply Subtype.ext
      exact Quotient.sound ⟨h.val, hh⟩
    · intro he
      have he' : q v.val = q w.val := congrArg Subtype.val he
      obtain ⟨g, hg⟩ := Quotient.exact he'
      have gm : g ∈ H := hUs g ⟨v.val, ⟨w.val, w.property, hg⟩, v.property⟩
      exact ⟨⟨g, gm⟩, hg⟩
  let e : Quotient (KPArithmeticAction.localOrbitRel (d) Γ z U) ≃ₜ q '' U :=
    (Homeomorph.Quotient.congrRight (fun v w => by rw [hker])).trans
      (Topology.IsQuotientMap.homeomorph (f := ⟨f, hfc⟩) (hfo.isQuotientMap hfc hfs))
  refine ⟨⟨U, hUo, hzU, inferInstance, hUi, hUs, hqo _ hUo, e, ?_⟩⟩
  intro w
  rfl

theorem orbifoldChart_exists (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F) :
    Nonempty (OrbifoldChart F ζ hζ U R P H i x) := by
  letI := archproper F ζ hζ U R P H i
  exact chart_from_proper (KPCuspLogShape.dimension F)
    (ArchComponent F ζ hζ U R P H i) x

def baseChartImage (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
  (fun v => (H.atlas U).components ⟨i,v⟩) ''
    (KPCuspSiegel.projection F (Component F ζ hζ U R P H i) '' O.neighborhood)

instance instMulActionChartProduct (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) :
    MulAction (MulAction.stabilizer (Component F ζ hζ U R P H i) x)
      (PhaseSheets F ζ hζ U × O.neighborhood) where
  smul σ p :=
    (p.1 * phaseClass F ζ hζ U (((H.atlas U).line i).rho σ.val)⁻¹,
      ⟨(σ.val : KPCuspArithmetic.PGL2 F) • p.2.val, by
        let τ : MulAction.stabilizer (ArchComponent F ζ hζ U R P H i) x :=
          ⟨⟨complexProjectiveEmbedding F σ.val.val,
            ⟨σ.val.val, σ.val.property, rfl⟩⟩, by
            change complexProjectiveEmbedding F σ.val.val • x = x
            rw [complexProjectiveEmbedding_smul]
            exact σ.property⟩
        have he := O.invariant τ
        change (fun y : SymmetricSpace F => complexProjectiveEmbedding F σ.val.val • y) ''
          O.neighborhood = O.neighborhood at he
        have hy : complexProjectiveEmbedding F σ.val.val • p.2.val ∈
            (fun y : SymmetricSpace F => complexProjectiveEmbedding F σ.val.val • y) ''
              O.neighborhood :=
          Set.mem_image_of_mem _ p.2.property
        rw [he] at hy
        simpa only [complexProjectiveEmbedding_smul] using hy⟩)
  one_smul := by
    intro p
    apply Prod.ext
    · change p.1 * phaseClass F ζ hζ U (((H.atlas U).line i).rho 1)⁻¹ = p.1
      simp
    · apply Subtype.ext
      exact one_smul (KPCuspArithmetic.PGL2 F) p.2.val
  mul_smul := by
    intro σ τ p
    apply Prod.ext
    · change p.1 * phaseClass F ζ hζ U (((H.atlas U).line i).rho (σ.val * τ.val))⁻¹ =
        (p.1 * phaseClass F ζ hζ U (((H.atlas U).line i).rho τ.val)⁻¹) *
          phaseClass F ζ hζ U (((H.atlas U).line i).rho σ.val)⁻¹
      simp only [map_mul, mul_inv_rev, mul_assoc]
    · apply Subtype.ext
      exact mul_smul (σ.val : KPCuspArithmetic.PGL2 F)
        (τ.val : KPCuspArithmetic.PGL2 F) p.2.val

theorem chartProduct_smul (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x)
    (σ : MulAction.stabilizer (Component F ζ hζ U R P H i) x)
    (m : PhaseSheets F ζ hζ U) (y : O.neighborhood) :
    ((σ • (m,y)).1, ((σ • (m,y)).2 : SymmetricSpace F)) =
      (m * phaseClass F ζ hζ U (((H.atlas U).line i).rho σ.val)⁻¹,
        (σ.val : KPCuspArithmetic.PGL2 F) • (y : SymmetricSpace F)) := rfl

theorem chart_stabilizer_finite (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) :
    Finite (MulAction.stabilizer (Component F ζ hζ U R P H i) x) := by
  letI := O.finite_stabilizer
  let f : MulAction.stabilizer (Component F ζ hζ U R P H i) x →
      MulAction.stabilizer (ArchComponent F ζ hζ U R P H i) x := fun σ =>
    ⟨⟨complexProjectiveEmbedding F σ.val.val,
      ⟨σ.val.val, σ.val.property, rfl⟩⟩, by
      change complexProjectiveEmbedding F σ.val.val • x = x
      rw [complexProjectiveEmbedding_smul]
      exact σ.property⟩
  apply Finite.of_injective f
  intro a b hab
  apply Subtype.ext
  apply Subtype.ext
  apply complexProjectiveEmbedding_injective F ζ hζ
  exact congrArg (fun σ : MulAction.stabilizer (ArchComponent F ζ hζ U R P H i) x =>
    σ.val.val) hab

abbrev CoveredChartDomain (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) :=
  Quotient (MulAction.orbitRel (MulAction.stabilizer (Component F ζ hζ U R P H i) x)
    (PhaseSheets F ζ hζ U × O.neighborhood))

 def localMap (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) : PhaseSheets F ζ hζ U × O.neighborhood →
    (q F ζ hζ U ⁻¹' baseChartImage F ζ hζ U R P H i x O) := fun p =>
  ⟨componentHomeomorph F ζ hζ U R P H ⟨i, Quotient.mk _ (p.1,p.2.val)⟩, by
    change q F ζ hζ U _ ∈ baseChartImage F ζ hζ U R P H i x O
    rw [componentHomeomorph_forget]
    exact ⟨KPCuspSiegel.projection F (Component F ζ hζ U R P H i) p.2.val,
      ⟨p.2.val,p.2.property,rfl⟩,rfl⟩⟩

 theorem localMap_cont (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) : Continuous (localMap F ζ hζ U R P H i x O) := by
  apply Continuous.subtype_mk
  apply (componentHomeomorph F ζ hζ U R P H).continuous.comp
  apply continuous_sigmaMk.comp
  exact continuous_quot_mk.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

 theorem localMap_surj (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) : Function.Surjective (localMap F ζ hζ U R P H i x O) := by
  rintro ⟨w,hw⟩
  obtain ⟨⟨j,v⟩,rfl⟩ := (componentHomeomorph F ζ hζ U R P H).surjective w
  rw [Set.mem_preimage, componentHomeomorph_forget] at hw
  obtain ⟨v',⟨y,hy,rfl⟩,he⟩ := hw
  have he' := (H.atlas U).components.injective he
  have hij := congrArg Sigma.fst he'
  dsimp at hij
  subst j
  have hv : KPCuspSiegel.projection F (Component F ζ hζ U R P H i) y =
      forgetPhase F ζ hζ U R P H i v := eq_of_heq (Sigma.mk.inj he').2
  induction v using Quotient.inductionOn with
  | h p =>
    obtain ⟨γ,hγ⟩ := Quotient.exact hv
    refine ⟨((γ • p).1,⟨y,hy⟩), ?_⟩
    apply Subtype.ext
    apply congrArg (componentHomeomorph F ζ hζ U R P H)
    congr 1
    change Quotient.mk _ ((γ • p).1,y) = Quotient.mk _ p
    have hp : ((γ • p).1,y) = γ • p := Prod.ext rfl hγ.symm
    rw [hp]
    exact Quotient.sound ⟨γ,rfl⟩

 theorem localMap_ker (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) : MulAction.orbitRel
      (MulAction.stabilizer (Component F ζ hζ U R P H i) x)
      (PhaseSheets F ζ hζ U × O.neighborhood) =
    Setoid.ker (localMap F ζ hζ U R P H i x O) := by
  ext p r
  constructor
  · intro h
    obtain ⟨σ,hσ⟩ := h
    apply Subtype.ext
    apply congrArg (componentHomeomorph F ζ hζ U R P H)
    congr 1
    apply Quotient.sound
    refine ⟨σ.val, ?_⟩
    exact congrArg (fun p : PhaseSheets F ζ hζ U × O.neighborhood => (p.1,p.2.val)) hσ
  · intro h
    have he := (componentHomeomorph F ζ hζ U R P H).injective (congrArg Subtype.val h)
    have he' : (Quotient.mk _ (p.1,p.2.val) : PhaseComponent F ζ hζ U R P H i) =
        Quotient.mk _ (r.1,r.2.val) := by
      exact eq_of_heq (Sigma.mk.inj he).2
    obtain ⟨γ,hγ⟩ := Quotient.exact he'
    let γa : ArchComponent F ζ hζ U R P H i :=
      ⟨complexProjectiveEmbedding F γ.val,⟨γ.val,γ.property,rfl⟩⟩
    have hγx : γa ∈ MulAction.stabilizer (ArchComponent F ζ hζ U R P H i) x := by
      apply O.separated γa
      refine ⟨p.2.val,⟨r.2.val,r.2.property,?_⟩,p.2.property⟩
      change complexProjectiveEmbedding F γ.val • r.2.val = p.2.val
      rw [complexProjectiveEmbedding_smul]
      exact congrArg Prod.snd hγ
    have hfix : γ ∈ MulAction.stabilizer (Component F ζ hζ U R P H i) x := by
      change γ.val • x = x
      change complexProjectiveEmbedding F γ.val • x = x at hγx
      rwa [complexProjectiveEmbedding_smul] at hγx
    refine ⟨⟨γ,hfix⟩, ?_⟩
    apply Prod.ext
    · change r.1 * phaseClass F ζ hζ U (((H.atlas U).line i).rho γ)⁻¹ = p.1
      exact congrArg Prod.fst hγ
    · apply Subtype.ext
      exact congrArg Prod.snd hγ
 theorem localMap_open (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) : IsOpenMap (localMap F ζ hζ U R P H i x O) := by
  letI : ContinuousConstSMul (Component F ζ hζ U R P H i)
      (PhaseSheets F ζ hζ U × SymmetricSpace F) := ⟨fun γ => by
    change Continuous (fun p : PhaseSheets F ζ hζ U × SymmetricSpace F =>
      (p.1 * phaseClass F ζ hζ U (((H.atlas U).line i).rho γ)⁻¹, γ.val • p.2))
    apply Continuous.prodMk
    · exact (continuous_of_discreteTopology : Continuous (fun m : PhaseSheets F ζ hζ U =>
        m * phaseClass F ζ hζ U (((H.atlas U).line i).rho γ)⁻¹)).comp continuous_fst
    · have hc : Continuous (fun y : SymmetricSpace F =>
          complexProjectiveEmbedding F γ.val • y) := continuous_const_smul _
      simpa only [Function.comp_def, complexProjectiveEmbedding_smul] using hc.comp continuous_snd⟩
  have he : IsOpenMap (fun p : PhaseSheets F ζ hζ U × O.neighborhood =>
      (p.1, p.2.val) : PhaseSheets F ζ hζ U × O.neighborhood →
        PhaseSheets F ζ hζ U × SymmetricSpace F) :=
    IsOpenMap.id.prodMap O.isOpen.isOpenMap_subtype_val
  have hq : IsOpenMap (fun p : PhaseSheets F ζ hζ U × O.neighborhood =>
      (Quotient.mk _ (p.1,p.2.val) : PhaseComponent F ζ hζ U R P H i)) :=
    isOpenMap_quotient_mk'_mul.comp he
  exact ((componentHomeomorph F ζ hζ U R P H).isOpenMap.comp
    (isOpenMap_sigmaMk.comp hq)).subtype_mk _

 def actualChart (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) : CoveredChartDomain F ζ hζ U R P H i x O ≃ₜ
    (q F ζ hζ U ⁻¹' baseChartImage F ζ hζ U R P H i x O) :=
  (Homeomorph.Quotient.congrRight (fun p r => by
    rw [localMap_ker F ζ hζ U R P H i x O])).trans
    (Topology.IsQuotientMap.homeomorph
      (f := ⟨localMap F ζ hζ U R P H i x O, localMap_cont F ζ hζ U R P H i x O⟩)
      ((localMap_open F ζ hζ U R P H i x O).isQuotientMap
        (localMap_cont F ζ hζ U R P H i x O) (localMap_surj F ζ hζ U R P H i x O)))

private theorem actualChart_mk (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (ε : rootsOfUnity 3 F) (y : O.neighborhood) :
    (actualChart F ζ hζ U R P H i x O (Quotient.mk _ (phaseClass F ζ hζ U ε,y))).val =
      Quotient.mk (coveredRelation F ζ hζ U)
        (y.val,KPCuspGenuineMonodromy.central F ζ hζ ε * (H.atlas U).representative i) := by
  exact componentHomeomorph_mk F ζ hζ U R P H i ε y.val

def coveredChart (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) :
    CoveredChartDomain F ζ hζ U R P H i x O ≃ₜ
      (q F ζ hζ U ⁻¹' baseChartImage F ζ hζ U R P H i x O) :=
  actualChart F ζ hζ U R P H i x O

theorem coveredChart_mk (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (ε : rootsOfUnity 3 F) (y : O.neighborhood) :
    (coveredChart F ζ hζ U R P H i x O
      (Quotient.mk _ (phaseClass F ζ hζ U ε, y))).val =
        Quotient.mk (coveredRelation F ζ hζ U)
          (y.val, KPCuspGenuineMonodromy.central F ζ hζ ε * (H.atlas U).representative i) := by
  exact actualChart_mk F ζ hζ U R P H i x O ε y

theorem baseChartImage_isOpen (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) :
    IsOpen (baseChartImage F ζ hζ U R P H i x O) := by
  letI : ContinuousConstSMul (Component F ζ hζ U R P H i) (SymmetricSpace F) :=
    ⟨fun γ => by
      change Continuous (fun y : SymmetricSpace F => γ.val • y)
      have h : Continuous (fun y : SymmetricSpace F =>
          complexProjectiveEmbedding F γ.val • y) := continuous_const_smul
        (Γ := KPArithmeticAction.ProjectiveGroup (KPCuspLogShape.dimension F))
        (complexProjectiveEmbedding F γ.val)
      simpa only [complexProjectiveEmbedding_smul] using h⟩
  have ho : IsOpen (KPCuspSiegel.projection F (Component F ζ hζ U R P H i) ''
      O.neighborhood) := isOpenMap_quotient_mk'_mul _ O.isOpen
  change IsOpen ((fun v => (H.atlas U).components (Sigma.mk i v)) '' _)
  rw [← Set.image_image]
  exact (H.atlas U).components.isOpenMap _ (isOpenMap_sigmaMk _ ho)

end DedekindZetaZeroFree.KPContSectorPhaseComponentCharts

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.InverseUniformizerQuadraticIntegral
section







open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.ExteriorGauss
noncomputable section
variable {F : Type} [Field F] [NumberField F]

private theorem two_norm (v : HeightOneSpectrum (𝓞 F)) (hgood : ¬ (ResidueTrace.rationalPrimeBelow v).val ∣ 6) :
    ‖(2 : v.adicCompletion F)‖ = 1 := by
  have hnot : (2 : 𝓞 F) ∉ v.asIdeal := by
    intro h
    have hz : (2 : 𝓞 F ⧸ v.asIdeal) = 0 := by
      simpa only [map_ofNat] using (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    have hd : (ResidueTrace.rationalPrimeBelow v).val ∣ 2 :=
      (ringChar.spec (𝓞 F ⧸ v.asIdeal) 2).mp hz
    exact hgood (hd.trans (by norm_num))
  simpa only [map_ofNat] using
    (FinitePlace.norm_eq_one_iff_notMem F v (2 : 𝓞 F)).mpr hnot
private theorem cutoff_set (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ)
    (ha : Valued.v (a : v.adicCompletion F) = WithZero.exp (-1 : ℤ))
    (n : ℕ) :
    (finiteCompletionBall F v (-(n:ℤ)) : Set (v.adicCompletion F)) =
      {x : v.adicCompletion F | ‖x‖ ≤ (Ideal.absNorm v.asIdeal : ℝ)^n} := by
  have han : ‖(a : v.adicCompletion F)‖ = (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
    rw [FinitePlace.norm_def, ha, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    simp
  ext x
  have hv : Valued.v ((a : v.adicCompletion F)^(-(n:ℤ))) = WithZero.exp (n:ℤ) := by
    rw [map_zpow₀, ha, ← WithZero.exp_zsmul]
    congr 1
    simp
  have hn : ‖(a : v.adicCompletion F)^(-(n:ℤ))‖ = (Ideal.absNorm v.asIdeal : ℝ)^n := by
    simp [norm_zpow, han]
  rw [SetLike.mem_coe, mem_finiteCompletionBall, neg_neg, ← hv,
    ← Valued.toNormedField.norm_le_iff, hn]
  rfl

set_option maxHeartbeats 800000 in
private theorem restrict_integral (v : HeightOneSpectrum (𝓞 F))
    (hgood : ¬ (ResidueTrace.rationalPrimeBelow v).val ∣ 6)
    (hzero : ResidueTrace.IsSelfDual v)
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (a : (v.adicCompletion F)ˣ)
    (ha : Valued.v (a : v.adicCompletion F) = WithZero.exp (-1 : ℤ))
    (n : ℕ) :
    (∫ x in (finiteCompletionBall F v (-(n:ℤ)) : Set (v.adicCompletion F)),
      (ResidueTrace.localTraceCharacter v ((a⁻¹ : (v.adicCompletion F)ˣ) * x ^ 2) : ℂ) ∂μ) =
    ∫ x in (v.adicCompletionIntegers F : Set (v.adicCompletion F)),
      (ResidueTrace.localTraceCharacter v ((a⁻¹ : (v.adicCompletion F)ˣ) * x ^ 2) : ℂ) ∂μ := by
  let K := v.adicCompletion F
  let O := (v.adicCompletionIntegers F).toSubring.toAddSubgroup
  let H := finiteCompletionBall F v 1
  let U := finiteCompletionBall F v (-(n:ℤ))
  let f : K → ℂ := fun x =>
    (ResidueTrace.localTraceCharacter v ((a⁻¹ : (v.adicCompletion F)ˣ) * x ^ 2) : ℂ)
  have hHO : H ≤ O := by
    change _ ≤ (v.adicCompletionIntegers F).toSubring.toAddSubgroup
    rw [← finiteCompletionBall_zero F v]
    exact (finiteCompletionBall_le_iff F v 0 1).mpr (by omega)
  have hOU : O ≤ U := by
    change (v.adicCompletionIntegers F).toSubring.toAddSubgroup ≤ _
    rw [← finiteCompletionBall_zero F v]
    exact (finiteCompletionBall_le_iff F v (-(n:ℤ)) 0).mpr (by omega)
  have hHU : H ≤ U := hHO.trans hOU
  have hOc : IsCompact (O : Set K) := by
    simpa only [finiteCompletionBall_zero, O] using isCompact_finiteCompletionBall F v 0
  have hUc : IsCompact (U : Set K) := isCompact_finiteCompletionBall F v _
  have hf : Continuous f := (continuous_subtype_val.comp
    (ResidueTrace.continuous_localTraceCharacter v)).comp (by fun_prop)
  have htriv (t : K) (ht : t ∈ O) : ResidueTrace.localTraceCharacter v t = 1 := by
    simpa using (hzero t).mpr ht (1 : v.adicCompletionIntegers F)
  have hq (h : K) (hh : h ∈ H) :
      ResidueTrace.localTraceCharacter v ((a⁻¹ : (v.adicCompletion F)ˣ) * h ^ 2) = 1 := by
    apply htriv
    have hhh : h ∈ (fun o : K => (a : K)^ (1:ℤ) * o) '' (v.adicCompletionIntegers F : Set K) := by
      change h ∈ (finiteCompletionBall F v 1 : Set K) at hh
      rw [finiteCompletionBall_eq_uniformizer_image F v (a : K) ha 1] at hh
      exact hh
    obtain ⟨o, ho, rfl⟩ := hhh
    have he : (a⁻¹ : (v.adicCompletion F)ˣ) * ((a : K)^ (1:ℤ) * o)^2 =
        (a : K) * o^2 := by
      simp only [zpow_one, Units.val_inv_eq_inv_val]
      field_simp
      <;> ring
    rw [he]
    apply (v.adicCompletionIntegers F).toSubring.mul_mem _ ((v.adicCompletionIntegers F).toSubring.pow_mem ho 2)
    change Valued.v (a : K) ≤ 1
    rw [ha]
    exact le_of_lt (by simpa using (show (-1:ℤ) < 0 by omega))
  let Q := U ⧸ H.comap U.subtype
  letI : CompactSpace U := isCompact_iff_compactSpace.mp hUc
  letI : Finite Q := AddSubgroup.quotient_finite_of_isOpen _
    ((isOpen_finiteCompletionBall F v 1).preimage continuous_subtype_val)
  letI : Fintype Q := Fintype.ofFinite Q
  let r : Q → U := Quotient.out
  let C : Q → Set K := fun i => {x | x - r i ∈ H}
  have hr (i : Q) : QuotientAddGroup.mk (r i) = i := Quotient.out_eq _
  have hdis : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    have hs : (r i : K) - r j ∈ H := by
      convert H.sub_mem hj hi using 1 <;> abel
    have he : (QuotientAddGroup.mk (r i) : Q) = QuotientAddGroup.mk (r j) :=
      QuotientAddGroup.eq_iff_sub_mem.mpr hs
    rw [hr, hr] at he
    exact hij he
  have hunion : (U : Set K) = ⋃ i, C i := by
    ext x
    constructor
    · intro hx
      let y : U := ⟨x, hx⟩
      let i : Q := QuotientAddGroup.mk y
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      have he : (QuotientAddGroup.mk y : Q) = QuotientAddGroup.mk (r i) := (hr i).symm
      exact QuotientAddGroup.eq_iff_sub_mem.mp he
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      simpa only [sub_add_cancel, SetLike.mem_coe] using U.add_mem (hHU hi) (r i).property
  have hCc (i : Q) : IsCompact (C i) := isCompact_finiteCompletionBall_coset F v (r i) 1
  have hrestrict (i : Q) : (∫ x in C i, f x ∂μ) = ∫ x in C i ∩ (O : Set K), f x ∂μ := by
    by_cases hi : (r i : K) ∈ O
    · have hsub : C i ⊆ (O : Set K) := by
        intro x hx
        simpa only [sub_add_cancel, SetLike.mem_coe] using O.add_mem (hHO hx) hi
      rw [Set.inter_eq_left.mpr hsub]
    · have hempty : C i ∩ (O : Set K) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx, hxO⟩
        apply hi
        convert O.sub_mem hxO (hHO hx) using 1 <;> abel
      rw [hempty, setIntegral_empty]
      have hz : (2 : K) * (r i : K) ∉ O := by
        intro hz
        apply hi
        apply mem_adicCompletionIntegers_of_norm_le_one v
        simpa [norm_mul, two_norm v hgood] using norm_le_one_of_mem_adicCompletionIntegers v hz
      obtain ⟨o, ho⟩ : ∃ o : v.adicCompletionIntegers F,
          ResidueTrace.localTraceCharacter v ((2 : K) * (r i : K) * (o : K)) ≠ 1 := by
        simpa only [not_forall] using mt (hzero ((2:K) * (r i : K))).mp hz
      let h : K := (a : K) * (o : K)
      have hh : h ∈ H := by
        change h ∈ (finiteCompletionBall F v 1 : Set K)
        rw [finiteCompletionBall_eq_uniformizer_image F v (a : K) ha 1]
        exact ⟨o, o.property, by simp [h]⟩
      have hmem (x : K) : h + x ∈ C i ↔ x ∈ C i := by
        constructor
        · intro hx
          change h + x - (r i : K) ∈ H at hx
          change x - (r i : K) ∈ H
          convert H.sub_mem hx hh using 1 <;> abel
        · intro hx
          change x - (r i : K) ∈ H at hx
          change h + x - (r i : K) ∈ H
          convert H.add_mem hh hx using 1 <;> abel
      let c : ℂ := (ResidueTrace.localTraceCharacter v ((2:K) * (r i : K) * (o : K)) : ℂ)
      have hc : c ≠ 1 := fun he => ho (Circle.coe_eq_one.mp he)
      have hphase (x : K) (hx : x ∈ C i) : f (h + x) = c * f x := by
        have hexp : (a⁻¹ : (v.adicCompletion F)ˣ) * (h + x)^2 =
            (a⁻¹ : (v.adicCompletion F)ˣ) * h^2 +
            (a⁻¹ : (v.adicCompletion F)ˣ) * x^2 + (2:K) * x * (o : K) := by
          dsimp [h]
          simp only [Units.val_inv_eq_inv_val]
          field_simp
          <;> ring
        have ht : ResidueTrace.localTraceCharacter v ((2:K) * (x - r i) * (o:K)) = 1 := by
          apply htriv
          exact (v.adicCompletionIntegers F).toSubring.mul_mem
            ((v.adicCompletionIntegers F).toSubring.mul_mem (show (2:K) ∈ (v.adicCompletionIntegers F).toSubring from by simpa only [one_add_one_eq_two] using (v.adicCompletionIntegers F).toSubring.add_mem (v.adicCompletionIntegers F).toSubring.one_mem (v.adicCompletionIntegers F).toSubring.one_mem) (hHO hx)) o.property
        have helin : (2:K) * x * (o:K) = (2:K) * (r i : K) * (o:K) +
            (2:K) * (x - r i) * (o:K) := by ring
        change (ResidueTrace.localTraceCharacter v ((a⁻¹ : (v.adicCompletion F)ˣ) * (h+x)^2) : ℂ) = _
        rw [hexp, helin]
        simp only [AddChar.map_add_eq_mul, hq h hh, ht, mul_one, one_mul, Circle.coe_mul]
        exact mul_comm _ _
      have htranslate : (fun x : K => (C i).indicator f (h + x)) =
          (fun x : K => c * (C i).indicator f x) := by
        funext x
        by_cases hx : x ∈ C i
        · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem ((hmem x).mpr hx)]
          exact hphase x hx
        · simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hmem x).mp hx), mul_zero]
      have heq := integral_add_left_eq_self (μ := μ) ((C i).indicator f) h
      rw [htranslate, integral_const_mul, integral_indicator (hCc i).measurableSet] at heq
      by_contra hI
      exact hc ((mul_eq_right₀ hI).mp heq)
  have hUL : (U : Set K) ∩ O = O := Set.inter_eq_right.mpr hOU
  change (∫ x in (U : Set K), f x ∂μ) = ∫ x in (O : Set K), f x ∂μ
  rw [hunion, integral_iUnion_fintype (fun i => (hCc i).measurableSet) hdis
    (fun i => hf.continuousOn.integrableOn_compact (hCc i))]
  rw [show (∑ i, ∫ x in C i, f x ∂μ) = ∑ i, ∫ x in C i ∩ (O : Set K), f x ∂μ from Finset.sum_congr rfl (fun i _ => hrestrict i)]
  rw [← integral_iUnion_fintype
    (fun i => (hCc i).measurableSet.inter hOc.measurableSet)
    (fun i j hij => (hdis hij).mono Set.inter_subset_left Set.inter_subset_left)
    (fun i => hf.continuousOn.integrableOn_compact ((hCc i).inter hOc))]
  rw [← Set.iUnion_inter, ← hunion, hUL]

theorem inverse_uniformizer_cutoff_eventually
    (v : HeightOneSpectrum (𝓞 F))
    (hgood : ¬ (ResidueTrace.rationalPrimeBelow v).val ∣ 6)
    (hzero : ResidueTrace.IsSelfDual v)
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    (μ : MeasureTheory.Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) = 1)
    (a : (v.adicCompletion F)ˣ)
    (ha : Valued.v (a : v.adicCompletion F) = WithZero.exp (-1 : ℤ)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      rawCutoff v μ a⁻¹ n =
        (Real.sqrt ‖(2 : v.adicCompletion F) * (a⁻¹ : (v.adicCompletion F)ˣ)‖ : ℂ) *
          ∫ x in (v.adicCompletionIntegers F : Set (v.adicCompletion F)),
            (ResidueTrace.localTraceCharacter v
              ((a⁻¹ : (v.adicCompletion F)ˣ) * x ^ 2) : ℂ) ∂μ := by
  apply Filter.Eventually.of_forall
  intro n
  unfold rawCutoff
  rw [← cutoff_set v a ha n, restrict_integral v hgood hzero μ a ha n]

end
end DedekindZetaZeroFree.ExteriorGauss

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.ExteriorQuadraticResidueGaussSums
section








section

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory
open scoped Pointwise WithZero

namespace DedekindZetaZeroFree.ExteriorGauss
noncomputable section
variable {F : Type} [Field F] [NumberField F]

private theorem residue_average
    (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) = 1)
    [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers F))]
    (f : v.adicCompletion F → ℂ)
    (g : IsLocalRing.ResidueField (v.adicCompletionIntegers F) → ℂ)
    (hfg : ∀ x : v.adicCompletionIntegers F,
      f x = g (IsLocalRing.residue (v.adicCompletionIntegers F) x)) :
    (∫ x in (v.adicCompletionIntegers F : Set (v.adicCompletion F)), f x ∂μ) =
      (Ideal.absNorm v.asIdeal : ℂ)⁻¹ * ∑ z, g z := by
  let O := v.adicCompletionIntegers F
  let κ := IsLocalRing.ResidueField O
  let r : κ → O := fun z => (IsLocalRing.residue_surjective (R := O) z).choose
  have hr (z : κ) : IsLocalRing.residue O (r z) = z :=
    (IsLocalRing.residue_surjective (R := O) z).choose_spec
  let U : Set (v.adicCompletion F) := {x | ‖x‖ < 1}
  let b : κ → v.adicCompletion F := fun z => r z
  have hU : MeasurableSet U := (isOpen_lt continuous_norm continuous_const).measurableSet
  have hB : (O : Set (v.adicCompletion F)) = {x | ‖x‖ ≤ 1} := by
    ext x
    exact ⟨norm_le_one_of_mem_adicCompletionIntegers v,
      mem_adicCompletionIntegers_of_norm_le_one v⟩
  have hBfin : μ {x : v.adicCompletion F | ‖x‖ ≤ 1} ≠ ⊤ := by
    rw [← hB, hμ]; simp
  have hUfin : μ U ≠ ⊤ := ne_top_of_le_ne_top hBfin
    (measure_mono (fun x hx => le_of_lt (show ‖x‖ < 1 from hx)))
  have hmax (x : O) : x ∈ IsLocalRing.maximalIdeal O ↔ ‖(x : v.adicCompletion F)‖ < 1 :=
    (Valuation.mem_maximalIdeal_iff (v.adicCompletion F)
      (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)).trans
        Valued.toNormedField.norm_lt_one_iff.symm
  have hcoset (x : v.adicCompletion F) (hx : ‖x‖ ≤ 1) (z : κ) :
      x ∈ b z +ᵥ U ↔ IsLocalRing.residue O
        ⟨x, mem_adicCompletionIntegers_of_norm_le_one v hx⟩ = z := by
    rw [Set.mem_vadd_set]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have hn : ‖x - b z‖ < 1 := by
        change ‖y‖ < 1 at hy
        have heq : x - b z = y := by change b z + y = x at hxy; rw [← hxy]; abel
        simpa only [heq] using hy
      have hm : (⟨x, mem_adicCompletionIntegers_of_norm_le_one v hx⟩ : O) - r z ∈
          IsLocalRing.maximalIdeal O := (hmax _).mpr hn
      have heq := (IsLocalRing.residue_eq_zero_iff _).mpr hm
      rw [map_sub, hr, sub_eq_zero] at heq
      exact heq
    · intro heq
      have hm : (⟨x, mem_adicCompletionIntegers_of_norm_le_one v hx⟩ : O) - r z ∈
          IsLocalRing.maximalIdeal O := by
        apply (IsLocalRing.residue_eq_zero_iff _).mp
        rw [map_sub, heq, hr, sub_self]
      have hn := (hmax ((⟨x, mem_adicCompletionIntegers_of_norm_le_one v hx⟩ : O) - r z)).mp hm
      refine ⟨x - b z, hn, ?_⟩
      change b z + (x - b z) = x
      abel
  have hsub (z : κ) : b z +ᵥ U ⊆ {x : v.adicCompletion F | ‖x‖ ≤ 1} := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Set.mem_vadd_set.mp hx
    change ‖b z + y‖ ≤ 1
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (norm_le_one_of_mem_adicCompletionIntegers v (r z).property) (le_of_lt hy))
  have hcover : {x : v.adicCompletion F | ‖x‖ ≤ 1} = ⋃ z : κ, b z +ᵥ U := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iUnion.mpr ⟨IsLocalRing.residue O
        ⟨x, mem_adicCompletionIntegers_of_norm_le_one v hx⟩, (hcoset x hx _).mpr rfl⟩
    · intro hx
      obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hx
      exact hsub z hz
  have hdisj : Pairwise (fun z w : κ => Disjoint (b z +ᵥ U) (b w +ᵥ U)) := by
    intro z w hzw
    apply Set.disjoint_left.mpr
    intro x hxz hxw
    have hx := hsub z hxz
    exact hzw (((hcoset x hx z).mp hxz).symm.trans ((hcoset x hx w).mp hxw))
  have he (z : κ) : Set.EqOn f (fun _ => g z) (b z +ᵥ U) := by
    intro x hx
    have hxB := hsub z hx
    rw [hfg ⟨x, mem_adicCompletionIntegers_of_norm_le_one v hxB⟩,
      (hcoset x hxB z).mp hx]
  have hfin (z : κ) : μ (b z +ᵥ U) ≠ ⊤ := by simpa only [measure_vadd] using hUfin
  have hint (z : κ) : IntegrableOn f (b z +ᵥ U) μ :=
    (integrableOn_const (hfin z) (C := g z)).congr_fun (he z).symm (hU.const_vadd (b z))
  have hcard : Fintype.card κ = Ideal.absNorm v.asIdeal := by
    let e := (finitePlaceIdealResidueEquivCompletion v).trans
      (IsLocalRing.ResidueField.mapEquiv (finitePlaceCompletionIntegerRingEquiv v))
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr e.toEquiv, Ideal.absNorm_apply]
    rfl
  have hmass : μ.real U = (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
    have hm : μ.real {x : v.adicCompletion F | ‖x‖ ≤ 1} =
        (Fintype.card κ : ℝ) * μ.real U := by
      rw [hcover, measureReal_iUnion_fintype hdisj (fun z => hU.const_vadd (b z)) hfin]
      simp only [Measure.real, measure_vadd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hB, Measure.real, hμ, ENNReal.toReal_one, hcard] at hm
    have hq : (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (lt_trans Nat.zero_lt_one (HeightOneSpectrum.one_lt_absNorm v)))
    apply (mul_left_cancel₀ hq)
    rw [mul_inv_cancel₀ hq]
    exact hm.symm
  rw [hB, hcover, integral_iUnion_fintype (fun z => hU.const_vadd (b z)) hdisj hint]
  simp_rw [setIntegral_congr_fun (hU.const_vadd (b _)) (he _), integral_const]
  simp only [Measure.restrict_apply_univ, Measure.real, measure_vadd]
  change (∑ z, μ.real U • g z) = _
  rw [hmass, ← Finset.smul_sum]
  simp [Complex.real_smul]

theorem integer_quadratic_integral_eq_residue_sum
    (v : HeightOneSpectrum (𝓞 F))
    (hgood : ¬ (ResidueTrace.rationalPrimeBelow v).val ∣ 6)
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    (μ : MeasureTheory.Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) = 1)
    (a : (v.adicCompletion F)ˣ)
    (ha : Valued.v (a : v.adicCompletion F) = WithZero.exp (-1 : ℤ))
    [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers F))]
    (θ : AddChar (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) Circle)
    (hθ : ∀ x : v.adicCompletionIntegers F,
      θ (IsLocalRing.residue (v.adicCompletionIntegers F) x) =
        ResidueTrace.localTraceCharacter v ((x : v.adicCompletion F) / (a : v.adicCompletion F))) :
    (Real.sqrt ‖(2 : v.adicCompletion F) * (a⁻¹ : (v.adicCompletion F)ˣ)‖ : ℂ) *
        (∫ x in (v.adicCompletionIntegers F : Set (v.adicCompletion F)),
          (ResidueTrace.localTraceCharacter v
            ((a⁻¹ : (v.adicCompletion F)ˣ) * x ^ 2) : ℂ) ∂μ) =
      (Real.sqrt (Ideal.absNorm v.asIdeal : ℝ) : ℂ)⁻¹ *
        ∑ x : IsLocalRing.ResidueField (v.adicCompletionIntegers F), (θ (x ^ 2) : ℂ) := by
  have hnot : (2 : 𝓞 F) ∉ v.asIdeal := by
    intro h
    have hz : (2 : 𝓞 F ⧸ v.asIdeal) = 0 := by
      simpa only [map_ofNat] using Ideal.Quotient.eq_zero_iff_mem.mpr h
    have hd : (ResidueTrace.rationalPrimeBelow v).val ∣ 2 :=
      (ringChar.spec (𝓞 F ⧸ v.asIdeal) 2).mp hz
    exact hgood (dvd_trans hd (by decide))
  have htwo : ‖(2 : v.adicCompletion F)‖ = 1 := by
    simpa only [map_ofNat] using (FinitePlace.norm_eq_one_iff_notMem F v (2 : 𝓞 F)).mpr hnot
  have hnorm : ‖(a : v.adicCompletion F)‖ =
      (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
    rw [FinitePlace.norm_def, ha,
      WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero v) (by simp),
      NNReal.coe_zpow]
    simp
  have hnormInv : ‖(2 : v.adicCompletion F) * (a⁻¹ : (v.adicCompletion F)ˣ)‖ =
      (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [norm_mul, htwo, one_mul, Units.val_inv_eq_inv_val, norm_inv, hnorm, inv_inv]
  have havg := residue_average v μ hμ
    (fun x => (ResidueTrace.localTraceCharacter v
      ((a⁻¹ : (v.adicCompletion F)ˣ) * x ^ 2) : ℂ))
    (fun z => (θ (z ^ 2) : ℂ)) (by
      intro x
      have ht := hθ (x ^ 2)
      rw [map_pow] at ht
      rw [ht]
      congr 2
      simp only [Units.val_inv_eq_inv_val, SubmonoidClass.coe_pow, div_eq_mul_inv]
      rw [mul_comm])
  rw [hnormInv, havg, ← mul_assoc]
  congr 1
  have hq : 0 < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast (lt_trans Nat.zero_lt_one (HeightOneSpectrum.one_lt_absNorm v))
  have hs : (Real.sqrt (Ideal.absNorm v.asIdeal : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hq).ne'
  have hsqr : (Real.sqrt (Ideal.absNorm v.asIdeal : ℝ) : ℂ) *
      (Real.sqrt (Ideal.absNorm v.asIdeal : ℝ) : ℂ) = (Ideal.absNorm v.asIdeal : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hq.le
  rw [← hsqr, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

end
end DedekindZetaZeroFree.ExteriorGauss

end

section

open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.SArithmeticData

noncomputable section
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]

abbrev exteriorLocalResidue (v : HeightOneSpectrum (𝓞 F)) :=
  IsLocalRing.ResidueField (v.adicCompletionIntegers F)

theorem exterior_sInteger_integral (A : SArithmeticData F)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F))
    (hIv : I.val = v.asIdeal) (x : A.R) :
    algebraMap F (v.adicCompletion F) (x : F) ∈ v.adicCompletionIntegers F := by
  have hv : v ∉ A.Sf := by
    intro hv
    have hc : A.cS ≤ v.asIdeal := by
      change (∏ w ∈ A.Sf, w.asIdeal) ≤ v.asIdeal
      rw [← Ideal.dvd_iff_le]
      exact Finset.dvd_prod_of_mem (fun w => w.asIdeal) hv
    have ht : (⊤ : Ideal (𝓞 F)) ≤ v.asIdeal := by
      rw [← I.property.2, hIv]
      exact sup_le le_rfl hc
    exact v.isPrime.ne_top (top_le_iff.mp ht)
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  change Valued.v ((WithVal.toVal (v.valuation F) (x : F) : WithVal (v.valuation F)) : v.adicCompletion F) ≤ 1
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact Set.integer_valuation_le_one (A.Sf : Set (HeightOneSpectrum (𝓞 F))) F x
    (by simpa only [Finset.mem_coe] using hv)

def exteriorIntegerMap (A : SArithmeticData F)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F))
    (hIv : I.val = v.asIdeal) : A.R →+* v.adicCompletionIntegers F where
  toFun x := ⟨algebraMap F (v.adicCompletion F) (x : F),
    A.exterior_sInteger_integral I v hIv x⟩
  map_one' := by ext; simp
  map_mul' := by intros; ext; simp
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

 def integralResidueEquiv (v : HeightOneSpectrum (𝓞 F)) :
    (𝓞 F ⧸ v.asIdeal) ≃+* exteriorLocalResidue v :=
  (finitePlaceIdealResidueEquivCompletion v).trans
    (IsLocalRing.ResidueField.mapEquiv (finitePlaceCompletionIntegerRingEquiv v))

private theorem integralResidueEquiv_apply_mk (A : SArithmeticData F) (I : A.Exterior)
    (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal) (x : 𝓞 F) :
    integralResidueEquiv v (Ideal.Quotient.mk v.asIdeal x) =
    IsLocalRing.residue (v.adicCompletionIntegers F)
      (A.exteriorIntegerMap I v hIv (algebraMap (𝓞 F) A.R x)) := by
  rw [integralResidueEquiv, RingEquiv.trans_apply, finitePlaceIdealResidueEquivCompletion_apply_mk,
    IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue]
  congr 1
  apply Subtype.ext
  change finitePlaceCompletionRingEquiv v (algebraMap F _ (x : F)) =
    algebraMap F _ ((algebraMap (𝓞 F) A.R x : A.R) : F)
  simp only [finitePlaceCompletionRingEquiv_toCompletion]
  rfl
 def f (A : SArithmeticData F) (I : A.Exterior)
    (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal) :=
  (IsLocalRing.residue (v.adicCompletionIntegers F)).comp (A.exteriorIntegerMap I v hIv)

private theorem f_surj (A : SArithmeticData F) (I : A.Exterior)
    (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal) : Function.Surjective (f A I v hIv) := by
  intro z
  obtain ⟨z', rfl⟩ := (integralResidueEquiv v).surjective z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z'
  exact ⟨algebraMap (𝓞 F) A.R x, (integralResidueEquiv_apply_mk A I v hIv x).symm⟩

private theorem f_ker (A : SArithmeticData F) (I : A.Exterior)
    (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal) :
    RingHom.ker (f A I v hIv) = A.extendIdeal I := by
  have hn (a : 𝓞 F) : f A I v hIv (algebraMap (𝓞 F) A.R a) = 0 ↔ a ∈ v.asIdeal := by
    rw [show f A I v hIv (algebraMap (𝓞 F) A.R a) = integralResidueEquiv v (Ideal.Quotient.mk v.asIdeal a)
      from (integralResidueEquiv_apply_mk A I v hIv a).symm, map_eq_zero_iff _ (integralResidueEquiv v).injective,
      Ideal.Quotient.eq_zero_iff_mem]
  apply le_antisymm
  · intro x hx
    have hvx : v.valuation F (x : F) ≤ 1 := by
      have := A.exterior_sInteger_integral I v hIv x
      change Valued.v ((WithVal.toVal (v.valuation F) (x : F) : WithVal (v.valuation F)) : v.adicCompletion F) ≤ 1 at this
      rwa [HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at this
    obtain ⟨n, d, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (x : F) hvx
    have hndR : x * algebraMap (𝓞 F) A.R d = algebraMap (𝓞 F) A.R n := by
      apply Subtype.ext
      exact hnd
    have hnmem : n ∈ v.asIdeal := by
      apply (hn n).mp
      rw [← hndR, map_mul]
      change f A I v hIv x = 0 at hx
      rw [hx, zero_mul]
    obtain ⟨y, i, hi, hiy⟩ := (inferInstance : v.asIdeal.IsMaximal).exists_inv d.property
    have hsum : x = algebraMap (𝓞 F) A.R y * algebraMap (𝓞 F) A.R n +
        algebraMap (𝓞 F) A.R i * x := by
      rw [← hndR]
      have he := congrArg (algebraMap (𝓞 F) A.R) hiy
      simp only [map_add, map_mul, map_one] at he
      linear_combination -x * he
    rw [hsum]
    apply (A.extendIdeal I).add_mem
    · apply (A.extendIdeal I).mul_mem_left
      apply Ideal.mem_map_of_mem
      rwa [hIv]
    · apply (A.extendIdeal I).mul_mem_right
      apply Ideal.mem_map_of_mem
      rwa [hIv]
  · change Ideal.map (algebraMap (𝓞 F) A.R) I.val ≤ _
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    exact (hn a).mpr (hIv ▸ ha)

theorem existsUnique_exteriorLocalResidueEquiv (A : SArithmeticData F)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal) :
    ∃! e : (A.R ⧸ A.extendIdeal I) ≃+* exteriorLocalResidue v,
      ∀ x : A.R, e (Ideal.Quotient.mk (A.extendIdeal I) x) =
        IsLocalRing.residue (v.adicCompletionIntegers F)
          (A.exteriorIntegerMap I v hIv x) := by
  let e' := (Ideal.quotEquivOfEq (f_ker A I v hIv).symm).trans
    (RingHom.quotientKerEquivOfSurjective (f_surj A I v hIv))
  have he' (x : A.R) : e' (Ideal.Quotient.mk (A.extendIdeal I) x) = f A I v hIv x := by
    rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      RingHom.quotientKerEquivOfSurjective_apply_mk]
  refine ⟨e', he', ?_⟩
  intro e'' he''
  apply RingEquiv.ext
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact (he'' x).trans (he' x).symm

def exteriorLocalResidueEquiv (A : SArithmeticData F)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal) :
    (A.R ⧸ A.extendIdeal I) ≃+* exteriorLocalResidue v :=
  Classical.choose (A.existsUnique_exteriorLocalResidueEquiv I v hIv)

theorem exteriorLocalResidueEquiv_apply (A : SArithmeticData F)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal)
    (x : A.R) :
    A.exteriorLocalResidueEquiv I v hIv (Ideal.Quotient.mk (A.extendIdeal I) x) =
      IsLocalRing.residue (v.adicCompletionIntegers F)
        (A.exteriorIntegerMap I v hIv x) :=
  (Classical.choose_spec (A.existsUnique_exteriorLocalResidueEquiv I v hIv)).1 x

theorem exteriorLocalResidue_finite (v : HeightOneSpectrum (𝓞 F)) :
    Finite (exteriorLocalResidue v) :=
  Finite.of_equiv (𝓞 F ⧸ v.asIdeal) (integralResidueEquiv v).toEquiv

theorem exteriorLocalResidue_card (v : HeightOneSpectrum (𝓞 F)) :
    Nat.card (exteriorLocalResidue v) = Ideal.absNorm v.asIdeal := by
  rw [← Nat.card_congr (integralResidueEquiv v).toEquiv, Ideal.absNorm_apply]
  rfl

def exteriorTheta (A : SArithmeticData F) (hS : A.ContainsTraceBadPlaces)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal)
    (p : A.R) (hp : A.Generates I p) : AddChar (exteriorLocalResidue v) Circle :=
  (A.residueTraceCharacter hS I p hp)⁻¹ |>.compAddMonoidHom
    (A.exteriorLocalResidueEquiv I v hIv).symm.toAddMonoidHom

theorem exteriorTheta_global_inverse (A : SArithmeticData F)
    (hS : A.ContainsTraceBadPlaces) (I : A.Exterior)
    (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal)
    (p : A.R) (hp : A.Generates I p) (x : A.R ⧸ A.extendIdeal I) :
    A.residueTraceCharacter hS I p hp x =
      (A.exteriorTheta hS I v hIv p hp (A.exteriorLocalResidueEquiv I v hIv x))⁻¹ := by
  simp [exteriorTheta, AddChar.compAddMonoidHom_apply, AddChar.map_neg_eq_inv]

private theorem local_div_integral (A : SArithmeticData F) (I : A.Exterior)
 (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal)
 (p : A.R) (hp : A.Generates I p) (a : Fˣ) (hap : (a : F) = (p : F))
 (d : v.adicCompletionIntegers F)
 (hd : IsLocalRing.residue (v.adicCompletionIntegers F) d = 0) :
 (d : v.adicCompletion F) / algebraMap F (v.adicCompletion F) (a : F) ∈
   v.adicCompletionIntegers F := by
 have hv : v ∉ A.Sf := by
   intro hv
   have hle : A.cS ≤ v.asIdeal :=
     (Ideal.prod_le_inf (s := A.Sf) (f := fun w => w.asIdeal)).trans (Finset.inf_le hv)
   exact v.isPrime.ne_top (by simpa only [hIv, sup_eq_left.mpr hle] using I.prop.2)
 have hval := SIntegerLocalization.generator_completion_valuation
   A.Sf I.val I.prop.1 p hp.1 hp.2 a hap v hv
 have he : idealPrimeExponent v.asIdeal I.val = 1 := by
   rw [hIv, idealPrimeExponent, UniqueFactorizationMonoid.normalizedFactors_irreducible v.prime.irreducible,
     normalize_eq]
   simp
 rw [he] at hval
 have hmem : d ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) :=
   Ideal.Quotient.eq_zero_iff_mem.mp hd
 have hnu : ¬ IsUnit d := (IsLocalRing.mem_maximalIdeal d).mp hmem
 have hlt : Valued.v (d : v.adicCompletion F) < 1 :=
   (Valuation.Integer.not_isUnit_iff_valuation_lt_one).mp hnu
 rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_div₀, hval]
 apply (div_le_one₀ (by simp)).mpr
 by_cases hz : Valued.v (d : v.adicCompletion F) = 0
 · rw [hz]; exact zero_le
 · rw [← WithZero.exp_log hz, WithZero.exp_le_exp]
   have hl : (Valued.v (d : v.adicCompletion F)).log < 0 := by
     rw [← WithZero.log_one, WithZero.log_lt_log hz one_ne_zero]
     exact hlt
   omega

theorem exteriorTheta_local_apply (A : SArithmeticData F)
    (hS : A.ContainsTraceBadPlaces) (B : Subgroup A.V)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal)
    (hzero : ResidueTrace.IsSelfDual v) (p : A.R) (hp : A.Generates I p)
    (a : Fˣ) (hap : (a : F) = (p : F)) (ha : A.IsAllowed B a)
    (x : v.adicCompletionIntegers F) :
    A.exteriorTheta hS I v hIv p hp
        (IsLocalRing.residue (v.adicCompletionIntegers F) x) =
      ResidueTrace.localTraceCharacter v
        ((x : v.adicCompletion F) / algebraMap F (v.adicCompletion F) (a : F)) := by
 obtain ⟨q, hq⟩ := (A.exteriorLocalResidueEquiv I v hIv).surjective
   (IsLocalRing.residue (v.adicCompletionIntegers F) x)
 obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
 have hr : IsLocalRing.residue (v.adicCompletionIntegers F)
     (A.exteriorIntegerMap I v hIv r) = IsLocalRing.residue (v.adicCompletionIntegers F) x := by
   rwa [A.exteriorLocalResidueEquiv_apply] at hq
 have hd : IsLocalRing.residue (v.adicCompletionIntegers F)
     (x - A.exteriorIntegerMap I v hIv r) = 0 := by rw [map_sub, hr, sub_self]
 have hint := local_div_integral A I v hIv p hp a hap _ hd
 have htr := (hzero _).mpr hint (1 : v.adicCompletionIntegers F)
 simp only [OneMemClass.coe_one, mul_one] at htr
 have hsame : ResidueTrace.localTraceCharacter v
     ((x : v.adicCompletion F) / algebraMap F (v.adicCompletion F) (a : F)) =
   ResidueTrace.localTraceCharacter v
     (algebraMap F (v.adicCompletion F) ((r : F) / (p : F))) := by
   change ResidueTrace.localTraceCharacter v
     (((x : v.adicCompletion F) - algebraMap F (v.adicCompletion F) (r : F)) /
       algebraMap F (v.adicCompletion F) (a : F)) = 1 at htr
   rw [sub_div, hap, ← map_div₀] at htr
   rw [AddChar.map_sub_eq_div] at htr
   rw [hap]
   exact div_eq_one.mp htr
 rw [← hq]
 have h := A.exteriorTheta_global_inverse hS I v hIv p hp
   (Ideal.Quotient.mk (A.extendIdeal I) r)
 rw [A.residueTraceCharacter_prime_local hS B I v hIv p hp a hap ha r,
   map_neg, AddChar.map_neg_eq_inv] at h
 exact (inv_injective h).symm.trans hsame.symm

theorem exteriorTheta_ne_one (A : SArithmeticData F)
    (hS : A.ContainsTraceBadPlaces) (B : Subgroup A.V)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal)
    (hzero : ResidueTrace.IsSelfDual v) (p : A.R) (hp : A.Generates I p)
    (a : Fˣ) (hap : (a : F) = (p : F)) (ha : A.IsAllowed B a) :
    A.exteriorTheta hS I v hIv p hp ≠ 1 := by
  intro h
  apply A.residueTraceCharacter_prime_ne_one hS B I (hIv ▸ v.isPrime) p hp a hap ha
  apply AddChar.ext
  intro x
  rw [A.exteriorTheta_global_inverse hS I v hIv p hp x, h]
  simp

def exteriorLocalSexticChar (A : SArithmeticData F) (σ : F →+* ℂ)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal) :
    MulChar (exteriorLocalResidue v) ℂ :=
  MulChar.ofUnitHom <|
    ((A.sexticResiduePowerChar σ I 1).toUnitHom).comp
      (Units.map (A.exteriorLocalResidueEquiv I v hIv).symm.toMonoidHom)

def exteriorThetaComplex (A : SArithmeticData F) (hS : A.ContainsTraceBadPlaces)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal)
    (p : A.R) (hp : A.Generates I p) : AddChar (exteriorLocalResidue v) ℂ where
  toFun x := (A.exteriorTheta hS I v hIv p hp x : ℂ)
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro x y
    change ((A.exteriorTheta hS I v hIv p hp (x + y) : Circle) : ℂ) = _
    rw [AddChar.map_add_eq_mul]
    rfl

def exteriorQuadraticGauss (A : SArithmeticData F) (hS : A.ContainsTraceBadPlaces)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal)
    (p : A.R) (hp : A.Generates I p) : ℂ :=
  letI : Finite (exteriorLocalResidue v) := exteriorLocalResidue_finite v
  letI : Fintype (exteriorLocalResidue v) := Fintype.ofFinite _
  (Real.sqrt (A.exteriorNorm I) : ℂ)⁻¹ *
    ∑ x : exteriorLocalResidue v, A.exteriorThetaComplex hS I v hIv p hp (x ^ 2)

private theorem local_order (A : SArithmeticData F) (σ : F →+* ℂ) (I : A.Exterior)
 (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal) :
 orderOf (A.exteriorLocalSexticChar σ I v hIv) = 6 := by
 have hv : v ∉ A.Sf := by
   intro hv
   have hle : A.cS ≤ v.asIdeal :=
     (Ideal.prod_le_inf (s := A.Sf) (f := fun w => w.asIdeal)).trans (Finset.inf_le hv)
   exact v.isPrime.ne_top (by simpa only [hIv, sup_eq_left.mpr hle] using I.prop.2)
 have ho : orderOf (A.sexticResiduePowerChar σ I 1) = 6 := by
   letI : (A.extendIdeal I).IsMaximal := Ideal.Quotient.maximal_of_isField _
     ((A.exteriorLocalResidueEquiv I v hIv).toMulEquiv.isField (Field.toIsField _))
   letI := Ideal.Quotient.field (A.extendIdeal I)
   letI : Finite (A.R ⧸ A.extendIdeal I) := A.exteriorResidue_finite I
   have hchi (u : (A.R ⧸ A.extendIdeal I)ˣ) :
       A.sexticResiduePowerChar σ I 1 u = σ (A.sexticResidueFamily I u : F) := by
     simp [ SArithmeticData.sexticResiduePowerChar, SArithmeticData.sexticExponent,
       MulChar.ofUnitHom_coe]
   have h6 : A.sexticResiduePowerChar σ I 1 ^ 6 = 1 := by
     apply MulChar.ext
     intro u
     rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, hchi, ← map_pow]
     have h := congrArg Units.val (A.sexticResidueFamily_normalized.1 I u)
     exact (congrArg σ h).trans (map_one σ)
   have hd : 6 ∣ Nat.card (A.R ⧸ A.extendIdeal I) - 1 := by
     rw [A.exteriorResidue_card]
     have hm := A.exterior_norm_mod_twelve v hv
     rw [hIv]
     change 6 ∣ Ideal.absNorm v.asIdeal - 1
     omega
   obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard
     (α := (A.R ⧸ A.extendIdeal I)ˣ)
   have hgc : orderOf g = Nat.card (A.R ⧸ A.extendIdeal I) - 1 := by
     rw [hg, Nat.card_units]
   have hk : orderOf (g ^ ((Nat.card (A.R ⧸ A.extendIdeal I) - 1) / 6)) = 6 := by
     rw [← hgc]
     apply orderOf_pow_orderOf_div
     · rw [hgc]
       have hn := Finite.one_lt_card (α := A.R ⧸ A.extendIdeal I)
       omega
     · rwa [hgc]
   have hdiv : 6 ∣ orderOf (A.sexticResiduePowerChar σ I 1) := by
     obtain ⟨j, hj, he, hr⟩ := A.sexticResidueFamily_normalized.2.1
       I v hIv g
     have hv : (A.sexticResidueFamily I g : F) ^
         orderOf (A.sexticResiduePowerChar σ I 1) = 1 := by
       apply σ.injective
       rw [map_pow, map_one, ← hchi, ← MulChar.pow_apply_coe]
       rw [pow_orderOf_eq_one, MulChar.one_apply_coe]
     rw [he] at hv
     have hz : (A.primitive_zeta12.toInteger ^ (2 * j)) ^
         orderOf (A.sexticResiduePowerChar σ I 1) = (1 : 𝓞 F) := by
       apply RingOfIntegers.ext
       change (((A.primitive_zeta12.toInteger : 𝓞 F) : F) ^ (2 * j)) ^
         orderOf (A.sexticResiduePowerChar σ I 1) = 1
       exact (congrArg (fun z : F => (z ^ (2 * j)) ^ orderOf (A.sexticResiduePowerChar σ I 1))
         A.primitive_zeta12.coe_toInteger).trans hv
     have hrpow := congrArg (fun z : A.R ⧸ A.extendIdeal I =>
         z ^ orderOf (A.sexticResiduePowerChar σ I 1)) hr
     rw [← map_pow, ← map_pow, hz, map_one, map_one] at hrpow
     have hp : (g ^ ((Nat.card (A.R ⧸ A.extendIdeal I) - 1) / 6)) ^
         orderOf (A.sexticResiduePowerChar σ I 1) = 1 := by
       apply Units.ext
       exact hrpow.symm
     rw [← hk]
     exact orderOf_dvd_of_pow_eq_one hp
   exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one h6) hdiv
 let e := (Units.mapEquiv (A.exteriorLocalResidueEquiv I v hIv).symm.toMulEquiv).monoidHomCongrLeft (N := ℂˣ)
 have he : MulChar.mulEquivToUnitHom (A.exteriorLocalSexticChar σ I v hIv) =
   e.symm (MulChar.mulEquivToUnitHom (A.sexticResiduePowerChar σ I 1)) := by
   apply MonoidHom.ext
   intro u
   apply Units.ext
   change ((MulChar.equivToUnitHom (A.exteriorLocalSexticChar σ I v hIv) u : ℂˣ) : ℂ) = _
   rw [MulChar.coe_equivToUnitHom]
   change MulChar.ofUnitHom _ (u : exteriorLocalResidue v) = _
   rw [MulChar.ofUnitHom_coe]
   rfl
 rw [← MulChar.mulEquivToUnitHom.orderOf_eq, he, e.symm.orderOf_eq,
   MulChar.mulEquivToUnitHom.orderOf_eq]
 exact ho
section
variable {k : Type} [Field k] [Fintype k]
private lemma quad_unique (η θ : MulChar k ℂ) (hη : η ^ 2 = 1) (hθ : θ ^ 2 = 1)
    (hnη : η ≠ 1) (hnθ : θ ≠ 1) : η = θ := by
 obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
 have hv (ξ : MulChar k ℂ) (hs : ξ ^ 2 = 1) (hn : ξ ≠ 1) : ξ g = -1 := by
  have h1 : ξ g ≠ 1 := by
   intro h
   apply hn
   exact (MulChar.eq_iff hg ξ 1).mpr (by simpa using h)
  have h2 : ξ g ^ 2 = 1 := by rw [← MulChar.pow_apply_coe, hs, MulChar.one_apply_coe]
  exact (sq_eq_one_iff.mp h2).resolve_left h1
 exact (MulChar.eq_iff hg η θ).mpr ((hv η hη hnη).trans (hv θ hθ hnθ).symm)
private lemma char_ne_two (hQ : Fintype.card k % 12 = 1) : ringChar k ≠ 2 := by
 intro h
 have H := FiniteField.even_card_of_char_two h
 omega
private lemma square_count (χ : MulChar k ℂ) (hQ : Fintype.card k % 12 = 1) (hχ : orderOf χ = 6) (t : k) [DecidableEq k] :
 ((Finset.univ.filter fun x : k => x ^ 2 = t).card : ℂ) = (χ ^ 3) t + 1 := by
 classical
 have hs : (χ ^ 3) ^ 2 = 1 := by rw [← pow_mul]; norm_num; exact hχ ▸ pow_orderOf_eq_one χ
 let θ := (quadraticChar k).ringHomComp (Int.castRingHom ℂ)
 have hθ : θ ^ 2 = 1 := by
  dsimp [θ]
  rw [MulChar.ringHomComp_pow, (quadraticChar_isQuadratic k).sq_eq_one, MulChar.ringHomComp_one]
 have hnθ : θ ≠ 1 := (MulChar.ringHomComp_ne_one_iff (by intro a b h; change (a : ℂ) = b at h; exact_mod_cast h)).mpr (quadraticChar_ne_one (char_ne_two hQ))
 have he := quad_unique (χ ^ 3) θ hs hθ (pow_ne_one_of_lt_orderOf (by norm_num) (by omega)) hnθ
 rw [he]
 have H := quadraticChar_card_sqrts (char_ne_two hQ) t
 have H' := congrArg (fun z : ℤ => (z : ℂ)) H
 simpa [θ, MulChar.ringHomComp_apply] using H'

end

theorem exteriorQuadraticGauss_eq_gaussSum (A : SArithmeticData F) (σ : F →+* ℂ)
    (hS : A.ContainsTraceBadPlaces) (B : Subgroup A.V)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal)
    (hgood : ¬ (ResidueTrace.rationalPrimeBelow v).val ∣ 6)
    (hzero : ResidueTrace.IsSelfDual v) (p : A.R) (hp : A.Generates I p)
    (a : Fˣ) (hap : (a : F) = (p : F)) (ha : A.IsAllowed B a) :
    letI : Finite (exteriorLocalResidue v) := exteriorLocalResidue_finite v
    letI : Fintype (exteriorLocalResidue v) := Fintype.ofFinite _
    A.exteriorQuadraticGauss hS I v hIv p hp =
      (Real.sqrt (A.exteriorNorm I) : ℂ)⁻¹ *
        gaussSum (A.exteriorLocalSexticChar σ I v hIv ^ 3)
          (A.exteriorThetaComplex hS I v hIv p hp) := by
 letI : Finite (exteriorLocalResidue v) := exteriorLocalResidue_finite v
 letI : Fintype (exteriorLocalResidue v) := Fintype.ofFinite _
 have hv : v ∉ A.Sf := by
   intro hv
   have hle : A.cS ≤ v.asIdeal :=
     (Ideal.prod_le_inf (s := A.Sf) (f := fun w => w.asIdeal)).trans (Finset.inf_le hv)
   exact v.isPrime.ne_top (by simpa only [hIv, sup_eq_left.mpr hle] using I.prop.2)
 have hQ : Fintype.card (exteriorLocalResidue v) % 12 = 1 := by
   rw [← Nat.card_eq_fintype_card, exteriorLocalResidue_card]
   exact A.exterior_norm_mod_twelve v hv
 let ψ := A.exteriorThetaComplex hS I v hIv p hp
 let χ := A.exteriorLocalSexticChar σ I v hIv
 have hnψ : ψ ≠ 1 := by
   intro h
   apply A.exteriorTheta_ne_one hS B I v hIv hzero p hp a hap ha
   apply AddChar.ext
   intro x
   apply Subtype.ext
   have hh := congrArg (fun z : AddChar (exteriorLocalResidue v) ℂ => z x) h
   exact hh
 have hsum := AddChar.sum_eq_zero_of_ne_one hnψ
 have H := Finset.sum_fiberwise (Finset.univ : Finset (exteriorLocalResidue v))
   (fun y : exteriorLocalResidue v => y ^ 2) (fun y => ψ (y ^ 2))
 have hf (t : exteriorLocalResidue v) :
   (∑ y ∈ Finset.univ.filter (fun y => y ^ 2 = t), ψ (y ^ 2)) = ((χ ^ 3) t + 1) * ψ t := by
   calc
     _ = ∑ y ∈ Finset.univ.filter (fun y => y ^ 2 = t), ψ t := by
       apply Finset.sum_congr rfl
       intro y hy
       rw [(Finset.mem_filter.mp hy).2]
     _ = _ := by
       rw [Finset.sum_const, nsmul_eq_mul]
       exact congrArg (fun z : ℂ => z * ψ t) (square_count χ hQ (local_order A σ I v hIv) t)
 unfold exteriorQuadraticGauss
 congr 1
 change (∑ y, ψ (y ^ 2)) = gaussSum (χ ^ 3) ψ
 rw [← H]
 simp only [hf, add_mul, one_mul, Finset.sum_add_distrib, hsum, add_zero, gaussSum]

private theorem exteriorLocalSexticChar_cube_neg_one (A : SArithmeticData F) (σ : F →+* ℂ) (I : A.Exterior)
    (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal) :
    (A.exteriorLocalSexticChar σ I v hIv ^ 3) (-1) = 1 := by
  rw [MulChar.pow_apply' _ (by decide : (3 : ℕ) ≠ 0)]
  have hc : A.exteriorLocalSexticChar σ I v hIv (-1) = 1 := by
    change A.exteriorLocalSexticChar σ I v hIv ((-1 : (exteriorLocalResidue v)ˣ) : exteriorLocalResidue v) = 1
    unfold exteriorLocalSexticChar
    rw [MulChar.ofUnitHom_coe]
    change ((A.sexticResiduePowerChar σ I 1).toUnitHom
      (Units.map (A.exteriorLocalResidueEquiv I v hIv).symm.toMonoidHom (-1)) : ℂ) = 1
    have hu : Units.map (A.exteriorLocalResidueEquiv I v hIv).symm.toMonoidHom (-1) = -1 := by
      apply Units.ext
      simp
    rw [hu, MulChar.toUnitHom_eq]
    change (MulChar.ofUnitHom ((Units.map σ.toMonoidHom).comp (A.sexticResidueFamily I)) ^
      sexticExponent 1) (-1 : A.R ⧸ A.extendIdeal I) = 1
    have he : sexticExponent 1 = 1 := rfl
    rw [he, pow_one]
    change (MulChar.ofUnitHom ((Units.map σ.toMonoidHom).comp (A.sexticResidueFamily I)))
      ((-1 : (A.R ⧸ A.extendIdeal I)ˣ) : A.R ⧸ A.extendIdeal I) = 1
    rw [MulChar.ofUnitHom_coe]
    have hn := congrArg σ (A.sexticResidue_neg_one I)
    unfold sexticResidue residueValue at hn
    have hq : Ideal.Quotient.mk (A.extendIdeal I) (-1 : A.R) =
      ((-1 : (A.R ⧸ A.extendIdeal I)ˣ) : A.R ⧸ A.extendIdeal I) := by
      exact (map_neg (Ideal.Quotient.mk (A.extendIdeal I)) (1 : A.R)).trans
        (congrArg Neg.neg (map_one (Ideal.Quotient.mk (A.extendIdeal I))))
    rw [hq, MulChar.ofUnitHom_coe, map_one] at hn
    exact hn
  rw [hc, one_pow]

theorem exterior_gaussSum_theta_eq_inverse (A : SArithmeticData F) (σ : F →+* ℂ)
    (hS : A.ContainsTraceBadPlaces) (I : A.Exterior)
    (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal)
    (hgood : ¬ (ResidueTrace.rationalPrimeBelow v).val ∣ 6)
    (p : A.R) (hp : A.Generates I p) :
    letI : Finite (exteriorLocalResidue v) := exteriorLocalResidue_finite v
    letI : Fintype (exteriorLocalResidue v) := Fintype.ofFinite _
    gaussSum (A.exteriorLocalSexticChar σ I v hIv ^ 3)
        (A.exteriorThetaComplex hS I v hIv p hp) =
      gaussSum (A.exteriorLocalSexticChar σ I v hIv ^ 3)
        (A.exteriorThetaComplex hS I v hIv p hp)⁻¹ := by
  letI : Finite (exteriorLocalResidue v) := exteriorLocalResidue_finite v
  letI : Fintype (exteriorLocalResidue v) := Fintype.ofFinite _
  have h := mul_gaussSum_inv_eq_gaussSum
    (A.exteriorLocalSexticChar σ I v hIv ^ 3)
    (A.exteriorThetaComplex hS I v hIv p hp)
  rw [exteriorLocalSexticChar_cube_neg_one A σ I v hIv, one_mul] at h
  exact h.symm

private theorem transported_power (A : SArithmeticData F) (σ : F →+* ℂ)
 (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal)
 (x : A.R ⧸ A.extendIdeal I) :
 (A.exteriorLocalSexticChar σ I v hIv ^ 3) (A.exteriorLocalResidueEquiv I v hIv x) =
 A.sexticResiduePowerChar σ I 3 x := by
 have hc : A.exteriorLocalSexticChar σ I v hIv (A.exteriorLocalResidueEquiv I v hIv x) =
     A.sexticResiduePowerChar σ I 1 x := by
   by_cases hx : IsUnit x
   · obtain ⟨u, rfl⟩ := hx
     change A.exteriorLocalSexticChar σ I v hIv
       ((Units.map (A.exteriorLocalResidueEquiv I v hIv).toMonoidHom u :
         (exteriorLocalResidue v)ˣ) : exteriorLocalResidue v) = _
     rw [exteriorLocalSexticChar, MulChar.ofUnitHom_coe]
     change ((A.sexticResiduePowerChar σ I 1).toUnitHom
       (Units.map (A.exteriorLocalResidueEquiv I v hIv).symm.toMonoidHom
         (Units.map (A.exteriorLocalResidueEquiv I v hIv).toMonoidHom u)) : ℂ) = _
     have hu : Units.map (A.exteriorLocalResidueEquiv I v hIv).symm.toMonoidHom
       (Units.map (A.exteriorLocalResidueEquiv I v hIv).toMonoidHom u) = u := by
       apply Units.ext
       exact (A.exteriorLocalResidueEquiv I v hIv).symm_apply_apply _
     rw [hu, MulChar.toUnitHom_eq]
     exact MulChar.coe_equivToUnitHom _ _
   · have hnu : ¬ IsUnit (A.exteriorLocalResidueEquiv I v hIv x) := by
       intro hu
       apply hx
       have h := hu.map (A.exteriorLocalResidueEquiv I v hIv).symm.toRingHom
       change IsUnit ((A.exteriorLocalResidueEquiv I v hIv).symm
         (A.exteriorLocalResidueEquiv I v hIv x)) at h
       rwa [RingEquiv.symm_apply_apply] at h
     rw [MulChar.map_nonunit _ hx, MulChar.map_nonunit _ hnu]
 rw [MulChar.pow_apply' _ (by decide : (3 : ℕ) ≠ 0), hc]
 have hp : (A.sexticResiduePowerChar σ I 1) ^ 3 = A.sexticResiduePowerChar σ I 3 := by
   simp only [sexticResiduePowerChar]
   have h1 : sexticExponent 1 = 1 := rfl
   have h3 : sexticExponent 3 = 3 := rfl
   rw [h1, h3, pow_one]
 rw [← hp, MulChar.pow_apply' _ (by decide : (3 : ℕ) ≠ 0)]

theorem exteriorQuadraticGauss_eq_idealGauss_three (A : SArithmeticData F)
    (σ : F →+* ℂ) (hS : A.ContainsTraceBadPlaces) (B : Subgroup A.V)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal)
    (hgood : ¬ (ResidueTrace.rationalPrimeBelow v).val ∣ 6)
    (hzero : ResidueTrace.IsSelfDual v) (p : A.R) (hp : A.Generates I p)
    (a : Fˣ) (hap : (a : F) = (p : F)) (ha : A.IsAllowed B a) :
    A.exteriorQuadraticGauss hS I v hIv p hp = A.idealGauss σ hS I p hp 3 := by
 letI : Finite (exteriorLocalResidue v) := exteriorLocalResidue_finite v
 letI : Fintype (exteriorLocalResidue v) := Fintype.ofFinite _
 letI : Finite (A.R ⧸ A.extendIdeal I) := A.exteriorResidue_finite I
 letI : Fintype (A.R ⧸ A.extendIdeal I) := Fintype.ofFinite _
 rw [A.exteriorQuadraticGauss_eq_gaussSum σ hS B I v hIv hgood hzero p hp a hap ha,
   A.exterior_gaussSum_theta_eq_inverse σ hS I v hIv hgood p hp]
 unfold idealGauss gaussSum
 congr 1
 rw [← (A.exteriorLocalResidueEquiv I v hIv).toEquiv.sum_comp]
 apply Finset.sum_congr rfl
 intro x hx
 change (A.exteriorLocalSexticChar σ I v hIv ^ 3) (A.exteriorLocalResidueEquiv I v hIv x) *
   (A.exteriorThetaComplex hS I v hIv p hp)⁻¹ (A.exteriorLocalResidueEquiv I v hIv x) = _
 rw [transported_power]
 congr 1
 rw [AddChar.inv_apply]
 change ((A.exteriorTheta hS I v hIv p hp
   (-(A.exteriorLocalResidueEquiv I v hIv x)) : Circle) : ℂ) = _
 rw [AddChar.map_neg_eq_inv, ← A.exteriorTheta_global_inverse]

def exteriorQuadraticCutoff (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    Set (v.adicCompletion F) :=
  {x | ‖x‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ n}

def exteriorRawQuadraticCutoff (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)]
    (μ : MeasureTheory.Measure (v.adicCompletion F))
    (a : (v.adicCompletion F)ˣ) (n : ℕ) : ℂ :=
  (Real.sqrt ‖(2 : v.adicCompletion F) * (a : v.adicCompletion F)‖ : ℂ) *
    ∫ x in exteriorQuadraticCutoff v n,
      (ResidueTrace.localTraceCharacter v ((a : v.adicCompletion F) * x ^ 2) : ℂ) ∂μ

theorem exteriorRawQuadraticCutoff_unit_eventually (A : SArithmeticData F)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal)
    (hgood : ¬ (ResidueTrace.rationalPrimeBelow v).val ∣ 6)
    (hzero : ResidueTrace.IsSelfDual v)
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    (μ : MeasureTheory.Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) = 1)
    (u : (v.adicCompletionIntegers F)ˣ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      exteriorRawQuadraticCutoff v μ
        (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u) n = 1 := by
  exact ExteriorGauss.unit_cutoff_eventually v hgood hzero μ hμ u

theorem exterior_raw_quadratic_ratio_unit_eventually (A : SArithmeticData F)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal)
    (hgood : ¬ (ResidueTrace.rationalPrimeBelow v).val ∣ 6)
    (hzero : ResidueTrace.IsSelfDual v)
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    (μ : MeasureTheory.Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) = 1)
    (u : (v.adicCompletionIntegers F)ˣ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      exteriorRawQuadraticCutoff v μ
          (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u) n /
        exteriorRawQuadraticCutoff v μ 1 n = 1 := by
  have hu := A.exteriorRawQuadraticCutoff_unit_eventually I v hIv hgood hzero μ hμ u
  have h1 := A.exteriorRawQuadraticCutoff_unit_eventually I v hIv hgood hzero μ hμ 1
  filter_upwards [hu, h1] with n hn h1n
  simpa only [map_one] using (show exteriorRawQuadraticCutoff v μ
    (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u) n /
    exteriorRawQuadraticCutoff v μ
      (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom 1) n = 1 by
        rw [hn, h1n, div_self one_ne_zero])

theorem exteriorRawQuadraticCutoff_inv_generator_eventually
    (A : SArithmeticData F) (hS : A.ContainsTraceBadPlaces) (B : Subgroup A.V)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal)
    (hgood : ¬ (ResidueTrace.rationalPrimeBelow v).val ∣ 6)
    (hzero : ResidueTrace.IsSelfDual v) (p : A.R) (hp : A.Generates I p)
    (a : Fˣ) (hap : (a : F) = (p : F)) (ha : A.IsAllowed B a)
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    (μ : MeasureTheory.Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) = 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      exteriorRawQuadraticCutoff v μ
        ((Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)⁻¹) n =
          A.exteriorQuadraticGauss hS I v hIv p hp := by
  have hv : v ∉ A.Sf := by
    intro hv
    have hle : A.cS ≤ v.asIdeal :=
      (Ideal.prod_le_inf (s := A.Sf) (f := fun w => w.asIdeal)).trans (Finset.inf_le hv)
    exact v.isPrime.ne_top (by simpa only [hIv, sup_eq_left.mpr hle] using I.prop.2)
  have hval := SIntegerLocalization.generator_completion_valuation
    A.Sf I.val I.prop.1 p hp.1 hp.2 a hap v hv
  have he : idealPrimeExponent v.asIdeal I.val = 1 := by
    rw [hIv, idealPrimeExponent,
      UniqueFactorizationMonoid.normalizedFactors_irreducible v.prime.irreducible,
      normalize_eq]
    simp
  rw [he] at hval
  let aLocal : (v.adicCompletion F)ˣ :=
    Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a
  have haLocal : Valued.v (aLocal : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := hval
  letI : Finite (exteriorLocalResidue v) := exteriorLocalResidue_finite v
  letI : Fintype (exteriorLocalResidue v) := Fintype.ofFinite _
  have hfinite := ExteriorGauss.integer_quadratic_integral_eq_residue_sum
    v hgood μ hμ aLocal haLocal (A.exteriorTheta hS I v hIv p hp)
    (A.exteriorTheta_local_apply hS B I v hIv hzero p hp a hap ha)
  filter_upwards [ExteriorGauss.inverse_uniformizer_cutoff_eventually
    v hgood hzero μ hμ aLocal haLocal] with n hn
  change ExteriorGauss.rawCutoff v μ aLocal⁻¹ n = _
  rw [hn, hfinite]
  change (Real.sqrt (Ideal.absNorm v.asIdeal : ℝ) : ℂ)⁻¹ *
    (∑ x : exteriorLocalResidue v, (A.exteriorTheta hS I v hIv p hp (x ^ 2) : ℂ)) = _
  have hnorm : A.exteriorNorm I = (Ideal.absNorm v.asIdeal : ℝ) := by
    change (Ideal.absNorm I.val : ℝ) = _
    rw [hIv]
  simp only [exteriorQuadraticGauss, hnorm, exteriorThetaComplex]
  rfl

theorem exterior_raw_quadratic_integral_eq_gamma_three
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (hS : A.ContainsTraceBadPlaces) (B : Subgroup A.V)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal)
    (hgood : ¬ (ResidueTrace.rationalPrimeBelow v).val ∣ 6)
    (hzero : ResidueTrace.IsSelfDual v) (p : A.R) (hp : A.Generates I p)
    (a : Fˣ) (hap : (a : F) = (p : F)) (ha : A.IsAllowed B a)
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    (μ : MeasureTheory.Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) = 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      exteriorRawQuadraticCutoff v μ
        ((Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)⁻¹) n =
          A.idealGauss σ hS I p hp 3 := by
  filter_upwards [A.exteriorRawQuadraticCutoff_inv_generator_eventually
      hS B I v hIv hgood hzero p hp a hap ha μ hμ] with n hn
  exact hn.trans (A.exteriorQuadraticGauss_eq_idealGauss_three
    σ hS B I v hIv hgood hzero p hp a hap ha)

theorem exterior_raw_quadratic_ratio_eq_gamma_three
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (hS : A.ContainsTraceBadPlaces) (B : Subgroup A.V)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal)
    (hgood : ¬ (ResidueTrace.rationalPrimeBelow v).val ∣ 6)
    (hzero : ResidueTrace.IsSelfDual v) (p : A.R) (hp : A.Generates I p)
    (a : Fˣ) (hap : (a : F) = (p : F)) (ha : A.IsAllowed B a)
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    (μ : MeasureTheory.Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) = 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      exteriorRawQuadraticCutoff v μ
          ((Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)⁻¹) n /
        exteriorRawQuadraticCutoff v μ 1 n = A.idealGauss σ hS I p hp 3 := by
  have h1 := A.exteriorRawQuadraticCutoff_unit_eventually I v hIv hgood hzero μ hμ 1
  filter_upwards [A.exterior_raw_quadratic_integral_eq_gamma_three
    σ hS B I v hIv hgood hzero p hp a hap ha μ hμ, h1] with n hn h1n
  simp only [map_one] at h1n
  rw [hn, h1n, div_one]

end
end DedekindZetaZeroFree.SArithmeticData

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.QuadraticFourierOperatorsAndPhases
section







noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.SArithmeticData

variable {F : Type} [Field F] [NumberField F]

instance complexCompletionMeasurable (w : InfinitePlace F) :
    MeasurableSpace w.Completion := borel _

instance complexCompletionBorel (w : InfinitePlace F) :
    BorelSpace w.Completion := ⟨rfl⟩

def finiteTraceHaar (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) : Measure (v.adicCompletion F) := by
  letI : MeasurableSpace (v.adicCompletion F) := borel _
  letI : BorelSpace (v.adicCompletion F) := ⟨rfl⟩
  let μ₀ : Measure (v.adicCompletion F) := Measure.addHaar
  exact (ENNReal.ofReal (PoissonS.integerVolume F v) /
    μ₀ {x | ‖x‖ ≤ (1 : ℝ)}) • μ₀

def finiteTraceFourier (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F))
    (f : v.adicCompletion F → ℂ) (y : v.adicCompletion F) : ℂ := by
  letI : MeasurableSpace (v.adicCompletion F) := borel _
  letI : BorelSpace (v.adicCompletion F) := ⟨rfl⟩
  exact ∫ x : v.adicCompletion F,
    f x * (ResidueTrace.localTraceCharacter v (-x * y) : ℂ) ∂A.finiteTraceHaar v

def finiteQuadraticMultiplier (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a : v.adicCompletion F)
    (f : v.adicCompletion F → ℂ) (x : v.adicCompletion F) : ℂ :=
  (ResidueTrace.localTraceCharacter v (a * x ^ 2) : ℂ) * f x

def finiteDilation (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (c : v.adicCompletion F)
    (f : v.adicCompletion F → ℂ) (x : v.adicCompletion F) : ℂ :=
  f (c * x)

def finiteQuadraticCutoff (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ) (n : ℕ) : ℂ := by
  letI : MeasurableSpace (v.adicCompletion F) := borel _
  letI : BorelSpace (v.adicCompletion F) := ⟨rfl⟩
  exact exteriorRawQuadraticCutoff v (A.finiteTraceHaar v) a n

def FiniteQuadraticStabilizes (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ) : Prop :=
  ∃ z : ℂ, ∀ᶠ n : ℕ in Filter.atTop, A.finiteQuadraticCutoff v a n = z

def finiteGamma (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ) : ℂ :=
  if h : A.FiniteQuadraticStabilizes v a then Classical.choose h else 0

theorem finiteQuadraticCutoff_eventually_eq_gamma (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ)
    (h : A.FiniteQuadraticStabilizes v a) :
    ∀ᶠ n : ℕ in Filter.atTop, A.finiteQuadraticCutoff v a n = A.finiteGamma v a := by
  simpa only [finiteGamma, dif_pos h] using Classical.choose_spec h

def finiteWeilPhase (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ) : ℂ :=
  A.finiteGamma v a / A.finiteGamma v 1

def complexGamma (A : SArithmeticData F)
    (w : InfinitePlace F) (a : w.Completionˣ) : ℂ := 1

def complexWeilPhase (A : SArithmeticData F)
    (w : InfinitePlace F) (a : w.Completionˣ) : ℂ :=
  A.complexGamma w a / A.complexGamma w 1

end DedekindZetaZeroFree.SArithmeticData

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.OddLocalQuadraticPhase
section






noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.OddEvaluation

variable {F : Type} [Field F] [NumberField F]

abbrev Residue (v : HeightOneSpectrum (𝓞 F)) :=
  IsLocalRing.ResidueField (v.adicCompletionIntegers F)

abbrev residueFintype (v : HeightOneSpectrum (𝓞 F)) : Fintype (Residue v) :=
  @Fintype.ofFinite _ (SArithmeticData.exteriorLocalResidue_finite v)

attribute [local instance] residueFintype

abbrev localUnit (v : HeightOneSpectrum (𝓞 F)) :
    (v.adicCompletionIntegers F)ˣ →* (v.adicCompletion F)ˣ :=
  Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom

abbrev uniformizer (v : HeightOneSpectrum (𝓞 F))
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) :
    (v.adicCompletion F)ˣ :=
  Units.mk0 (π : v.adicCompletion F) (by
    intro h
    exact hπ.ne_zero (Subtype.ext h))

abbrev conductor (v : HeightOneSpectrum (𝓞 F))
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) (c : ℤ) : Prop :=
  (∀ x : v.adicCompletionIntegers F,
    ResidueTrace.localTraceCharacter v
      (((uniformizer v π hπ)^c : (v.adicCompletion F)ˣ) *
        (x : v.adicCompletion F)) = 1) ∧
  ∃ x : v.adicCompletionIntegers F,
    ResidueTrace.localTraceCharacter v
      (((uniformizer v π hπ)^(c-1) : (v.adicCompletion F)ˣ) *
        (x : v.adicCompletion F)) ≠ 1

abbrev theta (v : HeightOneSpectrum (𝓞 F))
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) (c : ℤ)
    (x : Residue v) : Circle :=
  ((ResidueTrace.localTraceCharacter v).compAddMonoidHom
    (AddMonoidHom.mulLeft (((uniformizer v π hπ)^c :
      (v.adicCompletion F)ˣ) : v.adicCompletion F)))
    (((Classical.choose (IsLocalRing.residue_surjective x) :
      v.adicCompletionIntegers F) : v.adicCompletion F) / (π : v.adicCompletion F))

abbrev quadratic (v : HeightOneSpectrum (𝓞 F))
    (x : Residue v) : ℂ := (quadraticChar (Residue v) x : ℂ)

abbrev epsilon (v : HeightOneSpectrum (𝓞 F))
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) (c : ℤ) : ℂ :=
  (∑ x : Residue v, (theta v π hπ c (x^2) : ℂ)) /
    (Real.sqrt (Fintype.card (Residue v)) : ℂ)

end DedekindZetaZeroFree.OddEvaluation

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.LocalScaledBallDuality
section







noncomputable section

open scoped NumberField Classical WithZero
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree

variable (F : Type) [Field F] [NumberField F]

local instance scaledBallCompletionMeasurable (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

local instance scaledBallCompletionBorel (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

def finiteCompletionUnitOrder (v : HeightOneSpectrum (𝓞 F))
    (b : (v.adicCompletion F)ˣ) : ℤ :=
  -WithZero.log (Valued.v (b : v.adicCompletion F))

theorem finiteCompletionUnitOrder_valuation (v : HeightOneSpectrum (𝓞 F))
    (b : (v.adicCompletion F)ˣ) :
    Valued.v (b : v.adicCompletion F) =
      WithZero.exp (-finiteCompletionUnitOrder F v b) := by
  simpa [finiteCompletionUnitOrder] using
    (WithZero.exp_log (Valued.v.ne_zero_iff.mpr b.ne_zero)).symm

theorem finiteCompletionUnitOrder_norm (v : HeightOneSpectrum (𝓞 F))
    (b : (v.adicCompletion F)ˣ) :
    ‖(b : v.adicCompletion F)‖ =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-finiteCompletionUnitOrder F v b) := by
  rw [FinitePlace.norm_def, finiteCompletionUnitOrder_valuation,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp

def localScaledBallDual (v : HeightOneSpectrum (𝓞 F))
    (b : (v.adicCompletion F)ˣ) (m : ℤ) : AddSubgroup (v.adicCompletion F) :=
  (localFiniteAnnihilator F v (finiteCompletionBall F v m)).comap
    (AddMonoidHom.mulLeft (b : v.adicCompletion F))

@[simp] theorem mem_localScaledBallDual (v : HeightOneSpectrum (𝓞 F))
    (b : (v.adicCompletion F)ˣ) (m : ℤ) (x : v.adicCompletion F) :
    x ∈ localScaledBallDual F v b m ↔
      (b : v.adicCompletion F) * x ∈
        localFiniteAnnihilator F v (finiteCompletionBall F v m) := Iff.rfl

theorem localScaledBallDual_eq_finiteCompletionBall
    (v : HeightOneSpectrum (𝓞 F)) (b : (v.adicCompletion F)ˣ) (m : ℤ) :
    localScaledBallDual F v b m =
      finiteCompletionBall F v
        (-m - (localDifferentExponent F v : ℤ) - finiteCompletionUnitOrder F v b) := by
  ext x
  simp only [mem_localScaledBallDual, localFiniteAnnihilator_finiteCompletionBall,
    mem_finiteCompletionBall, map_mul, finiteCompletionUnitOrder_valuation]
  have he : WithZero.exp (-(-m - ↑(localDifferentExponent F v))) =
      WithZero.exp (-finiteCompletionUnitOrder F v b) *
        WithZero.exp (-(-m - ↑(localDifferentExponent F v) - finiteCompletionUnitOrder F v b)) := by
    rw [← WithZero.exp_add]
    congr 1
    omega
  rw [he]
  exact mul_le_mul_iff_of_pos_left WithZero.exp_pos

theorem localScaledBallDual_map_mul_eq_annihilator
    (v : HeightOneSpectrum (𝓞 F)) (b : (v.adicCompletion F)ˣ) (m : ℤ) :
    (localScaledBallDual F v b m).map
        (AddMonoidHom.mulLeft (b : v.adicCompletion F)) =
      localFiniteAnnihilator F v (finiteCompletionBall F v m) := by
  apply AddSubgroup.map_comap_eq_self
  intro x hx
  exact ⟨(↑b⁻¹ : v.adicCompletion F) * x, by simp [mul_assoc]⟩

theorem localFiniteAnnihilator_map_localScaledBallDual
    (v : HeightOneSpectrum (𝓞 F)) (b : (v.adicCompletion F)ˣ) (m : ℤ) :
    localFiniteAnnihilator F v
        ((localScaledBallDual F v b m).map
          (AddMonoidHom.mulLeft (b : v.adicCompletion F))) =
      finiteCompletionBall F v m := by
  rw [localScaledBallDual_map_mul_eq_annihilator,
    localFiniteAnnihilator_localFiniteAnnihilator_finiteCompletionBall]

theorem localScaledBallDual_masses_pos_finite
    (v : HeightOneSpectrum (𝓞 F)) (b : (v.adicCompletion F)ˣ) (m : ℤ) :
    0 < (localNormalizedHaar F v
        (finiteCompletionBall F v m : Set (v.adicCompletion F))).toReal ∧
    0 < (localNormalizedHaar F v
        (localScaledBallDual F v b m : Set (v.adicCompletion F))).toReal ∧
    localNormalizedHaar F v
        (finiteCompletionBall F v m : Set (v.adicCompletion F)) < ⊤ ∧
    localNormalizedHaar F v
        (localScaledBallDual F v b m : Set (v.adicCompletion F)) < ⊤ := by
  rw [localScaledBallDual_eq_finiteCompletionBall]
  simp only [localNormalizedHaar_finiteCompletionBall,
    ENNReal.toReal_ofReal (localBallMass_pos F v _).le]
  exact ⟨localBallMass_pos F v _, localBallMass_pos F v _,
    ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

theorem localScaledBallDual_mass_product
    (v : HeightOneSpectrum (𝓞 F)) (b : (v.adicCompletion F)ˣ) (m : ℤ) :
    (localNormalizedHaar F v
        (finiteCompletionBall F v m : Set (v.adicCompletion F))).toReal *
      (localNormalizedHaar F v
        (localScaledBallDual F v b m : Set (v.adicCompletion F))).toReal =
      ‖(b : v.adicCompletion F)‖⁻¹ := by
  rw [localScaledBallDual_eq_finiteCompletionBall,
    localNormalizedHaar_finiteCompletionBall_toReal,
    localNormalizedHaar_finiteCompletionBall_toReal, finiteCompletionUnitOrder_norm]
  have hQ : 0 < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast (show 0 < Ideal.absNorm v.asIdeal from by
      have := finiteCompletion_residueCard_gt_one F v; omega)
  rw [localBallMass, localBallMass, ← Real.rpow_add hQ,
    ← Real.rpow_intCast, ← Real.rpow_neg hQ.le]
  congr 1
  push_cast
  ring

abbrev localScaledBallDualQuotient (v : HeightOneSpectrum (𝓞 F))
    (b : (v.adicCompletion F)ˣ) (m : ℤ) :=
  localScaledBallDual F v b m ⧸
    (finiteCompletionBall F v m).comap (localScaledBallDual F v b m).subtype

theorem finite_localScaledBallDualQuotient
    (v : HeightOneSpectrum (𝓞 F)) (b : (v.adicCompletion F)ˣ) (m : ℤ)
    (hHL : finiteCompletionBall F v m ≤ localScaledBallDual F v b m) :
    Finite (localScaledBallDualQuotient F v b m) := by
  unfold localScaledBallDualQuotient
  rw [localScaledBallDual_eq_finiteCompletionBall]
  apply finite_finiteCompletionBallQuotient
  apply (finiteCompletionBall_le_iff F v _ m).mp
  simpa only [localScaledBallDual_eq_finiteCompletionBall] using hHL

theorem natCard_localScaledBallDualQuotient
    (v : HeightOneSpectrum (𝓞 F)) (b : (v.adicCompletion F)ˣ) (m : ℤ)
    (hHL : finiteCompletionBall F v m ≤ localScaledBallDual F v b m) :
    (Nat.card (localScaledBallDualQuotient F v b m) : ℝ) =
      (localNormalizedHaar F v
        (localScaledBallDual F v b m : Set (v.adicCompletion F))).toReal /
      (localNormalizedHaar F v
        (finiteCompletionBall F v m : Set (v.adicCompletion F))).toReal := by
  letI := finite_localScaledBallDualQuotient F v b m hHL
  letI := Fintype.ofFinite (localScaledBallDualQuotient F v b m)
  let r : localScaledBallDualQuotient F v b m → localScaledBallDual F v b m :=
    Quotient.out
  let C : localScaledBallDualQuotient F v b m → Set (v.adicCompletion F) :=
    fun i => {x | x - (r i : v.adicCompletion F) ∈ finiteCompletionBall F v m}
  have hr (i) : QuotientAddGroup.mk (r i) = i := Quotient.out_eq _
  have hdis : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    have hs : (r i : v.adicCompletion F) - r j ∈ finiteCompletionBall F v m := by
      convert (finiteCompletionBall F v m).sub_mem hj hi using 1 <;> abel
    have he : (QuotientAddGroup.mk (r i) : localScaledBallDualQuotient F v b m) =
        QuotientAddGroup.mk (r j) := QuotientAddGroup.eq_iff_sub_mem.mpr hs
    rw [hr, hr] at he
    exact hij he
  have hunion : (localScaledBallDual F v b m : Set (v.adicCompletion F)) = ⋃ i, C i := by
    ext x
    constructor
    · intro hx
      let y : localScaledBallDual F v b m := ⟨x, hx⟩
      let i : localScaledBallDualQuotient F v b m := QuotientAddGroup.mk y
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      have he : (QuotientAddGroup.mk y : localScaledBallDualQuotient F v b m) =
          QuotientAddGroup.mk (r i) := (hr i).symm
      exact QuotientAddGroup.eq_iff_sub_mem.mp he
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      have := (localScaledBallDual F v b m).add_mem (hHL hi) (r i).property
      simpa only [sub_add_cancel, SetLike.mem_coe] using this
  have hmeasure : localNormalizedHaar F v
      (localScaledBallDual F v b m : Set (v.adicCompletion F)) =
      (Nat.card (localScaledBallDualQuotient F v b m) : ENNReal) *
        localNormalizedHaar F v (finiteCompletionBall F v m : Set (v.adicCompletion F)) := by
    rw [hunion, measure_iUnion hdis]
    · simp only [C, localNormalizedHaar_finiteCompletionBall_coset]
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card, localNormalizedHaar_finiteCompletionBall]
    · intro i
      exact (isOpen_finiteCompletionBall_coset F v (r i) m).measurableSet
  have hreal := congrArg ENNReal.toReal hmeasure
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
  exact (eq_div_iff (ne_of_gt (localScaledBallDual_masses_pos_finite F v b m).1)).mpr
    hreal.symm

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.FiniteTraceNormalization
section







noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open scoped Classical Topology ENNReal

namespace DedekindZetaZeroFree.FiniteOscillatoryStabilization

 local instance haarMeasurable (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

 local instance haarBorel (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

theorem finiteTraceHaar_eq_localNormalizedHaar_of_integerVolume
    {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F))
    (hvolume : PoissonS.integerVolume F v = localHalfDifferentFactor F v) :
    A.finiteTraceHaar v = localNormalizedHaar F v := by
  let μ : Measure (v.adicCompletion F) := Measure.addHaar
  let K := finiteCompletionIntegersPositiveCompacts F v
  have hμ : μ = μ K • Measure.addHaarMeasure K := Measure.addHaarMeasure_unique μ K
  have hO : (K : Set (v.adicCompletion F)) = {x | ‖x‖ ≤ (1 : ℝ)} := by
    rw [coe_finiteCompletionIntegersPositiveCompacts]
    ext x
    exact ⟨norm_le_one_of_mem_adicCompletionIntegers v,
      mem_adicCompletionIntegers_of_norm_le_one v⟩
  have hp : μ K ≠ 0 :=
    (MeasureTheory.Measure.measure_pos_of_nonempty_interior μ K.interior_nonempty).ne'
  have hf : μ K ≠ ⊤ := K.isCompact.measure_lt_top.ne
  change (ENNReal.ofReal (PoissonS.integerVolume F v) /
    μ {x | ‖x‖ ≤ (1 : ℝ)}) • μ = _
  rw [← hO]
  conv_lhs => arg 2; rw [hμ]
  rw [smul_smul, localNormalizedHaar, hvolume]
  congr 1
  rw [ENNReal.div_mul_cancel hp hf]

end DedekindZetaZeroFree.FiniteOscillatoryStabilization

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.Finite.AdmissibleQuadraticBalls
section






noncomputable section

open scoped NumberField Classical nonZeroDivisors Topology
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree

variable (F : Type) [Field F] [NumberField F]

private theorem finiteBall_fractionalIdeal (v : HeightOneSpectrum (𝓞 F)) (m : ℤ) :
    ∃ I : FractionalIdeal (v.adicCompletionIntegers F)⁰ (v.adicCompletion F),
      I ≠ 0 ∧ (I : Set (v.adicCompletion F)) =
        (finiteCompletionBall F v m : Set (v.adicCompletion F)) := by
  refine ⟨FractionalIdeal.spanSingleton (v.adicCompletionIntegers F)⁰
    (finiteCompletionUniformizer F v ^ m), ?_, ?_⟩
  · exact FractionalIdeal.spanSingleton_ne_zero_iff.mpr
      (zpow_ne_zero m (finiteCompletionUniformizer_ne_zero F v))
  · rw [finiteCompletionBall_eq_uniformizer_image F v _
      (finiteCompletionUniformizer_valuation F v) m]
    ext x
    constructor
    · intro hx
      obtain ⟨z, hz⟩ := (FractionalIdeal.mem_spanSingleton _).mp hx
      refine ⟨z, z.property, ?_⟩
      simpa [Algebra.smul_def, mul_comm] using hz
    · rintro ⟨z, hz, rfl⟩
      apply (FractionalIdeal.mem_spanSingleton _).mpr
      exact ⟨⟨z, hz⟩, by simp [Algebra.smul_def, mul_comm]⟩

theorem localScaledBallDual_compact_open_fractionalIdeals
    (v : HeightOneSpectrum (𝓞 F)) (b : (v.adicCompletion F)ˣ) (m : ℤ) :
    IsCompact (finiteCompletionBall F v m : Set (v.adicCompletion F)) ∧
    IsOpen (finiteCompletionBall F v m : Set (v.adicCompletion F)) ∧
    IsCompact (localScaledBallDual F v b m : Set (v.adicCompletion F)) ∧
    IsOpen (localScaledBallDual F v b m : Set (v.adicCompletion F)) ∧
    (∃ I : FractionalIdeal (v.adicCompletionIntegers F)⁰ (v.adicCompletion F),
      I ≠ 0 ∧ (I : Set (v.adicCompletion F)) =
        (finiteCompletionBall F v m : Set (v.adicCompletion F))) ∧
    (∃ I : FractionalIdeal (v.adicCompletionIntegers F)⁰ (v.adicCompletion F),
      I ≠ 0 ∧ (I : Set (v.adicCompletion F)) =
        (localScaledBallDual F v b m : Set (v.adicCompletion F))) := by
  rw [localScaledBallDual_eq_finiteCompletionBall]
  exact ⟨isCompact_finiteCompletionBall F v m, isOpen_finiteCompletionBall F v m,
    isCompact_finiteCompletionBall F v _, isOpen_finiteCompletionBall F v _,
    finiteBall_fractionalIdeal F v m, finiteBall_fractionalIdeal F v _⟩

theorem localScaledBallDual_eventually_le_expanding_ball
    (v : HeightOneSpectrum (𝓞 F)) (b : (v.adicCompletion F)ˣ) (m : ℤ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      finiteCompletionBall F v m ≤ finiteCompletionBall F v (-(n : ℤ)) ∧
      localScaledBallDual F v b m ≤ finiteCompletionBall F v (-(n : ℤ)) := by
  let k := -m - (localDifferentExponent F v : ℤ) - finiteCompletionUnitOrder F v b
  refine ⟨(max (-m) (-k)).toNat, ?_⟩
  intro n hn
  have hbound := Int.self_le_toNat (max (-m) (-k))
  have hn' : ((max (-m) (-k)).toNat : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  rw [localScaledBallDual_eq_finiteCompletionBall]
  constructor <;> apply (finiteCompletionBall_le_iff F v _ _).mpr <;> dsimp [k] at * <;> omega

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.Finite.PerfectQuadraticQuotients
section







noncomputable section

open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree

variable (F : Type) [Field F] [NumberField F]

theorem localFiniteQuadraticPhase_respects
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ)
    (b : (v.adicCompletion F)ˣ) (hb : (b : v.adicCompletion F) = 2 * (a : v.adicCompletion F))
    (m : ℤ)
    (hq : ∀ h ∈ finiteCompletionBall F v m,
      localFiniteCharacter F v ((a : v.adicCompletion F) * h ^ 2) = 1)
    (hHL : finiteCompletionBall F v m ≤ localScaledBallDual F v b m)
    (x y : localScaledBallDual F v b m)
    (hxy : QuotientAddGroup.leftRel
      ((finiteCompletionBall F v m).comap (localScaledBallDual F v b m).subtype) x y) :
    localFiniteCharacter F v ((a : v.adicCompletion F) * (x : v.adicCompletion F) ^ 2) =
      localFiniteCharacter F v ((a : v.adicCompletion F) * (y : v.adicCompletion F) ^ 2) := by
  have hh : -(x : v.adicCompletion F) + (y : v.adicCompletion F) ∈
      finiteCompletionBall F v m :=
    show -x + y ∈ (finiteCompletionBall F v m).comap
      (localScaledBallDual F v b m).subtype from QuotientAddGroup.leftRel_apply.mp hxy
  have hc : localFiniteCharacter F v
      ((-(x : v.adicCompletion F) + y) * ((b : v.adicCompletion F) * x)) = 1 :=
    (mem_localFiniteAnnihilator F v _ _).mp x.property _ hh
  have he : (a : v.adicCompletion F) * (y : v.adicCompletion F) ^ 2 =
      (a : v.adicCompletion F) * (x : v.adicCompletion F) ^ 2 +
      (a : v.adicCompletion F) * (-(x : v.adicCompletion F) + y) ^ 2 +
      (-(x : v.adicCompletion F) + y) * ((b : v.adicCompletion F) * x) := by
    rw [hb]
    ring
  rw [he, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hq _ hh, hc,
    mul_one, mul_one]

def localFinitePerfectQuadraticPhase
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ)
    (b : (v.adicCompletion F)ˣ) (hb : (b : v.adicCompletion F) = 2 * (a : v.adicCompletion F))
    (m : ℤ)
    (hq : ∀ h ∈ finiteCompletionBall F v m,
      localFiniteCharacter F v ((a : v.adicCompletion F) * h ^ 2) = 1)
    (hHL : finiteCompletionBall F v m ≤ localScaledBallDual F v b m) :
    localScaledBallDualQuotient F v b m → Circle :=
  Quotient.lift
    (fun x : localScaledBallDual F v b m =>
      localFiniteCharacter F v ((a : v.adicCompletion F) * (x : v.adicCompletion F) ^ 2))
    (localFiniteQuadraticPhase_respects F v a b hb m hq hHL)

@[simp] theorem localFinitePerfectQuadraticPhase_mk
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ)
    (b : (v.adicCompletion F)ˣ) (hb : (b : v.adicCompletion F) = 2 * (a : v.adicCompletion F))
    (m : ℤ)
    (hq : ∀ h ∈ finiteCompletionBall F v m,
      localFiniteCharacter F v ((a : v.adicCompletion F) * h ^ 2) = 1)
    (hHL : finiteCompletionBall F v m ≤ localScaledBallDual F v b m)
    (x : localScaledBallDual F v b m) :
    localFinitePerfectQuadraticPhase F v a b hb m hq hHL (QuotientAddGroup.mk x) =
      localFiniteCharacter F v ((a : v.adicCompletion F) * (x : v.adicCompletion F) ^ 2) := by
  rfl

def localFinitePerfectQuadraticPolar
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ)
    (b : (v.adicCompletion F)ˣ) (hb : (b : v.adicCompletion F) = 2 * (a : v.adicCompletion F))
    (m : ℤ)
    (hq : ∀ h ∈ finiteCompletionBall F v m,
      localFiniteCharacter F v ((a : v.adicCompletion F) * h ^ 2) = 1)
    (hHL : finiteCompletionBall F v m ≤ localScaledBallDual F v b m)
    (x y : localScaledBallDualQuotient F v b m) : Circle :=
  finiteQuadraticPolarization (localFinitePerfectQuadraticPhase F v a b hb m hq hHL) x y

theorem localFinitePerfectQuadraticPolar_mk
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ)
    (b : (v.adicCompletion F)ˣ) (hb : (b : v.adicCompletion F) = 2 * (a : v.adicCompletion F))
    (m : ℤ)
    (hq : ∀ h ∈ finiteCompletionBall F v m,
      localFiniteCharacter F v ((a : v.adicCompletion F) * h ^ 2) = 1)
    (hHL : finiteCompletionBall F v m ≤ localScaledBallDual F v b m)
    (x y : localScaledBallDual F v b m) :
    localFinitePerfectQuadraticPolar F v a b hb m hq hHL
        (QuotientAddGroup.mk x) (QuotientAddGroup.mk y) =
      localFiniteCharacter F v ((b : v.adicCompletion F) *
        (x : v.adicCompletion F) * (y : v.adicCompletion F)) := by
  have he : (a : v.adicCompletion F) * ((x : v.adicCompletion F) + y) ^ 2 =
      (a : v.adicCompletion F) * (x : v.adicCompletion F) ^ 2 +
      (a : v.adicCompletion F) * (y : v.adicCompletion F) ^ 2 +
      (b : v.adicCompletion F) * x * y := by
    rw [hb]
    ring
  simp only [localFinitePerfectQuadraticPolar, finiteQuadraticPolarization,
    ← QuotientAddGroup.mk_add, localFinitePerfectQuadraticPhase_mk,
    AddSubgroup.coe_add, he, AddChar.map_add_eq_mul]
  simp only [mul_div_cancel_left]

theorem weil_finite_perfect_quadratic_quotient
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ)
    (b : (v.adicCompletion F)ˣ) (hb : (b : v.adicCompletion F) = 2 * (a : v.adicCompletion F))
    (m : ℤ)
    (hq : ∀ h ∈ finiteCompletionBall F v m,
      localFiniteCharacter F v ((a : v.adicCompletion F) * h ^ 2) = 1)
    (hHL : finiteCompletionBall F v m ≤ localScaledBallDual F v b m) :
    let G := localScaledBallDualQuotient F v b m
    let q := localFinitePerfectQuadraticPhase F v a b hb m hq hHL
    let B := localFinitePerfectQuadraticPolar F v a b hb m hq hHL
    q 0 = 1 ∧
      (∀ x x' y : G, B (x + x') y = B x y * B x' y) ∧
      (∀ x y y' : G, B x (y + y') = B x y * B x y') ∧
      (∀ x : G, (∀ y : G, B x y = 1) → x = 0) ∧
      (letI : Finite G := finite_localScaledBallDualQuotient F v b m hHL
       letI : Fintype G := Fintype.ofFinite G
       ‖((localNormalizedHaar F v
           (finiteCompletionBall F v m : Set (v.adicCompletion F))).toReal : ℂ) *
           ∑ g : G, (q g : ℂ)‖ = ‖(b : v.adicCompletion F)‖ ^ (-(1 / 2 : ℝ))) := by
  let G := localScaledBallDualQuotient F v b m
  let q := localFinitePerfectQuadraticPhase F v a b hb m hq hHL
  let B := localFinitePerfectQuadraticPolar F v a b hb m hq hHL
  have hzero : q 0 = 1 := by
    change localFinitePerfectQuadraticPhase F v a b hb m hq hHL
      (QuotientAddGroup.mk (0 : localScaledBallDual F v b m)) = 1
    rw [localFinitePerfectQuadraticPhase_mk]
    simp
  have hleft : ∀ x x' y : G, B (x + x') y = B x y * B x' y := by
    intro x x' y
    induction x using QuotientAddGroup.induction_on with | H x =>
      induction x' using QuotientAddGroup.induction_on with | H x' =>
        induction y using QuotientAddGroup.induction_on with | H y =>
          change localFinitePerfectQuadraticPolar F v a b hb m hq hHL _ _ = _
          rw [← QuotientAddGroup.mk_add]
          simp only [ localFinitePerfectQuadraticPolar_mk,
            AddSubgroup.coe_add, mul_add, add_mul, AddChar.map_add_eq_mul, B]
  have hright : ∀ x y y' : G, B x (y + y') = B x y * B x y' := by
    intro x y y'
    induction x using QuotientAddGroup.induction_on with | H x =>
      induction y using QuotientAddGroup.induction_on with | H y =>
        induction y' using QuotientAddGroup.induction_on with | H y' =>
          change localFinitePerfectQuadraticPolar F v a b hb m hq hHL _ _ = _
          rw [← QuotientAddGroup.mk_add]
          simp only [ localFinitePerfectQuadraticPolar_mk,
            AddSubgroup.coe_add, mul_add, AddChar.map_add_eq_mul, B]
  have hnondeg : ∀ x : G, (∀ y : G, B x y = 1) → x = 0 := by
    intro x
    induction x using QuotientAddGroup.induction_on with | H x =>
      intro hx
      apply (QuotientAddGroup.eq_zero_iff x).mpr
      change (x : v.adicCompletion F) ∈ finiteCompletionBall F v m
      rw [← localFiniteAnnihilator_map_localScaledBallDual F v b m,
        mem_localFiniteAnnihilator]
      intro z hz
      obtain ⟨y, hy, rfl⟩ := AddSubgroup.mem_map.mp hz
      have ht := hx (QuotientAddGroup.mk (⟨y, hy⟩ : localScaledBallDual F v b m))
      change localFinitePerfectQuadraticPolar F v a b hb m hq hHL _ _ = 1 at ht
      rw [localFinitePerfectQuadraticPolar_mk] at ht
      convert ht using 1
      change localFiniteCharacter F v ((b : v.adicCompletion F) * y * x) = _
      congr 1
      ring
  refine ⟨hzero, hleft, hright, hnondeg, ?_⟩
  letI : Finite G := finite_localScaledBallDualQuotient F v b m hHL
  letI : Fintype G := Fintype.ofFinite G
  have hnd : ∀ x : G, x ≠ 0 → ∃ y : G, finiteQuadraticPolarization q x y ≠ 1 := by
    intro x hx
    by_contra hn
    apply hx
    apply hnondeg x
    change ∀ y : G, finiteQuadraticPolarization q x y = 1
    simpa only [not_exists, not_not] using hn
  have hgauss := weil_finite_quadratic_gauss_modulus q hzero hleft hright hnd
  let M := (localNormalizedHaar F v
    (finiteCompletionBall F v m : Set (v.adicCompletion F))).toReal
  let N := (localNormalizedHaar F v
    (localScaledBallDual F v b m : Set (v.adicCompletion F))).toReal
  have hM : 0 < M := (localScaledBallDual_masses_pos_finite F v b m).1
  have hcard : (Fintype.card G : ℝ) = N / M := by
    rw [← Nat.card_eq_fintype_card]
    exact natCard_localScaledBallDualQuotient F v b m hHL
  have hprod : M * N = ‖(b : v.adicCompletion F)‖⁻¹ :=
    localScaledBallDual_mass_product F v b m
  have hsq : ‖(M : ℂ) * ∑ g : G, (q g : ℂ)‖ ^ 2 =
      ‖(b : v.adicCompletion F)‖⁻¹ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM, mul_pow,
      hgauss, hcard]
    calc
      M ^ 2 * (N / M) = M * N := by
        field_simp [hM.ne']
        <;> ring
      _ = _ := hprod
  have hrpow : (‖(b : v.adicCompletion F)‖ ^ (-(1 / 2 : ℝ))) ^ 2 =
      ‖(b : v.adicCompletion F)‖⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
    norm_num [Real.rpow_neg_one]
  have hrpos := Real.rpow_nonneg (norm_nonneg (b : v.adicCompletion F)) (-(1 / 2 : ℝ))
  change ‖(M : ℂ) * ∑ g : G, (q g : ℂ)‖ = _
  nlinarith [norm_nonneg ((M : ℂ) * ∑ g : G, (q g : ℂ))]

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.LocalQuadraticCosetIntegrals
section






noncomputable section

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree

variable (F : Type) [Field F] [NumberField F]

 local instance quadraticCosetCompletionMeasurable
    (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

 local instance quadraticCosetCompletionBorel
    (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

theorem localQuadraticPhase_coset_integral
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ) (m : ℤ)
    (hq : ∀ h ∈ finiteCompletionBall F v m,
      localFiniteCharacter F v ((a : v.adicCompletion F) * h ^ 2) = 1)
    (z y : v.adicCompletion F) :
    IntegrableOn
      (fun x : v.adicCompletion F =>
        (localFiniteCharacter F v ((a : v.adicCompletion F) * x ^ 2 - y * x) : ℂ))
      {x | x - z ∈ finiteCompletionBall F v m} (localNormalizedHaar F v) ∧
    (∫ x in {x | x - z ∈ finiteCompletionBall F v m},
      (localFiniteCharacter F v ((a : v.adicCompletion F) * x ^ 2 - y * x) : ℂ)
        ∂(localNormalizedHaar F v)) =
      if 2 * (a : v.adicCompletion F) * z - y ∈
          localFiniteAnnihilator F v (finiteCompletionBall F v m) then
        ((localNormalizedHaar F v
          (finiteCompletionBall F v m : Set (v.adicCompletion F))).toReal : ℂ) *
          (localFiniteCharacter F v
            ((a : v.adicCompletion F) * z ^ 2 - y * z) : ℂ)
      else 0 := by
  let U := finiteCompletionBall F v m
  let S : Set (v.adicCompletion F) := {x | x - z ∈ U}
  let f : v.adicCompletion F → ℂ := fun x =>
    (localFiniteCharacter F v ((a : v.adicCompletion F) * x ^ 2 - y * x) : ℂ)
  have hS : IsCompact S := isCompact_finiteCompletionBall_coset F v z m
  have hf : Continuous f := continuous_subtype_val.comp
    ((continuous_localFiniteCharacter F v).comp (by fun_prop))
  refine ⟨hf.continuousOn.integrableOn_compact hS, ?_⟩
  let χ : AddChar (v.adicCompletion F) Circle :=
    { toFun := fun h => localFiniteCharacter F v ((2 * (a : v.adicCompletion F) * z - y) * h)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := by
        intro h k
        simp only [mul_add, AddChar.map_add_eq_mul] }
  have hχ : Continuous χ :=
    (continuous_localFiniteCharacter F v).comp (continuous_const.mul continuous_id)
  have horth := (compactSubgroup_character_integral
    (localNormalizedHaar F v) U (isCompact_finiteCompletionBall F v m) χ hχ).2
  have htrivial : (∀ h ∈ U, χ h = 1) ↔
      2 * (a : v.adicCompletion F) * z - y ∈ localFiniteAnnihilator F v U := by
    simp only [mem_localFiniteAnnihilator]
    constructor <;> intro h u hu <;> simpa [χ, mul_comm] using h u hu
  have hphase (h : v.adicCompletion F) (hh : h ∈ U) :
      f (z + h) = f z * (χ h : ℂ) := by
    have hexp : (a : v.adicCompletion F) * (z + h) ^ 2 - y * (z + h) =
        ((a : v.adicCompletion F) * z ^ 2 - y * z) +
          (a : v.adicCompletion F) * h ^ 2 + (2 * (a : v.adicCompletion F) * z - y) * h := by ring
    simp [f, hexp, AddChar.map_add_eq_mul, hq h hh, χ]
  have htranslate : (fun x => S.indicator f (z + x)) =
      (fun x => f z * (U : Set (v.adicCompletion F)).indicator (fun h => (χ h : ℂ)) x) := by
    funext x
    have hmem : z + x ∈ S ↔ x ∈ U := by simp [S]
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx]
      exact hphase x hx
    · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx, mul_zero]
  change (∫ x in S, f x ∂(localNormalizedHaar F v)) = _
  rw [← integral_indicator hS.measurableSet,
    ← integral_add_left_eq_self (μ := localNormalizedHaar F v) (S.indicator f) z,
    htranslate, integral_const_mul,
    integral_indicator (isCompact_finiteCompletionBall F v m).measurableSet, horth]
  by_cases ht : 2 * (a : v.adicCompletion F) * z - y ∈ localFiniteAnnihilator F v U
  · rw [if_pos (htrivial.mpr ht), if_pos ht]
    exact mul_comm _ _
  · rw [if_neg (mt htrivial.mp ht), if_neg ht, mul_zero]

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.Finite.CutoffStationaryCosetReduction
section







noncomputable section

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree

variable (F : Type) [Field F] [NumberField F]

 local instance cutoffCosetCompletionMeasurable
    (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

 local instance cutoffCosetCompletionBorel
    (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

def localFiniteStationaryGaussSum
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ)
    (b : (v.adicCompletion F)ˣ)
    (hb : (b : v.adicCompletion F) = 2 * (a : v.adicCompletion F))
    (m : ℤ)
    (hq : ∀ h ∈ finiteCompletionBall F v m,
      localFiniteCharacter F v ((a : v.adicCompletion F) * h ^ 2) = 1)
    (hHL : finiteCompletionBall F v m ≤ localScaledBallDual F v b m) : ℂ :=
  let G := localScaledBallDualQuotient F v b m
  letI : Finite G := finite_localScaledBallDualQuotient F v b m hHL
  letI : Fintype G := Fintype.ofFinite G
  ((localNormalizedHaar F v
      (finiteCompletionBall F v m : Set (v.adicCompletion F))).toReal : ℂ) *
    ∑ g : G, (localFinitePerfectQuadraticPhase F v a b hb m hq hHL g : ℂ)

theorem weil_finite_cutoff_coset_reduction
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ)
    (b : (v.adicCompletion F)ˣ)
    (hb : (b : v.adicCompletion F) = 2 * (a : v.adicCompletion F))
    (m : ℤ)
    (hq : ∀ h ∈ finiteCompletionBall F v m,
      localFiniteCharacter F v ((a : v.adicCompletion F) * h ^ 2) = 1)
    (hHL : finiteCompletionBall F v m ≤ localScaledBallDual F v b m)
    (U : AddSubgroup (v.adicCompletion F))
    (hUc : IsCompact (U : Set (v.adicCompletion F)))
    (hUo : IsOpen (U : Set (v.adicCompletion F)))
    (hLU : localScaledBallDual F v b m ≤ U) :
    (∫ x in (U : Set (v.adicCompletion F)),
      (localFiniteCharacter F v ((a : v.adicCompletion F) * x ^ 2) : ℂ)
        ∂(localNormalizedHaar F v)) =
      localFiniteStationaryGaussSum F v a b hb m hq hHL := by
  let H := finiteCompletionBall F v m
  let L := localScaledBallDual F v b m
  let μ := localNormalizedHaar F v
  let f : v.adicCompletion F → ℂ := fun x =>
    (localFiniteCharacter F v ((a : v.adicCompletion F) * x ^ 2) : ℂ)
  have hHU : H ≤ U := hHL.trans hLU
  let Q := U ⧸ H.comap U.subtype
  letI : CompactSpace U := isCompact_iff_compactSpace.mp hUc
  letI : Finite Q := AddSubgroup.quotient_finite_of_isOpen _
    ((isOpen_finiteCompletionBall F v m).preimage continuous_subtype_val)
  letI : Fintype Q := Fintype.ofFinite Q
  let r : Q → U := Quotient.out
  let C : Q → Set (v.adicCompletion F) := fun i => {x | x - r i ∈ H}
  have hr (i : Q) : QuotientAddGroup.mk (r i) = i := Quotient.out_eq _
  have hdis : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    have hs : (r i : v.adicCompletion F) - r j ∈ H := by
      convert H.sub_mem hj hi using 1 <;> abel
    have he : (QuotientAddGroup.mk (r i) : Q) =
        QuotientAddGroup.mk (r j) := QuotientAddGroup.eq_iff_sub_mem.mpr hs
    rw [hr, hr] at he
    exact hij he
  have hunion : (U : Set (v.adicCompletion F)) = ⋃ i, C i := by
    ext x
    constructor
    · intro hx
      let y : U := ⟨x, hx⟩
      let i : Q := QuotientAddGroup.mk y
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      have he : (QuotientAddGroup.mk y : Q) = QuotientAddGroup.mk (r i) := (hr i).symm
      exact QuotientAddGroup.eq_iff_sub_mem.mp he
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      have := U.add_mem (hHU hi) (r i).property
      simpa only [sub_add_cancel, SetLike.mem_coe] using this
  have hmeas (i : Q) : MeasurableSet (C i) :=
    (isOpen_finiteCompletionBall_coset F v (r i) m).measurableSet
  have hint (i : Q) : IntegrableOn f (C i) μ := by
    simpa only [zero_mul, sub_zero, f, C, H, μ] using
      (localQuadraticPhase_coset_integral F v a m hq (r i) 0).1
  have heval (i : Q) : (∫ x in C i, f x ∂μ) =
      if (r i : v.adicCompletion F) ∈ L then
        ((μ (H : Set (v.adicCompletion F))).toReal : ℂ) * f (r i) else 0 := by
    simpa only [zero_mul, sub_zero, ← hb, ← mem_localScaledBallDual, f, C, H, L, μ] using
      (localQuadraticPhase_coset_integral F v a m hq (r i) 0).2
  have hLmeas : MeasurableSet (L : Set (v.adicCompletion F)) :=
    (localScaledBallDual_compact_open_fractionalIdeals F v b m).2.2.2.1.measurableSet
  have hrestrict (i : Q) : (∫ x in C i, f x ∂μ) =
      ∫ x in C i ∩ (L : Set (v.adicCompletion F)), f x ∂μ := by
    by_cases hi : (r i : v.adicCompletion F) ∈ L
    · have hsub : C i ⊆ (L : Set (v.adicCompletion F)) := by
        intro x hx
        simpa only [sub_add_cancel, SetLike.mem_coe] using L.add_mem (hHL hx) hi
      rw [Set.inter_eq_left.mpr hsub]
    · have hempty : C i ∩ (L : Set (v.adicCompletion F)) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx, hxL⟩
        apply hi
        convert L.sub_mem hxL (hHL hx) using 1 <;> abel
      rw [hempty, setIntegral_empty, heval, if_neg hi]
  have hUL : (U : Set (v.adicCompletion F)) ∩ L = L :=
    Set.inter_eq_right.mpr hLU
  have heqL : (∫ x in (U : Set (v.adicCompletion F)), f x ∂μ) =
      ∫ x in (L : Set (v.adicCompletion F)), f x ∂μ := by
    rw [hunion, integral_iUnion_fintype hmeas hdis hint]
    simp_rw [hrestrict]
    rw [← integral_iUnion_fintype
      (fun i => (hmeas i).inter hLmeas)
      (fun i j hij => (hdis hij).mono Set.inter_subset_left Set.inter_subset_left)
      (fun i => (hint i).mono_set Set.inter_subset_left)]
    rw [← Set.iUnion_inter, ← hunion, hUL]
  let G := localScaledBallDualQuotient F v b m
  letI : Finite G := finite_localScaledBallDualQuotient F v b m hHL
  letI : Fintype G := Fintype.ofFinite G
  let t : G → L := Quotient.out
  let D : G → Set (v.adicCompletion F) := fun i => {x | x - t i ∈ H}
  have ht (i : G) : QuotientAddGroup.mk (t i) = i := Quotient.out_eq _
  have hDdis : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    have hs : (t i : v.adicCompletion F) - t j ∈ H := by
      convert H.sub_mem hj hi using 1 <;> abel
    have he : (QuotientAddGroup.mk (t i) : G) =
        QuotientAddGroup.mk (t j) := QuotientAddGroup.eq_iff_sub_mem.mpr hs
    rw [ht, ht] at he
    exact hij he
  have hDunion : (L : Set (v.adicCompletion F)) = ⋃ i, D i := by
    ext x
    constructor
    · intro hx
      let y : L := ⟨x, hx⟩
      let i : G := QuotientAddGroup.mk y
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      have he : (QuotientAddGroup.mk y : G) = QuotientAddGroup.mk (t i) := (ht i).symm
      exact QuotientAddGroup.eq_iff_sub_mem.mp he
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      have := L.add_mem (hHL hi) (t i).property
      simpa only [sub_add_cancel, SetLike.mem_coe] using this
  change (∫ x in (U : Set (v.adicCompletion F)), f x ∂μ) = _
  rw [heqL, hDunion, integral_iUnion_fintype
    (fun i => (isOpen_finiteCompletionBall_coset F v (t i) m).measurableSet)
    hDdis (fun i => by simpa only [zero_mul, sub_zero, f, C, D, H, μ] using
      (localQuadraticPhase_coset_integral F v a m hq (t i) 0).1)]
  unfold localFiniteStationaryGaussSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hevalD := (localQuadraticPhase_coset_integral F v a m hq (t i) 0).2
  have hi : (b : v.adicCompletion F) * (t i : v.adicCompletion F) ∈
      localFiniteAnnihilator F v H := (t i).property
  have hphase : localFinitePerfectQuadraticPhase F v a b hb m hq hHL i =
      localFiniteCharacter F v ((a : v.adicCompletion F) * (t i : v.adicCompletion F) ^ 2) := by
    conv_lhs => rw [← ht i, localFinitePerfectQuadraticPhase_mk]
  rw [hphase]
  simpa only [zero_mul, sub_zero, ← hb, if_pos hi, f, μ, H] using hevalD

theorem localFiniteQuadraticCutoff_eventually_eq_stationaryGaussSum
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ)
    (b : (v.adicCompletion F)ˣ)
    (hb : (b : v.adicCompletion F) = 2 * (a : v.adicCompletion F))
    (m : ℤ)
    (hq : ∀ h ∈ finiteCompletionBall F v m,
      localFiniteCharacter F v ((a : v.adicCompletion F) * h ^ 2) = 1)
    (hHL : finiteCompletionBall F v m ≤ localScaledBallDual F v b m) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∫ x in (finiteCompletionBall F v (-(n : ℤ)) : Set (v.adicCompletion F)),
        (localFiniteCharacter F v ((a : v.adicCompletion F) * x ^ 2) : ℂ)
          ∂(localNormalizedHaar F v)) =
        localFiniteStationaryGaussSum F v a b hb m hq hHL := by
  obtain ⟨N, hN⟩ := localScaledBallDual_eventually_le_expanding_ball F v b m
  refine ⟨N, fun n hn => ?_⟩
  exact weil_finite_cutoff_coset_reduction F v a b hb m hq hHL
    (finiteCompletionBall F v (-(n : ℤ)))
    (isCompact_finiteCompletionBall F v _) (isOpen_finiteCompletionBall F v _)
    (hN n hn).2

end DedekindZetaZeroFree

end

end
