-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0323
public import DZ436.P0331
public import DZ436.P0327

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.LocalPolarizationsAndUnramifiedCharacters
section







section
open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGlobalTorusFiniteStagesLocalSteps
noncomputable section
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem canonical_good_compact_model_exists (q : HeightOneSpectrum (𝓞 F)) :
    ∃ S : KPLocalExceptionalConstruction.CanonicalFiniteInducingData F ζ hζ q,
      ∀ hg : ¬ KPAdelicCoverRestrictedProduct.Bad F q,
        ∃ ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3,
          (S.iwasawa.compact.toOpenSubgroup :
            Subgroup (KPLocalExceptionalConstruction.ActualCover F ζ hζ q)) =
            (KPLocalExceptionalConstruction.actualGoodCompactSplit F ζ hζ q ht).range ∧
          ∀ b : S.borel.B,
            (b : KPLocalExceptionalConstruction.ActualCover F ζ hζ q) ∈
                S.iwasawa.compact.toOpenSubgroup →
              S.borel.retract b ∈
                KPLocalGoodSphericalImage.compactTorus S.borel S.iwasawa := by
  classical
  obtain ⟨S⟩ := KPExceptionalRaw.exists_rawFiniteInducingData F ζ hζ q
  by_cases hbad : KPAdelicCoverRestrictedProduct.Bad F q
  · refine ⟨?_, ?_⟩
    · exact
        { D := S.D, groupD := S.groupD, finiteD := S.finiteD,
          cubeClassEquiv := S.cubeClassEquiv, heisenberg := S.heisenberg,
          borel := S.borel, borel_eq := S.borel_eq, torus_full := S.torus_full,
          coordinate_lift := S.coordinate_lift, cube_class := S.cube_class,
          center_exact := S.center_exact, cube_actual := S.cube_actual,
          central := S.central, central_actual := S.central_actual,
          central_character := S.central_character,
          center_parameterization := S.center_parameterization,
          prescribed_center := S.prescribed_center, split_scalars := S.split_scalars,
          polarization := S.polarization, iwasawa := S.iwasawa,
          openCell := S.openCell, openCell_ordinary := S.openCell_ordinary }
    · intro hg
      exact absurd hbad hg
  · have ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3 :=
      (not_or.mp hbad).2
    obtain ⟨I, hI⟩ :=
      KPExceptionalRaw.FiniteSource.GoodSphericalVector.actual_split_compact_iwasawa
        F ζ hζ q S ht
    refine ⟨?_, ?_⟩
    · exact
        { D := S.D, groupD := S.groupD, finiteD := S.finiteD,
          cubeClassEquiv := S.cubeClassEquiv, heisenberg := S.heisenberg,
          borel := S.borel, borel_eq := S.borel_eq, torus_full := S.torus_full,
          coordinate_lift := S.coordinate_lift, cube_class := S.cube_class,
          center_exact := S.center_exact, cube_actual := S.cube_actual,
          central := S.central, central_actual := S.central_actual,
          central_character := S.central_character,
          center_parameterization := S.center_parameterization,
          prescribed_center := S.prescribed_center, split_scalars := S.split_scalars,
          polarization := S.polarization, iwasawa := I,
          openCell := S.openCell, openCell_ordinary := S.openCell_ordinary }
    · intro hg
      refine ⟨ht, ?_, ?_⟩
      · simpa [KPLocalExceptionalConstruction.actualGoodCompactSplit] using hI
      · intro b hb
        have hbSubI : (b : KPExceptionalRaw.ActualCover F ζ hζ q) ∈
            (I.compact.toOpenSubgroup : Subgroup (KPExceptionalRaw.ActualCover F ζ hζ q)) := hb
        have hS : ((KPExceptionalRaw.FiniteSource.GoodSphericalVector.actual_split_compact_level
            F ζ hζ q ht).toOpenSubgroup : Subgroup (KPExceptionalRaw.ActualCover F ζ hζ q)) =
            (I.compact.toOpenSubgroup : Subgroup (KPExceptionalRaw.ActualCover F ζ hζ q)) := by
          rw [KPExceptionalRaw.FiniteSource.GoodSphericalVector.actual_split_compact_level_subgroup, hI]
        have hbSub : (b : KPExceptionalRaw.ActualCover F ζ hζ q) ∈
            ((KPExceptionalRaw.FiniteSource.GoodSphericalVector.actual_split_compact_level
              F ζ hζ q ht).toOpenSubgroup : Subgroup (KPExceptionalRaw.ActualCover F ζ hζ q)) := by
          rw [hS]; exact hbSubI
        have hb' : (b : KPExceptionalRaw.ActualCover F ζ hζ q) ∈
            (KPExceptionalRaw.FiniteSource.GoodSphericalVector.actual_split_compact_level
              F ζ hζ q ht).toOpenSubgroup := hbSub
        have hret :=
          KPExceptionalRaw.FiniteSource.GoodSphericalVector.actual_split_compact_retract
            F ζ hζ q S ht b hb'
        rw [KPLocalGoodSphericalImage.compactTorus, hI]
        simp only [Subgroup.mem_comap] at hret ⊢
        show (S.borel.torus (S.borel.retract b) : KPExceptionalRaw.ActualCover F ζ hζ q) ∈ _
        rw [S.torus_full]
        simpa [Subgroup.subtype] using hret

end
end DedekindZetaZeroFree.KPGlobalTorusFiniteStagesLocalSteps

end

section
open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGlobalTorusFiniteStagesLocalSteps
noncomputable section
attribute [local instance] KPGlobalProductPolarizationCharacter.localCoverTopology
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem continuous_of_isOpen_ker {G H : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [Group H] [TopologicalSpace H] [DiscreteTopology H]
    (f : G →* H) (h : IsOpen (f.ker : Set G)) : Continuous f := by
  rw [continuous_discrete_rng]
  intro b
  by_cases hb : b ∈ Set.range f
  · obtain ⟨g, hg⟩ := hb
    have heq : f ⁻¹' {b} = (fun x => g⁻¹ * x) ⁻¹' (f.ker : Set G) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, MonoidHom.mem_ker]
      constructor
      · intro hx
        rw [map_mul, map_inv, hx, hg, inv_mul_cancel]
      · intro hx
        rw [map_mul, map_inv] at hx
        rw [← inv_mul_eq_one.mp hx, hg]
    rw [heq]
    exact h.preimage (continuous_const.mul continuous_id)
  · rw [show f ⁻¹' {b} = ∅ from ?_]
    · exact isOpen_empty
    · ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun hx => hb ⟨x, hx⟩

private theorem local_discrete (v : KPHilbert.Place F) :
    DiscreteTopology (KPGlobalCubicIdelePairing.LocalD F v) := by
  cases v with
  | inl w =>
    letI := KPGlobalCubicIdelePairing.local_complex_trivial F w
    infer_instance
  | inr q =>
    let K := q.adicCompletion F
    letI : ValuativeRel K := ClassFieldTheory.finitePlaceCompletionValuativeRel F q
    letI : IsNonarchimedeanLocalField K :=
      ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F q
    obtain ⟨E, hE⟩ :=
      LocalClassFieldTheory.exists_finiteGalois_normSubgroup_le_powMonoidHom_range K 3
        (Nat.cast_ne_zero.mpr (by decide))
    letI : FiniteDimensional K (E : IntermediateField K (SeparableClosure K)) := E.finiteDimensional
    letI : IsGalois K (E : IntermediateField K (SeparableClosure K)) := E.isGalois
    have hopen : IsOpen ((powMonoidHom 3 : Kˣ →* Kˣ).range : Set Kˣ) :=
      Subgroup.isOpen_mono hE (LocalClassFieldTheory.localNormSubgroup_isOpen K
        (E : IntermediateField K (SeparableClosure K)))
    exact QuotientGroup.discreteTopology hopen

private theorem localProjection_continuous (v : KPHilbert.Place F) :
    Continuous (KPGlobalProductPolarizationCharacter.localProjection F ζ hζ v) := by
  cases v with
  | inl w =>
    haveI : Subsingleton (KPGlobalCubicIdelePairing.LocalD F (Sum.inl w)) :=
      KPGlobalCubicIdelePairing.local_complex_trivial F w
    rw [show ⇑(KPGlobalProductPolarizationCharacter.localProjection F ζ hζ (Sum.inl w)) =
        fun _ => 1 from funext fun x => Subsingleton.elim _ _]
    exact continuous_const
  | inr q =>
    haveI : DiscreteTopology (KPGlobalCubicIdelePairing.LocalD F (Sum.inr q)) :=
      local_discrete F (Sum.inr q)
    exact continuous_of_isOpen_ker
      (KPGlobalProductPolarizationCharacter.localProjection F ζ hζ (Sum.inr q))
      (ProductPolarization.finite_local_center_open F ζ hζ q)

theorem adjusted_local_character_exists (v : KPHilbert.Place F)
    (Q : KPGlobalProductPolarizationCharacter.LocalPolarization F ζ hζ v)
    (χ : Q.L →ₜ* ℂˣ) :
    ∃ psi : KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ v Q.L →ₜ* ℂˣ,
      ∀ b, psi b = Q.lambda b *
        χ ⟨KPGlobalProductPolarizationCharacter.localProjection F ζ hζ v b.val,
          b.property⟩ := by
  let φ : KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ v Q.L →ₜ* Q.L :=
    { toFun := fun b => ⟨KPGlobalProductPolarizationCharacter.localProjection F ζ hζ v b.val,
        b.property⟩
      map_one' := by ext; simp
      map_mul' := by intro a b; ext; simp
      continuous_toFun := Continuous.subtype_mk
        ((localProjection_continuous F ζ hζ v).comp continuous_subtype_val) (fun b => b.property) }
  exact ⟨Q.lambda * (χ.comp φ), fun b => rfl⟩

end
end DedekindZetaZeroFree.KPGlobalTorusFiniteStagesLocalSteps

end

section
open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGlobalTorusFiniteStagesLocalSteps
noncomputable section
attribute [local instance] KPGlobalProductPolarizationCharacter.localCoverTopology
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 theorem actual_eq (q : HeightOneSpectrum (𝓞 F)) :
    KPLocalExceptionalConstruction.actualTorus F ζ hζ q =
      KPGlobalProductPolarizationCharacter.localTorus F ζ hζ (Sum.inr q) := by
  letI : (KPPGLLocalCover.scalarSubgroup F (Sum.inr q)).Normal :=
    KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr q)
  symm
  apply le_antisymm
  · intro g hg
    obtain ⟨y, hy⟩ := hg
    change KPLocalSmoothRepresentation.projection F ζ hζ q g ∈ KPRankOneInduction.diagonalTorus F q
    refine ⟨KPGlobalProductPolarizationCharacter.diagonalHom F (Sum.inr q) y, ?_, ?_, ?_⟩
    · exact congrArg (KPLocalSmoothRepresentation.ordinaryPGLMap F q) hy
    · simp [KPGlobalProductPolarizationCharacter.diagonalHom, KubotaRankTwo.d]
    · simp [KPGlobalProductPolarizationCharacter.diagonalHom, KubotaRankTwo.d]
  · intro g hg
    let h : ActualFiniteTorus.H F ζ hζ q := ⟨g,hg⟩
    have hn := (ActualFiniteTorus.actual_torus_normal_form F ζ hζ q).2.2.1 h
    change KPPGLLocalCover.projection F ζ hζ (Sum.inr q) g ∈ KPGlobalProductPolarizationCharacter.localOrdinaryTorus F (Sum.inr q)
    rw [show g = ActualFiniteTorus.normalWord F ζ hζ q _ _ from hn]
    refine ⟨ActualFiniteTorus.coordinate F ζ hζ q h, ?_⟩
    simp only [ActualFiniteTorus.normalWord, map_mul]
    have hp : KPPGLLocalCover.projection F ζ hζ (Sum.inr q)
      (KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) (ActualFiniteTorus.sheet F ζ hζ q h)) = 1 := by
      apply MonoidHom.mem_ker.mp
      rw [← KPPGLLocalCover.range_centralInjection_eq_ker_projection]
      exact ⟨_, rfl⟩
    rw [hp, one_mul]
    rfl
 def torusEquiv (q : HeightOneSpectrum (𝓞 F)) :=
  MulEquiv.subgroupCongr (actual_eq F ζ hζ q)
private theorem coordinate_ratio (q : HeightOneSpectrum (𝓞 F))
    (t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q) :
    ActualFiniteTorus.coordinate F ζ hζ q t =
      KPGlobalProductPolarizationCharacter.localRatio F ζ hζ (Sum.inr q) (torusEquiv F ζ hζ q t) := by
  apply Units.ext
  change (KPRankOneInduction.borelRatio F q _ : ActualFiniteTorus.K F q) = _
  rw [KPRankOneInduction.borelRatio_eq _ _ _ (KPGlobalProductPolarizationCharacter.diagonalHom F (Sum.inr q) (KPGlobalProductPolarizationCharacter.localRatio F ζ hζ (Sum.inr q) (torusEquiv F ζ hζ q t)))]
  · simp [KPGlobalProductPolarizationCharacter.diagonalHom, KubotaRankTwo.d]
  · exact congrArg (KPLocalSmoothRepresentation.ordinaryPGLMap F q)
      (ProductPolarization.localRatioValue_spec F ζ hζ (Sum.inr q) (torusEquiv F ζ hζ q t))
  · simp [KPGlobalProductPolarizationCharacter.diagonalHom, KubotaRankTwo.d]
private theorem projection_eq (q : HeightOneSpectrum (𝓞 F))
    (t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q) :
    ActualFiniteTorus.π F ζ hζ q t =
      KPGlobalProductPolarizationCharacter.localProjection F ζ hζ (Sum.inr q) (torusEquiv F ζ hζ q t) := by
  change QuotientGroup.mk' _ (ActualFiniteTorus.coordinate F ζ hζ q t) = _
  rw [coordinate_ratio]
  rfl
private theorem pairing_eq (q : HeightOneSpectrum (𝓞 F))
    (x y : KPGlobalCubicIdelePairing.LocalD F (Sum.inr q)) :
    ActualFiniteTorus.pairing F ζ hζ q x y =
      ActualFiniteTorus.ordinaryMu3 F ζ hζ (KPGlobalCubicIdelePairing.localPairing F ζ hζ (Sum.inr q) x y) := by
  induction x using QuotientGroup.induction_on with | H x =>
    induction y using QuotientGroup.induction_on with | H y =>
      change ActualFiniteTorus.ordinaryMu3 F ζ hζ
        (KPHilbert.finiteThreePairing F ζ hζ q _ _) =
        ActualFiniteTorus.ordinaryMu3 F ζ hζ (KPHilbert.B3 F ζ hζ (Sum.inr q) x y)
      rw [KPHilbert.B3_canonical]
      rfl
private theorem mu3_eq_one (e : rootsOfUnity 3 F) :
    ActualFiniteTorus.ordinaryMu3 F ζ hζ e = 1 ↔ e = 1 := by
  constructor
  · intro h
    have hh : KPLocalCover.threeToSix F e = KPLocalCover.threeToSix F 1 :=
      KPLocalCover.coefficientEmbedding_injective F ζ hζ (by
        simpa [ActualFiniteTorus.ordinaryMu3, ActualFiniteTorus.ordinaryIota] using
          congrArg (fun x : rootsOfUnity 3 ℂ => x.val) h)
    apply Subtype.ext
    simpa [KPLocalCover.threeToSix] using congrArg (fun x : rootsOfUnity 6 F => (x.val : F)) hh
  · rintro rfl
    exact map_one _
private theorem preimage_maximal (q : HeightOneSpectrum (𝓞 F))
    (Q : KPGlobalProductPolarizationCharacter.LocalPolarization F ζ hζ (Sum.inr q)) :
    KPLocalPolarization.IsMaximalAbelian
      (Q.L.comap (ActualFiniteTorus.π F ζ hζ q)) := by
  apply KPLocalPolarization.preimage_maximal_abelian
    (ActualFiniteTorus.π F ζ hζ q)
    (ActualFiniteTorus.actual_cube_quotient_pairing F ζ hζ q).2.1
    (ActualFiniteTorus.pairing F ζ hζ q)
    (ActualFiniteTorus.actual_cube_quotient_pairing F ζ hζ q).2.2.2.2.2.2.1
  constructor
  · intro x hx y hy
    rw [pairing_eq, (Q.maximal.1 x hx y hy), map_one]
  · intro N hLN hN
    apply Q.maximal.2 N hLN
    intro x hx y hy
    apply (mu3_eq_one F ζ hζ _).mp
    rw [← pairing_eq]
    exact hN x hx y hy
private theorem center_value (q : HeightOneSpectrum (𝓞 F))
    (S : KPLocalExceptionalConstruction.CanonicalFiniteInducingData F ζ hζ q)
    (a : S.heisenberg.C)
    (z : KPGlobalProductPolarizationCharacter.localCenter F ζ hζ (Sum.inr q))
    (haz : a.val.val = z.val.val) :
    S.heisenberg.ω a = KPGlobalProductPolarizationCharacter.localOmega F ζ hζ (Sum.inr q) z := by
  obtain ⟨e, x, y, rfl⟩ := S.center_parameterization a
  let u : (q.adicCompletion F)ˣ := x / y
  let g := KPLocalCover.centralInjection F ζ hζ (Sum.inr q) e *
    KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) (u ^ 3)
  have hg : KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) g = z.val.val := by
    rw [← haz]
    change _ = (S.central e).val.val * (S.borel.cubeLift u).val.val
    rw [S.central_actual, S.cube_actual]
    exact map_mul _ _ _
  rw [KPGlobalProductPolarizationCharacter.localOmega_raw_formula F ζ hζ _ z g hg]
  have hu : u ^ 3 ∈ CubicCharacters.cubes (KPHilbert.Completion F (Sum.inr q))ˣ := ⟨u, rfl⟩
  rw [show g = KPLocalCover.centralInjection F ζ hζ (Sum.inr q) e *
    KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) (⟨u ^ 3, hu⟩ : CubicCharacters.cubes (KPHilbert.Completion F (Sum.inr q))ˣ).val from rfl,
    KPGlobalCenterRationalCharacter.localValue_finite_cube,
    ProductPolarization.fullnorm_bridgefinite]
  apply Units.ext
  rw [S.prescribed_center]
  change _ = (KPLocalExceptionalConstruction.ordinaryIota F ζ hζ e : ℂ) *
    KPLocalPrincipalSeries.normPower (q.adicCompletion F) (u ^ 3) (1 / 6)
  congr 1
  congr 1
  dsimp [u]
  exact (div_pow x y 3).symm

theorem transport_local_polarization_character
    (q : HeightOneSpectrum (𝓞 F))
    (S : KPLocalExceptionalConstruction.CanonicalFiniteInducingData F ζ hζ q)
    (Q : KPGlobalProductPolarizationCharacter.LocalPolarization F ζ hζ (Sum.inr q))
    (psi : KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ (Sum.inr q)
      Q.L →ₜ* ℂˣ)
    (hpsi : ∀ (b : KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ
        (Sum.inr q) Q.L)
      (z : KPGlobalProductPolarizationCharacter.localCenter F ζ hζ (Sum.inr q)),
      b.val = z.val → psi b =
        KPGlobalProductPolarizationCharacter.localOmega F ζ hζ (Sum.inr q) z) :
    ∃ A : Subgroup (KPLocalExceptionalConstruction.actualTorus F ζ hζ q),
      KPLocalPolarization.IsMaximalAbelian A ∧ S.heisenberg.C ≤ A ∧
      ∃ chi : A →ₜ* ℂˣ,
        (∀ (a : A) (ha : a.val ∈ S.heisenberg.C),
          chi a = S.heisenberg.ω ⟨a.val, ha⟩) ∧
        A.map (KPLocalExceptionalConstruction.actualTorus F ζ hζ q).subtype =
          (KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ (Sum.inr q)
            Q.L).map
            (KPGlobalProductPolarizationCharacter.localTorus F ζ hζ (Sum.inr q)).subtype ∧
        ∀ (a : A)
          (b : KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ (Sum.inr q) Q.L),
          a.val.val = b.val.val → chi a = psi b := by
  let A : Subgroup (KPLocalExceptionalConstruction.actualTorus F ζ hζ q) :=
    Q.L.comap (ActualFiniteTorus.π F ζ hζ q)
  have hCA : S.heisenberg.C ≤ A := by
    intro t ht
    have ht' : t ∈ (ActualFiniteTorus.π F ζ hζ q).ker := by
      rw [(ActualFiniteTorus.actual_center_cube_normal_form F ζ hζ q).1]
      change t ∈ Subgroup.center _
      rw [← S.center_exact]
      exact ht
    change ActualFiniteTorus.π F ζ hζ q t ∈ Q.L
    rw [MonoidHom.mem_ker.mp ht']
    exact Q.L.one_mem
  let f : A →* KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ (Sum.inr q) Q.L :=
    { toFun := fun a => ⟨torusEquiv F ζ hζ q a.val, by
        change KPGlobalProductPolarizationCharacter.localProjection F ζ hζ (Sum.inr q)
          (torusEquiv F ζ hζ q a.val) ∈ Q.L
        rw [← projection_eq]
        exact a.property⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  let chi : A →ₜ* ℂˣ := psi.comp ⟨f, hf⟩
  refine ⟨A, preimage_maximal F ζ hζ q Q, hCA, chi, ?_, ?_, ?_⟩
  · intro a ha
    let z : KPGlobalProductPolarizationCharacter.localCenter F ζ hζ (Sum.inr q) :=
      ⟨torusEquiv F ζ hζ q a.val, by
        change KPGlobalProductPolarizationCharacter.localProjection F ζ hζ (Sum.inr q)
          (torusEquiv F ζ hζ q a.val) = 1
        rw [← projection_eq]
        have hc : a.val ∈ (ActualFiniteTorus.π F ζ hζ q).ker := by
          rw [(ActualFiniteTorus.actual_center_cube_normal_form F ζ hζ q).1]
          change a.val ∈ Subgroup.center _
          rw [← S.center_exact]
          exact ha
        exact hc⟩
    change psi (f a) = _
    rw [hpsi (f a) z rfl]
    exact (center_value F ζ hζ q S ⟨a.val, ha⟩ z rfl).symm
  · ext g
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact Subgroup.mem_map.mpr ⟨torusEquiv F ζ hζ q a,
        by change _ ∈ Q.L; rw [← projection_eq]; exact ha, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      let a := (torusEquiv F ζ hζ q).symm b
      have ha : a ∈ A := by
        change ActualFiniteTorus.π F ζ hζ q a ∈ Q.L
        rw [projection_eq, (torusEquiv F ζ hζ q).apply_symm_apply]
        exact hb
      exact Subgroup.mem_map.mpr ⟨a, ha, rfl⟩
  · intro a b hab
    change psi (f a) = psi b
    apply congrArg psi
    apply Subtype.ext
    apply Subtype.ext
    exact hab

end
end DedekindZetaZeroFree.KPGlobalTorusFiniteStagesLocalSteps

end

section
open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGlobalTorusFiniteStagesLocalSteps
noncomputable section
attribute [local instance] KPGlobalProductPolarizationCharacter.localCoverTopology
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

open KPLocalExceptionalConstruction

 def diagonalLift (q : HeightOneSpectrum (𝓞 F)) (y : (LocalField F q)ˣ) :
    actualTorus F ζ hζ q :=
  ⟨KPPGLLocalCover.A F ζ hζ (Sum.inr q) y, by
    refine ⟨KubotaRankTwo.d (LocalField F q) y 1, ?_, ?_, ?_⟩
    · rfl
    · simp [KubotaRankTwo.d]
    · simp [KubotaRankTwo.d]⟩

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

private lemma unit_lift_compact (v : HeightOneSpectrum (𝓞 F))
    (ht : ringChar (KPTameCompact.O F v ⧸ KPTameCompact.p F v) ≠ 3)
    (u : (KPTameCompact.O F v)ˣ) :
    diagonalLift F ζ hζ v (KPTameCompact.unitInclusion F v u) ∈ ((actualGoodCompactSplit F ζ hζ v ht).range.comap (actualTorus F ζ hζ v).subtype) := by
  let g : KPTameCompact.K0 F v := ⟨Matrix.diagonal ![(u : KPTameCompact.O F v), 1],
    Matrix.diagonal ![((u⁻¹ : (KPTameCompact.O F v)ˣ) : KPTameCompact.O F v), 1],
    by simp [Matrix.diagonal_mul_diagonal]; ext i; fin_cases i <;> simp,
    by simp [Matrix.diagonal_mul_diagonal]; ext i; fin_cases i <;> simp⟩
  have hg : (g : Matrix (Fin 2) (Fin 2) (KPTameCompact.O F v)) =
      !![(u : KPTameCompact.O F v), 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  change (diagonalLift F ζ hζ v (KPTameCompact.unitInclusion F v u) : ActualCover F ζ hζ v) ∈
    (actualGoodCompactSplit F ζ hζ v ht).range
  refine ⟨g, ?_⟩
  change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr v)
    (KPGoodCompactSplitting.kStar F ζ hζ v ht g) = _
  rw [KPGoodCompactSplitting.kStar_unit_diagonal F ζ hζ v ht u 1 g (by simpa using hg)]
  congr 1
  apply congrArg (KPLocalCover.sectionMap F ζ hζ (Sum.inr v))
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma compact_coordinate_unit (v : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ v)
    (ht : ringChar (KPTameCompact.O F v ⧸ KPTameCompact.p F v) ≠ 3)
    (t : actualTorus F ζ hζ v) (htc : t ∈ ((actualGoodCompactSplit F ζ hζ v ht).range.comap (actualTorus F ζ hζ v).subtype)) :
    S.borel.coordinate t ∈ (KPRamifiedBeta.unitsInclusion (LocalField F v)).range := by
  obtain ⟨k, hk⟩ := htc
  have hp : Matrix.ProjGenLinGroup.mk (KPTameCompact.inclusion F v k) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d (LocalField F v) (S.borel.coordinate t) 1) := by
    rw [← S.borel.torus_projection, S.torus_full]
    obtain ⟨r, hr⟩ := QuotientGroup.mk_surjective (t : ActualCover F ζ hζ v)
    have hpr := (S.openCell S.polarization).projection_eq r
    change S.borel.projection (QuotientGroup.mk r) = _ at hpr
    have he : S.borel.projection (t : ActualCover F ζ hζ v) =
        KPLocalSmoothRepresentation.projection F ζ hζ v (t : ActualCover F ζ hζ v) := by
      rw [← hr]
      exact hpr
    change (actualGoodCompactSplit F ζ hζ v ht) k = (t : ActualCover F ζ hζ v) at hk
    rw [he, ← hk]
    rfl
  obtain ⟨c, hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hp
  have h10 := congrArg (fun g : GL (Fin 2) (LocalField F v) => g 1 0) hc
  have h00 := congrArg (fun g : GL (Fin 2) (LocalField F v) => g 0 0) hc
  have h11 := congrArg (fun g : GL (Fin 2) (LocalField F v) => g 1 1) hc
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar, Matrix.diagonal_apply] at h10 h00 h11
  have hk10 : k 1 0 = 0 := by
    apply Subtype.ext
    simpa [KPTameCompact.inclusion, KPLocalCube.integerInclusion,
      Matrix.GeneralLinearGroup.map_apply] using h10
  have hdet : IsUnit (k 0 0 * k 1 1) := by
    simpa [Matrix.det_fin_two, hk10] using k.det.isUnit
  let a := (isUnit_of_mul_isUnit_left hdet).unit
  let b := (isUnit_of_mul_isUnit_right hdet).unit
  refine ⟨a / b, ?_⟩
  apply Units.ext
  simp only [map_div, Units.val_div_eq_div_val]
  change ((a : KPTameCompact.O F v) : LocalField F v) /
    ((b : KPTameCompact.O F v) : LocalField F v) = (S.borel.coordinate t : LocalField F v)
  rw [(isUnit_of_mul_isUnit_left hdet).unit_spec,
    (isUnit_of_mul_isUnit_right hdet).unit_spec]
  have ha : ((k 0 0 : KPTameCompact.O F v) : LocalField F v) * (c : LocalField F v) =
      (S.borel.coordinate t : LocalField F v) := by
    simpa [KPTameCompact.inclusion, KPLocalCube.integerInclusion,
      Matrix.GeneralLinearGroup.map_apply] using h00
  have hb : ((k 1 1 : KPTameCompact.O F v) : LocalField F v) * (c : LocalField F v) = 1 := by
    simpa [KPTameCompact.inclusion, KPLocalCube.integerInclusion,
      Matrix.GeneralLinearGroup.map_apply] using h11
  calc
    _ = (((k 0 0 : KPTameCompact.O F v) : LocalField F v) * (c : LocalField F v)) /
        (((k 1 1 : KPTameCompact.O F v) : LocalField F v) * (c : LocalField F v)) :=
      (mul_div_mul_right _ _ c.ne_zero).symm
    _ = _ := by rw [ha, hb, div_one]

private lemma matching_coordinate (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q)
    (a : actualTorus F ζ hζ q)
    (b : KPGlobalProductPolarizationCharacter.LocalE F ζ hζ (Sum.inr q))
    (hab : a.val = b.val) :
    S.borel.coordinate a = KPGlobalProductPolarizationCharacter.localRatio F ζ hζ (Sum.inr q) b := by
  apply pgl_diagonal_injective
  rw [← S.borel.torus_projection, S.torus_full]
  obtain ⟨r, hr⟩ := QuotientGroup.mk_surjective a.val
  have hp := (S.openCell S.polarization).projection_eq r
  change S.borel.projection (QuotientGroup.mk r) = _ at hp
  rw [← hr, hp]
  change KPLocalSmoothRepresentation.ordinaryPGLMap F q
    (KPPGLLocalCover.projection F ζ hζ (Sum.inr q) (QuotientGroup.mk r)) = _
  rw [hr, hab]
  have hs : KPPGLLocalCover.baseQuotient F (Sum.inr q)
      (KPGlobalProductPolarizationCharacter.diagonalHom F (Sum.inr q)
        (KPGlobalProductPolarizationCharacter.localRatio F ζ hζ (Sum.inr q) b)) =
      KPPGLLocalCover.projection F ζ hζ (Sum.inr q) b.val :=
    Classical.choose_spec b.property
  rw [← hs]
  rfl

theorem unramified_of_local_matching (q : HeightOneSpectrum (𝓞 F))
    (S : KPLocalExceptionalConstruction.CanonicalFiniteInducingData F ζ hζ q)
    (R : KPLocalStoneVonNeumann.Polarization S.heisenberg)
    (Q : KPGlobalProductPolarizationCharacter.LocalPolarization F ζ hζ (Sum.inr q))
    (psi : KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ (Sum.inr q)
      Q.L →ₜ* ℂˣ)
    (hg : ¬ KPAdelicCoverRestrictedProduct.Bad F q)
    (hL : Q.L = KPGlobalCubicIdelePairing.U F (Sum.inr q))
    (hcompact : ∃ ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3,
      (S.iwasawa.compact.toOpenSubgroup :
        Subgroup (KPLocalExceptionalConstruction.ActualCover F ζ hζ q)) =
        (KPLocalExceptionalConstruction.actualGoodCompactSplit F ζ hζ q ht).range)
    (hretract : ∀ b : S.borel.B,
      (b : KPLocalExceptionalConstruction.ActualCover F ζ hζ q) ∈
          S.iwasawa.compact.toOpenSubgroup →
        S.borel.retract b ∈ KPLocalGoodSphericalImage.compactTorus S.borel S.iwasawa)
    (hsubgroup : (R.L.comap S.heisenberg.π).map
        (KPLocalExceptionalConstruction.actualTorus F ζ hζ q).subtype =
      (KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ (Sum.inr q) Q.L).map
        (KPGlobalProductPolarizationCharacter.localTorus F ζ hζ (Sum.inr q)).subtype)
    (hcharacter : ∀ (a : R.L.comap S.heisenberg.π)
      (b : KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ (Sum.inr q) Q.L),
      a.val.val = b.val.val → R.ωL a = psi b)
    (htrivial : ∀ b : KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ
      (Sum.inr q) Q.L,
      b.val.val ∈ KPAdelicCoverRestrictedProduct.pglCompact F ζ hζ (Sum.inr q) →
        psi b = 1) :
    KPLocalGoodSphericalImage.UnramifiedCompactInducingData S.borel R S.iwasawa := by
  obtain ⟨ht, hcompact⟩ := hcompact
  have hcomp (t : actualTorus F ζ hζ q) :
      t ∈ KPLocalGoodSphericalImage.compactTorus S.borel S.iwasawa ↔
      t.val ∈ (actualGoodCompactSplit F ζ hζ q ht).range := by
    change (S.borel.torus t : ActualCover F ζ hζ q) ∈ S.iwasawa.compact.toOpenSubgroup ↔ _
    rw [S.torus_full]
    change t.val ∈ (S.iwasawa.compact.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ↔ _
    rw [hcompact]
  have hclass (a : R.L.comap S.heisenberg.π) :
      S.cubeClassEquiv (S.heisenberg.π a.val) ∈ Q.L := by
    have hm : a.val.val ∈ (R.L.comap S.heisenberg.π).map
        (actualTorus F ζ hζ q).subtype := ⟨a.val, a.property, rfl⟩
    rw [hsubgroup] at hm
    obtain ⟨b, hb, hab⟩ := hm
    have hc := matching_coordinate F ζ hζ q S a.val b hab.symm
    rw [S.cube_class, hc]
    exact hb
  have hunit (u : (KPTameCompact.O F q)ˣ) :
      S.heisenberg.π (diagonalLift F ζ hζ q (KPTameCompact.unitInclusion F q u)) ∈ R.L := by
    let y := KPTameCompact.unitInclusion F q u
    let b : KPGlobalProductPolarizationCharacter.LocalE F ζ hζ (Sum.inr q) :=
      ⟨KPPGLLocalCover.A F ζ hζ (Sum.inr q) y, ⟨y, rfl⟩⟩
    have hc : KPGlobalProductPolarizationCharacter.localRatio F ζ hζ (Sum.inr q) b = y := by
      exact (matching_coordinate F ζ hζ q S (diagonalLift F ζ hζ q y) b rfl).symm.trans
        (S.coordinate_lift _ _ rfl)
    have hb : b ∈ KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ (Sum.inr q) Q.L := by
      change KPGlobalProductPolarizationCharacter.localProjection F ζ hζ (Sum.inr q) b ∈ Q.L
      rw [hL]
      change KPGlobalCubicIdelePairing.localClass F (Sum.inr q)
        (KPGlobalProductPolarizationCharacter.localRatio F ζ hζ (Sum.inr q) b) ∈ _
      rw [hc]
      exact ⟨y, ⟨u, rfl⟩, rfl⟩
    have hm : b.val ∈ (KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ (Sum.inr q) Q.L).map
        (KPGlobalProductPolarizationCharacter.localTorus F ζ hζ (Sum.inr q)).subtype := ⟨b, hb, rfl⟩
    rw [← hsubgroup] at hm
    obtain ⟨a, ha, hab⟩ := hm
    have he : a = diagonalLift F ζ hζ q y := Subtype.ext hab
    change S.heisenberg.π a ∈ R.L at ha
    rw [he] at ha
    exact ha
  refine ⟨?_, ?_, ?_, hretract⟩
  · letI : (KPTameCompact.p F q).IsMaximal := IsLocalRing.maximalIdeal.isMaximal _
    letI : Field (KPTameCompact.O F q ⧸ KPTameCompact.p F q) := Ideal.Quotient.field _
    let m := Ideal.Quotient.mk (KPTameCompact.p F q)
    letI : IsLocalHom m := IsLocalHom.of_surjective m Ideal.Quotient.mk_surjective
    have hu : IsUnit (3 : KPTameCompact.O F q) := by
      apply isUnit_of_map_unit m
      apply isUnit_iff_ne_zero.mpr
      simpa only [m, map_ofNat, Nat.cast_ofNat] using
        CharP.cast_ne_zero_of_ne_of_prime (KPTameCompact.O F q ⧸ KPTameCompact.p F q) Nat.prime_three ht
    exact IsLocalRing.notMem_maximalIdeal.mpr hu
  · apply le_antisymm
    · rintro d ⟨t, ht', rfl⟩
      obtain ⟨u, hu⟩ := compact_coordinate_unit F ζ hζ q S ht t ((hcomp t).mp ht')
      have he : S.heisenberg.π t =
          S.heisenberg.π (diagonalLift F ζ hζ q (KPTameCompact.unitInclusion F q u)) := by
        apply S.cubeClassEquiv.injective
        rw [S.cube_class, S.cube_class,
          S.coordinate_lift (diagonalLift F ζ hζ q (KPTameCompact.unitInclusion F q u)) _ rfl]
        rw [← hu]
        rfl
      rw [he]
      exact hunit u
    · intro d hd
      obtain ⟨a, ha⟩ := S.heisenberg.quotient_surjective d
      have hc := hclass ⟨a, by simpa [ha] using hd⟩
      rw [hL, ha] at hc
      obtain ⟨y, ⟨u, rfl⟩, hy⟩ := hc
      refine ⟨diagonalLift F ζ hζ q (KPTameCompact.unitInclusion F q u),
        (hcomp _).mpr (unit_lift_compact F ζ hζ q ht u), ?_⟩
      apply S.cubeClassEquiv.injective
      rw [S.cube_class, S.coordinate_lift _ _ rfl]
      exact hy
  · intro u hu
    have hm : u.val.val ∈ (R.L.comap S.heisenberg.π).map
        (actualTorus F ζ hζ q).subtype := ⟨u.val, hu, rfl⟩
    rw [hsubgroup] at hm
    obtain ⟨b, hb, hbu⟩ := hm
    rw [hcharacter ⟨u.val, hu⟩ ⟨b, hb⟩ hbu.symm]
    apply htrivial
    change b.val = u.val.val at hbu
    change b.val ∈ _
    rw [hbu]
    have hc := (hcomp u.val).mp u.property
    change u.val.val ∈ KPAdelicCoverRestrictedProduct.pglCompact F ζ hζ (Sum.inr q)
    rw [KPAdelicCoverRestrictedProduct.pglCompact, KPAdelicCoverRestrictedProduct.compact,
      KPAdelicCoverRestrictedProduct.finiteCompact, dif_neg hg]
    rw [actualGoodCompactSplit, MonoidHom.range_comp] at hc
    exact hc

end
end DedekindZetaZeroFree.KPGlobalTorusFiniteStagesLocalSteps

end

section
open scoped NumberField Classical ComplexOrder
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalTorusTensorFibers
noncomputable section
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

structure RawLocalFiberData
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P) where
  canonical : ∀ q : HeightOneSpectrum (𝓞 F),
    KPLocalExceptionalConstruction.CanonicalFiniteInducingData F ζ hζ q
  polarization : ∀ q, KPLocalStoneVonNeumann.Polarization (canonical q).heisenberg
  subgroup_matches : ∀ q,
    ((polarization q).L.comap (canonical q).heisenberg.π).map
      (KPLocalExceptionalConstruction.actualTorus F ζ hζ q).subtype =
    (KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ (Sum.inr q)
      (P.localData (Sum.inr q)).L).map
      (KPGlobalProductPolarizationCharacter.localTorus F ζ hζ (Sum.inr q)).subtype
  character_matches : ∀ q
    (a : (polarization q).L.comap (canonical q).heisenberg.π)
    (b : KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ (Sum.inr q)
      (P.localData (Sum.inr q)).L),
    a.val.val = b.val.val → (polarization q).ωL a =
      KPGlobalProductPolarizationCharacter.adjustedLocalValue F ζ hζ
        P T (Sum.inr q) b
  exceptional : Finset (HeightOneSpectrum (𝓞 F))
  unramified : ∀ q, q ∉ exceptional →
    KPLocalGoodSphericalImage.UnramifiedCompactInducingData
      (canonical q).borel (polarization q) (canonical q).iwasawa
  actual_compact : ∀ q, q ∉ exceptional →
    ∃ ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3,
      ((canonical q).iwasawa.compact.toOpenSubgroup :
        Subgroup (KPLocalExceptionalConstruction.ActualCover F ζ hζ q)) =
      (KPLocalExceptionalConstruction.actualGoodCompactSplit F ζ hζ q ht).range

theorem adjustedLocalValue_preserves_center
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)
    (v : KPHilbert.Place F)
    (b : KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ v
      (P.localData v).L)
    (z : KPGlobalProductPolarizationCharacter.localCenter F ζ hζ v)
    (hbz : b.val = z.val) :
    KPGlobalProductPolarizationCharacter.adjustedLocalValue F ζ hζ P T v b =
      KPGlobalProductPolarizationCharacter.localOmega F ζ hζ v z := by
  have hz : KPGlobalProductPolarizationCharacter.localProjection F ζ hζ v b.val = 1 := by
    rw [hbz]
    exact z.property
  have hclass : (⟨KPGlobalProductPolarizationCharacter.localProjection F ζ hζ v b.val,
      b.property⟩ : (P.localData v).L) = 1 := Subtype.ext hz
  rw [KPGlobalProductPolarizationCharacter.adjustedLocalValue, hclass, map_one, mul_one]
  exact (P.localData v).extends_center b z hbz

theorem adjustedLocalValue_preserves_modulus
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)
    (v : KPHilbert.Place F)
    (b : KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ v
      (P.localData v).L) :
    ‖(KPGlobalProductPolarizationCharacter.adjustedLocalValue F ζ hζ P T v b : ℂ)‖ =
      Real.rpow (KPGlobalCenterRationalCharacter.localAbs F v
        (KPGlobalProductPolarizationCharacter.localRatio F ζ hζ v b.val)) (1 / 6 : ℝ) := by
  simp only [KPGlobalProductPolarizationCharacter.adjustedLocalValue,
    Units.val_mul, norm_mul, T.unitary, mul_one]
  exact (P.localData v).modulus b

open KPLocalStoneVonNeumann

theorem maximal_abelian_image_isotropic
    {H D : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CommGroup D] [Finite D] (U : LocalHeisenbergData H D)
    (A : Subgroup H) (hA : KPLocalPolarization.IsMaximalAbelian A)
    (hCA : U.C ≤ A) :
    FinitePolarization.IsMaximalIsotropic U.pairing (A.map U.π) ∧
      (A.map U.π).comap U.π = A := by
  have hpre : (A.map U.π).comap U.π = A := by
    rw [Subgroup.comap_map_eq, U.quotient_kernel, sup_eq_left.mpr hCA]
  refine ⟨⟨?_, ?_⟩, hpre⟩
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.mp hy
    exact (U.detects_commutation a b).mp (hA.1 a ha b hb)
  · intro N hN hNI
    have hAN : A ≤ N.comap U.π := by
      rw [← hpre]
      exact Subgroup.comap_mono hN
    have he : N.comap U.π = A := hA.2 _ hAN (by
      intro x hx y hy
      exact (U.detects_commutation x y).mpr (hNI _ hx _ hy))
    apply le_antisymm ?_ hN
    intro d hd
    obtain ⟨x, rfl⟩ := U.quotient_surjective d
    exact Subgroup.mem_map.mpr ⟨x, (show x ∈ A from he ▸ hd), rfl⟩

theorem polarization_matching_maximal_abelian
    {H D : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CommGroup D] [Finite D] (U : LocalHeisenbergData H D)
    (A : Subgroup H) (hA : KPLocalPolarization.IsMaximalAbelian A)
    (hCA : U.C ≤ A) (χ : A →ₜ* ℂˣ)
    (hχ : ∀ a : A, ∀ ha : (a : H) ∈ U.C,
      χ a = U.ω ⟨(a : H), ha⟩) :
    ∃ P : Polarization U, P.L.comap U.π = A ∧
      ∀ (a : P.L.comap U.π) (b : A), a.val = b.val → P.ωL a = χ b := by
  obtain ⟨hL, hpre⟩ := maximal_abelian_image_isotropic U A hA hCA
  let e : (A.map U.π).comap U.π →* A :=
    { toFun := fun a => ⟨a.val, (le_of_eq hpre) a.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have he : Continuous e := continuous_subtype_val.subtype_mk _
  let χL : (A.map U.π).comap U.π →ₜ* ℂˣ :=
    χ.comp ⟨e, he⟩
  let P : Polarization U :=
    { L := A.map U.π
      maximal := hL
      ωL := χL
      extends_center := fun a ha => hχ (e a) ha }
  refine ⟨P, hpre, ?_⟩
  intro a b hab
  change χ (e a) = χ b
  exact congrArg χ (Subtype.ext hab)

end
end DedekindZetaZeroFree.KPGlobalTorusTensorFibers

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.RestrictedScalarEvaluations
section







open scoped NumberField Classical ComplexOrder
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalTorusTensorFibers
noncomputable section
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
variable (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)

structure RawLocalScalarData extends RawLocalFiberData F ζ hζ P T where
  reference : ∀ q, KPLocalStoneVonNeumann.InducedModule (polarization q)
  reference_formula : ∀ q t, (reference q).val t =
    if h : (canonical q).heisenberg.π t ∈ (polarization q).L then
      ((polarization q).ωL ⟨t, h⟩ : ℂ) else 0
  evaluation : ∀ q, KPLocalStoneVonNeumann.InducedModule (polarization q) →
    KPLocalExceptionalConstruction.actualTorus F ζ hζ q → ℂ
  evaluation_formula : ∀ q f t, evaluation q f t =
    f.val t / (Real.rpow
      (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
        ((canonical q).borel.coordinate t)) (1 / 6 : ℝ) : ℂ)

theorem restricted_local_evaluations_finite_support
    (C : RawLocalScalarData F ζ hζ P T)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S)
    (f : ∀ q : S, KPLocalStoneVonNeumann.InducedModule (C.polarization q))
    (raw : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (ht : ∀ q, (t q).val =
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q))) :
    Function.HasFiniteMulSupport (fun q => C.evaluation q
      (if h : q ∈ S then f ⟨q, h⟩ else C.reference q) (t q)) := by
  classical
  have hrfin := Filter.eventually_cofinite.mp raw.eventually
  have hr : ∀ᶠ q : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      raw (Sum.inr q) ∈ KPAdelicCoverRestrictedProduct.compact F ζ hζ (Sum.inr q) := by
    apply Filter.eventually_cofinite.mpr
    exact hrfin.preimage_embedding ⟨Sum.inr, Sum.inr_injective⟩
  have hb := (KPAdelicCoverRestrictedProduct.bad_finite F).eventually_cofinite_notMem
  have heval : ∀ᶠ q in Filter.cofinite, C.evaluation q
      (if h : q ∈ S then f ⟨q, h⟩ else C.reference q) (t q) = 1 := by
    filter_upwards [hr, hb, S.eventually_cofinite_notMem] with q hraw hbad hq
    have hqe : q ∉ C.exceptional := fun h => hq (hS h)
    obtain ⟨htame, hcompact⟩ := C.actual_compact q hqe
    have hmem : (t q : KPLocalExceptionalConstruction.ActualCover F ζ hζ q) ∈
        (C.canonical q).iwasawa.compact.toOpenSubgroup := by
      change (t q : KPLocalExceptionalConstruction.ActualCover F ζ hζ q) ∈
        ((C.canonical q).iwasawa.compact.toOpenSubgroup : Subgroup _)
      rw [hcompact]
      change raw (Sum.inr q) ∈ KPAdelicCoverRestrictedProduct.finiteCompact F ζ hζ q at hraw
      simp only [KPAdelicCoverRestrictedProduct.finiteCompact, dif_neg hbad] at hraw
      obtain ⟨k, hk⟩ := hraw
      refine ⟨k, ?_⟩
      rw [KPLocalExceptionalConstruction.actualGoodCompactSplit, MonoidHom.comp_apply, hk]
      exact (ht q).symm
    let A := (C.canonical q).borel
    let I := (C.canonical q).iwasawa
    have hj : t q ∈ KPLocalGoodSphericalImage.compactTorus A I := by
      change (A.torus (t q) : KPLocalExceptionalConstruction.ActualCover F ζ hζ q) ∈
        I.compact.toOpenSubgroup
      rw [(C.canonical q).torus_full]
      exact hmem
    have hu := C.unramified q hqe
    have hpol : (C.canonical q).heisenberg.π (t q) ∈ (C.polarization q).L := by
      rw [← hu.polarization_image]
      exact Subgroup.mem_map.mpr ⟨t q, hj, rfl⟩
    have href : (C.reference q).val (t q) = 1 := by
      rw [C.reference_formula, dif_pos hpol]
      exact congrArg (fun u : ℂˣ => (u : ℂ)) (hu.character_trivial ⟨t q, hj⟩ hpol)
    have hnorm : KPLocalPrincipalSeries.localAbs (q.adicCompletion F)
        (A.coordinate (t q)) = 1 := by
      have h := I.intersection_norm (A.torus (t q)) (by
        rw [(C.canonical q).torus_full]; exact hmem)
      change KPLocalPrincipalSeries.localAbs (q.adicCompletion F)
        (A.coordinate (A.retract (A.torus (t q)))) = 1 at h
      simpa only [A.retract_torus] using h
    have hdenom : (Real.rpow
        (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
          (A.coordinate (t q))) (1 / 6 : ℝ) : ℂ) = 1 := by
      have h := congrArg (fun u : ℂˣ => (u : ℂ))
        (ProductPolarization.fullnorm_bridgefinite F q (A.coordinate (t q)))
      simpa [KPGlobalCenterRationalCharacter.positiveComplex,
        KPGlobalCenterRationalCharacter.sixthPower, ActualFiniteTorus.normUnit,
        KPLocalPrincipalSeries.normPower, hnorm, NNReal.coe_rpow] using h
    rw [dif_neg hq, C.evaluation_formula, href]
    rw [show (C.canonical q).borel.coordinate (t q) = A.coordinate (t q) from rfl,
      hdenom, div_one]
  exact Filter.eventually_cofinite.mp heval
end
end DedekindZetaZeroFree.KPGlobalTorusTensorFibers

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.ProductScalarDescent
section






open scoped NumberField Classical ComplexOrder
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalTorusTensorFibers
noncomputable section
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
variable (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)

def RawUnitProductModel (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ) : Prop :=
  Q.H = KPGlobalProductPolarizationCharacter.B F ζ hζ P ∧
  ∀ (r : Q.H) (s : KPGlobalProductPolarizationCharacter.B F ζ hζ P), r.val = s.val →
    Q.character r = KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T s /
      KPGlobalCenterRationalCharacter.positiveComplex
        (KPGlobalCenterRationalCharacter.nu F ζ hζ s.val)

def RawPureScalarFormula
    (C : RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (f : ∀ q : S, KPLocalStoneVonNeumann.InducedModule (C.polarization q))
    (v : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ Q) : Prop :=
  ∀ (raw : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (g : KPGlobalTorusFunctionData.E F ζ hζ),
    (∀ w : InfinitePlace F, raw (Sum.inl w) = 1) →
    (∀ q, (t q).val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q))) →
    KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ raw) = g.val →
    v.val g = ∏ᶠ q, C.evaluation q
      (if h : q ∈ S then f ⟨q, h⟩ else C.reference q) (t q)

theorem raw_local_denominator_mul
    (C : RawLocalScalarData F ζ hζ P T) (q : HeightOneSpectrum (𝓞 F))
    (a t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q) :
    (Real.rpow (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
      ((C.canonical q).borel.coordinate (a * t))) (1 / 6 : ℝ) : ℂ) =
    (Real.rpow (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
      ((C.canonical q).borel.coordinate a)) (1 / 6 : ℝ) : ℂ) *
    (Real.rpow (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
      ((C.canonical q).borel.coordinate t)) (1 / 6 : ℝ) : ℂ) := by
  rw [map_mul]
  have habs : (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
      ((C.canonical q).borel.coordinate a * (C.canonical q).borel.coordinate t) : ℝ) =
      (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
        ((C.canonical q).borel.coordinate a) : ℝ) *
      (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
        ((C.canonical q).borel.coordinate t) : ℝ) := by
    change ‖((↑((C.canonical q).borel.coordinate a) : q.adicCompletion F) *
      (↑((C.canonical q).borel.coordinate t) : q.adicCompletion F))‖ = _
    exact norm_mul _ _
  rw [habs, ← Complex.ofReal_mul]
  congr 1
  exact Real.mul_rpow
    (by exact_mod_cast (KPGlobalCenterRationalCharacter.localAbs_pos F (Sum.inr q)
      ((C.canonical q).borel.coordinate a)).le)
    (by exact_mod_cast (KPGlobalCenterRationalCharacter.localAbs_pos F (Sum.inr q)
      ((C.canonical q).borel.coordinate t)).le)

theorem raw_local_evaluation_covariance
    (C : RawLocalScalarData F ζ hζ P T) (q : HeightOneSpectrum (𝓞 F))
    (a : (C.polarization q).L.comap (C.canonical q).heisenberg.π)
    (f : KPLocalStoneVonNeumann.InducedModule (C.polarization q))
    (t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q) :
    C.evaluation q f (a.val * t) =
      ((C.polarization q).ωL a : ℂ) /
        (Real.rpow (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
          ((C.canonical q).borel.coordinate a.val)) (1 / 6 : ℝ) : ℂ) *
      C.evaluation q f t := by
  rw [C.evaluation_formula, C.evaluation_formula, f.property a t,
    raw_local_denominator_mul F ζ hζ P T C q a.val t]
  change ((C.polarization q).ωL a : ℂ) * f.val t / _ = _
  ring

theorem raw_local_polarization_lift
    (C : RawLocalScalarData F ζ hζ P T)
    (x : KPGlobalProductPolarizationCharacter.rawB F ζ hζ P)
    (q : HeightOneSpectrum (𝓞 F)) :
    ∃ a : (C.polarization q).L.comap (C.canonical q).heisenberg.π,
      a.val.val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (x.val (Sum.inr q)) := by
  obtain ⟨b, hb⟩ := KPGlobalProductPolarizationCharacter.raw_coordinate_mem F ζ hζ P x (Sum.inr q)
  have hmem : b.val.val ∈
      ((C.polarization q).L.comap (C.canonical q).heisenberg.π).map
        (KPLocalExceptionalConstruction.actualTorus F ζ hζ q).subtype := by
    rw [C.subgroup_matches]
    exact Subgroup.mem_map.mpr ⟨b.val, b.property, rfl⟩
  obtain ⟨a, ha, hab⟩ := Subgroup.mem_map.mp hmem
  exact ⟨⟨a, ha⟩, hab.trans hb⟩

theorem raw_pure_product_covariance
    (C : RawLocalScalarData F ζ hζ P T)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S)
    (f : ∀ q : S, KPLocalStoneVonNeumann.InducedModule (C.polarization q))
    (rawA raw : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
    (a : ∀ q, (C.polarization q).L.comap (C.canonical q).heisenberg.π)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (ha : ∀ q, (a q).val.val =
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (rawA (Sum.inr q)))
    (ht : ∀ q, (t q).val =
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q))) :
    (∏ᶠ q, C.evaluation q
      (if h : q ∈ S then f ⟨q, h⟩ else C.reference q) ((a q).val * t q)) =
    (∏ᶠ q, C.evaluation q (C.reference q) (a q).val) *
    (∏ᶠ q, C.evaluation q
      (if h : q ∈ S then f ⟨q, h⟩ else C.reference q) (t q)) := by
  have href : ∀ q, C.evaluation q (C.reference q) (a q).val =
      ((C.polarization q).ωL (a q) : ℂ) /
        (Real.rpow (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
          ((C.canonical q).borel.coordinate (a q).val)) (1 / 6 : ℝ) : ℂ) := by
    intro q
    have hmem : (C.canonical q).heisenberg.π (a q).val ∈ (C.polarization q).L :=
      (a q).property
    rw [C.evaluation_formula, C.reference_formula, dif_pos hmem]
  have hvalues : ∀ q, C.evaluation q
      (if h : q ∈ S then f ⟨q, h⟩ else C.reference q) ((a q).val * t q) =
      C.evaluation q (C.reference q) (a q).val * C.evaluation q
        (if h : q ∈ S then f ⟨q, h⟩ else C.reference q) (t q) := by
    intro q
    rw [raw_local_evaluation_covariance F ζ hζ P T C q, href]
  simp only [hvalues]
  apply finprod_mul_distrib
  · have hfin := restricted_local_evaluations_finite_support F ζ hζ P T C
      S hS (fun q => C.reference q) rawA (fun q => (a q).val) ha
    have heq : (fun q => C.evaluation q
        (if _h : q ∈ S then C.reference q else C.reference q) (a q).val) =
        (fun q => C.evaluation q (C.reference q) (a q).val) := by
      funext q
      split_ifs <;> rfl
    rw [heq] at hfin
    exact hfin
  · exact restricted_local_evaluations_finite_support F ζ hζ P T C S hS f raw t ht

theorem raw_local_central_denominator
    (C : RawLocalScalarData F ζ hζ P T) (q : HeightOneSpectrum (𝓞 F))
    (e : rootsOfUnity 3 F) :
    (Real.rpow (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
      ((C.canonical q).borel.coordinate ((C.canonical q).central e).val))
      (1 / 6 : ℝ) : ℂ) = 1 := by
  have he : e ^ 3 = 1 := Subtype.ext ((mem_rootsOfUnity 3 e.val).mp e.property)
  have hy : ((C.canonical q).borel.coordinate ((C.canonical q).central e).val) ^ 3 = 1 := by
    rw [← map_pow, ← Subgroup.coe_pow, ← map_pow, he, map_one, Subgroup.coe_one, map_one]
  have hnorm : ‖(↑((C.canonical q).borel.coordinate
      ((C.canonical q).central e).val) : q.adicCompletion F)‖ = 1 := by
    have hp : ‖(↑((C.canonical q).borel.coordinate
        ((C.canonical q).central e).val) : q.adicCompletion F)‖ ^ 3 = 1 := by
      have hv := congrArg (fun u : (q.adicCompletion F)ˣ => ‖(u : q.adicCompletion F)‖) hy
      simpa only [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] using hv
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num : (3 : ℕ) ≠ 0)).mp hp
  have hAbs : (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
      ((C.canonical q).borel.coordinate ((C.canonical q).central e).val) : ℝ) = 1 := hnorm
  rw [hAbs]
  simp

theorem raw_local_central_evaluation_covariance
    (C : RawLocalScalarData F ζ hζ P T) (q : HeightOneSpectrum (𝓞 F))
    (e : rootsOfUnity 3 F)
    (f : KPLocalStoneVonNeumann.InducedModule (C.polarization q))
    (t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q) :
    C.evaluation q f (((C.canonical q).central e).val * t) =
      (KPLocalExceptionalConstruction.ordinaryIota F ζ hζ e : ℂ) * C.evaluation q f t := by
  have hker : (C.canonical q).heisenberg.π ((C.canonical q).central e).val = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [(C.canonical q).heisenberg.quotient_kernel]
    exact ((C.canonical q).central e).property
  let a : (C.polarization q).L.comap (C.canonical q).heisenberg.π :=
    ⟨((C.canonical q).central e).val, by
      change (C.canonical q).heisenberg.π ((C.canonical q).central e).val ∈ (C.polarization q).L
      rw [hker]
      exact (C.polarization q).L.one_mem⟩
  rw [show ((C.canonical q).central e).val = a.val from rfl,
    raw_local_evaluation_covariance F ζ hζ P T C q a f t,
    (C.polarization q).extends_center a ((C.canonical q).central e).property]
  change ((C.canonical q).heisenberg.ω ((C.canonical q).central e) : ℂ) / _ * _ = _
  rw [(C.canonical q).central_character,
    raw_local_central_denominator F ζ hζ P T C q e, div_one]

private theorem finprod_finite_places {M : Type*} [CommMonoid M]
    (z : KPHilbert.Place F → M) (hz : ∀ w : InfinitePlace F, z (Sum.inl w) = 1) :
    (∏ᶠ v, z v) = ∏ᶠ q, z (Sum.inr q) := by
  classical
  calc
    (∏ᶠ v, z v) = ∏ᶠ v, if h : v ∈ Set.range (Sum.inr :
        HeightOneSpectrum (𝓞 F) → KPHilbert.Place F) then
        z (Sum.inr (Classical.choose h)) else 1 := by
      apply finprod_congr
      intro v
      split_ifs with h
      · rw [Classical.choose_spec h]
      · cases v with
        | inl w => exact hz w
        | inr q => exact (h ⟨q, rfl⟩).elim
    _ = ∏ᶠ q, z (Sum.inr q) := finprod_emb_domain'
      (Sum.inr_injective : Function.Injective (Sum.inr :
        HeightOneSpectrum (𝓞 F) → KPHilbert.Place F)) (fun q => z (Sum.inr q))

theorem raw_pure_product_product_one_invariant
    (C : RawLocalScalarData F ζ hζ P T)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S)
    (f : ∀ q : S, KPLocalStoneVonNeumann.InducedModule (C.polarization q))
    (raw : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
    (e : KPAdelicCoverRestrictedProduct.CentralTuples F)
    (he : KPAdelicCoverRestrictedProduct.centralProduct F e = 1)
    (heinf : ∀ w : InfinitePlace F, e (Sum.inl w) = 1)
    (t t' : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (ht : ∀ q, (t q).val =
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q)))
    (ht' : ∀ q, (t' q).val =
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
        ((KPAdelicCoverRestrictedProduct.centralTupleMap F ζ hζ e * raw) (Sum.inr q))) :
    (∏ᶠ q, C.evaluation q
      (if h : q ∈ S then f ⟨q, h⟩ else C.reference q) (t' q)) =
    (∏ᶠ q, C.evaluation q
      (if h : q ∈ S then f ⟨q, h⟩ else C.reference q) (t q)) := by
  have hefin : Function.HasFiniteMulSupport (fun q => e (Sum.inr q)) :=
    (KPAdelicCoverRestrictedProduct.centralTuples_finiteSupport F e).preimage_embedding
      ⟨Sum.inr, Sum.inr_injective⟩
  let χ : rootsOfUnity 3 F →* ℂ :=
    (Units.coeHom ℂ).comp (KPLocalExceptionalConstruction.ordinaryIota F ζ hζ)
  have hχ : Function.HasFiniteMulSupport (fun q => χ (e (Sum.inr q))) :=
    hefin.comp χ.map_one
  have hval : ∀ q, C.evaluation q
      (if h : q ∈ S then f ⟨q, h⟩ else C.reference q) (t' q) =
      χ (e (Sum.inr q)) * C.evaluation q
        (if h : q ∈ S then f ⟨q, h⟩ else C.reference q) (t q) := by
    intro q
    have htq : t' q = ((C.canonical q).central (e (Sum.inr q))).val * t q := by
      apply Subtype.ext
      rw [ht']
      change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
        (KPLocalCover.centralInjection F ζ hζ (Sum.inr q) (e (Sum.inr q)) *
          raw (Sum.inr q)) = _
      rw [map_mul, ← ht]
      change KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) (e (Sum.inr q)) *
        (t q).val = _
      rw [← (C.canonical q).central_actual]
      rfl
    rw [htq]
    exact raw_local_central_evaluation_covariance F ζ hζ P T C q (e (Sum.inr q)) _ _
  simp only [hval]
  rw [finprod_mul_distrib hχ
    (restricted_local_evaluations_finite_support F ζ hζ P T C S hS f raw t ht),
    ← χ.map_finprod hefin]
  have hep : (∏ᶠ q, e (Sum.inr q)) = 1 := by
    rw [← finprod_finite_places F (fun v => e v) heinf]
    exact he
  rw [hep, map_one, one_mul]

theorem raw_pure_product_quotient_independent
    (C : RawLocalScalarData F ζ hζ P T)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S)
    (f : ∀ q : S, KPLocalStoneVonNeumann.InducedModule (C.polarization q))
    (raw raw' : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
    (t t' : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (hinf : ∀ w : InfinitePlace F, raw (Sum.inl w) = 1)
    (hinf' : ∀ w : InfinitePlace F, raw' (Sum.inl w) = 1)
    (ht : ∀ q, (t q).val =
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q)))
    (ht' : ∀ q, (t' q).val =
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw' (Sum.inr q)))
    (hquot : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ raw) =
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ raw')) :
    (∏ᶠ q, C.evaluation q
      (if h : q ∈ S then f ⟨q, h⟩ else C.reference q) (t q)) =
    (∏ᶠ q, C.evaluation q
      (if h : q ∈ S then f ⟨q, h⟩ else C.reference q) (t' q)) := by
  let A := KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ
  let π := KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
  have hd : π (A (raw'⁻¹ * raw)) = 1 := by
    rw [map_mul, map_inv, map_mul, map_inv]
    change (π (A raw'))⁻¹ * π (A raw) = 1
    rw [hquot, inv_mul_cancel]
  obtain ⟨u, hu⟩ := (QuotientGroup.eq_one_iff _).mp hd
  let s := KPAdelicCoverRestrictedProduct.scalarTuple F ζ hζ u
  let k := raw'⁻¹ * raw * s⁻¹
  have hk : k ∈ KPAdelicCoverRestrictedProduct.M F ζ hζ := by
    apply (QuotientGroup.eq_one_iff _).mp
    change A k = 1
    dsimp only [k]
    rw [map_mul, map_inv]
    change A (raw'⁻¹ * raw) * (KPAdelicCoverRestrictedProduct.scalarHom F ζ hζ u)⁻¹ = 1
    rw [← hu, mul_inv_cancel]
  obtain ⟨e, he, hek⟩ := Subgroup.mem_map.mp hk
  have hcomm : Commute k raw' := by
    exact (Subgroup.mem_center_iff.mp
      (KPAdelicCoverRestrictedProduct.M_central F ζ hζ hk) raw').symm
  have hraw : raw = KPAdelicCoverRestrictedProduct.centralTupleMap F ζ hζ e * (raw' * s) := by
    rw [hek]
    change raw = k * (raw' * s)
    rw [← mul_assoc, hcomm.eq, mul_assoc]
    dsimp only [k]
    group
  have hs : ∀ v : KPHilbert.Place F,
      KPPGLLocalCover.coverQuotient F ζ hζ v (s v) = 1 := by
    intro v
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨Units.map (KPAdelicCoverRestrictedProduct.adeleEval F v) u, rfl⟩
  have heinf : ∀ w : InfinitePlace F, e (Sum.inl w) = 1 := by
    intro w
    have hw := congrArg (fun x : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ =>
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w) (x (Sum.inl w))) hraw
    rw [hinf] at hw
    change 1 = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w)
      (KPLocalCover.centralInjection F ζ hζ (Sum.inl w) (e (Sum.inl w)) *
        (raw' (Sum.inl w) * s (Sum.inl w))) at hw
    rw [map_mul, map_mul, hinf', map_one, hs, one_mul, mul_one] at hw
    apply KPPGLLocalCover.centralInjection_injective F ζ hζ (Sum.inl w)
    change KPPGLLocalCover.centralInjection F ζ hζ (Sum.inl w) (e (Sum.inl w)) = _
    rw [map_one]
    exact hw.symm
  have htbase : ∀ q, (t' q).val =
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) ((raw' * s) (Sum.inr q)) := by
    intro q
    change (t' q).val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (raw' (Sum.inr q) * s (Sum.inr q))
    rw [map_mul, hs, mul_one, ht']
  apply raw_pure_product_product_one_invariant F ζ hζ P T C S hS f
    (raw' * s) e he heinf t' t htbase
  intro q
  rw [← hraw]
  exact ht q

theorem raw_pure_product_function_descent
    (C : RawLocalScalarData F ζ hζ P T)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S)
    (f : ∀ q : S, KPLocalStoneVonNeumann.InducedModule (C.polarization q)) :
    ∃ w : KPGlobalTorusFunctionData.E F ζ hζ → ℂ,
      ∀ (raw : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
        (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
        (g : KPGlobalTorusFunctionData.E F ζ hζ),
        (∀ w : InfinitePlace F, raw (Sum.inl w) = 1) →
        (∀ q, (t q).val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q))) →
        KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
          (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ raw) = g.val →
        w g = ∏ᶠ q, C.evaluation q
          (if h : q ∈ S then f ⟨q, h⟩ else C.reference q) (t q) := by
  let R (g : KPGlobalTorusFunctionData.E F ζ hζ) : Prop :=
    ∃ (raw : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
      (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q),
      (∀ w : InfinitePlace F, raw (Sum.inl w) = 1) ∧
      (∀ q, (t q).val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q))) ∧
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ raw) = g.val
  let w (g : KPGlobalTorusFunctionData.E F ζ hζ) : ℂ :=
    if h : R g then
      ∏ᶠ q, C.evaluation q
        (if hq : q ∈ S then f ⟨q, hq⟩ else C.reference q)
        (Classical.choose (Classical.choose_spec h) q)
    else 0
  refine ⟨w, ?_⟩
  intro raw t g hinf ht hg
  have hR : R g := ⟨raw, t, hinf, ht, hg⟩
  dsimp only [w]
  rw [dif_pos hR]
  obtain ⟨hinf', ht', hg'⟩ := Classical.choose_spec (Classical.choose_spec hR)
  exact raw_pure_product_quotient_independent F ζ hζ P T C S hS f
    (Classical.choose hR) raw (Classical.choose (Classical.choose_spec hR)) t
    hinf' hinf ht' ht (hg'.trans hg.symm)

theorem raw_local_coordinate_norm_matches
    (C : RawLocalScalarData F ζ hζ P T) (q : HeightOneSpectrum (𝓞 F))
    (a : KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (b : KPGlobalProductPolarizationCharacter.LocalE F ζ hζ (Sum.inr q))
    (hab : a.val = b.val) :
    KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
      ((C.canonical q).borel.coordinate a) =
    KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
      (KPGlobalProductPolarizationCharacter.localRatio F ζ hζ (Sum.inr q) b) := by
  letI : (KPPGLLocalCover.scalarSubgroup F (Sum.inr q)).Normal :=
    KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr q)
  let y := ActualFiniteTorus.coordinate F ζ hζ q a
  let e := ActualFiniteTorus.sheet F ζ hζ q a
  have hn : a.val = KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e *
      KPPGLLocalCover.A F ζ hζ (Sum.inr q) y :=
    (ActualFiniteTorus.actual_torus_normal_form F ζ hζ q).2.2.1 a
  let z := ((C.canonical q).central e).val
  have hz : z.val = KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e :=
    (C.canonical q).central_actual e
  have hx : (z⁻¹ * a).val = KPPGLLocalCover.A F ζ hζ (Sum.inr q) y := by
    change z.val⁻¹ * a.val = _
    rw [hn, hz, inv_mul_cancel_left]
  have hc : (C.canonical q).borel.coordinate a =
      (C.canonical q).borel.coordinate z * y := by
    rw [← (C.canonical q).coordinate_lift (z⁻¹ * a) y hx, map_mul, map_inv]
    simp
  have he : e ^ 3 = 1 := Subtype.ext ((mem_rootsOfUnity 3 e.val).mp e.property)
  have hzpow : ((C.canonical q).borel.coordinate z) ^ 3 = 1 := by
    dsimp only [z]
    rw [← map_pow, ← Subgroup.coe_pow, ← map_pow, he, map_one, Subgroup.coe_one, map_one]
  have hzn : ‖(↑((C.canonical q).borel.coordinate z) : q.adicCompletion F)‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num : (3 : ℕ) ≠ 0)).mp
    have hv := congrArg (fun u : (q.adicCompletion F)ˣ => ‖(u : q.adicCompletion F)‖) hzpow
    simpa only [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] using hv
  have hy : y = KPGlobalProductPolarizationCharacter.localRatio F ζ hζ (Sum.inr q) b := by
    apply ProductPolarization.baseQuotient_diagonalHom_injective F (Sum.inr q)
    have hp := ProductPolarization.localRatioValue_spec F ζ hζ (Sum.inr q) b
    rw [← hab, hn, map_mul] at hp
    have hcentral : KPPGLLocalCover.projection F ζ hζ (Sum.inr q)
        (KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e) = 1 := by
      apply MonoidHom.mem_ker.mp
      rw [← KPPGLLocalCover.range_centralInjection_eq_ker_projection]
      exact ⟨e, rfl⟩
    rw [hcentral, one_mul] at hp
    exact hp.symm
  apply NNReal.eq
  change ‖(↑((C.canonical q).borel.coordinate a) : q.adicCompletion F)‖ = _
  rw [hc, Units.val_mul, norm_mul, hzn, one_mul, hy]
  rfl

theorem raw_local_denominator_eq_adjusted_norm
    (C : RawLocalScalarData F ζ hζ P T) (q : HeightOneSpectrum (𝓞 F))
    (a : (C.polarization q).L.comap (C.canonical q).heisenberg.π)
    (b : KPGlobalProductPolarizationCharacter.localPreimage F ζ hζ (Sum.inr q)
      (P.localData (Sum.inr q)).L) (hab : a.val.val = b.val.val) :
    Real.rpow (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
      ((C.canonical q).borel.coordinate a.val)) (1 / 6 : ℝ) =
    ‖(KPGlobalProductPolarizationCharacter.adjustedLocalValue F ζ hζ P T (Sum.inr q) b : ℂ)‖ := by
  rw [raw_local_coordinate_norm_matches F ζ hζ P T C q a.val b.val hab]
  exact (adjustedLocalValue_preserves_modulus F ζ hζ P T (Sum.inr q) b).symm

theorem raw_reference_product_character
    (C : RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : RawUnitProductModel F ζ hζ P T Q)
    (x : KPGlobalProductPolarizationCharacter.rawB F ζ hζ P)
    (h : Q.H)
    (a : ∀ q, (C.polarization q).L.comap (C.canonical q).heisenberg.π)
    (ha : ∀ q, (a q).val.val =
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (x.val (Sum.inr q)))
    (hinf : ∀ w : InfinitePlace F, x.val (Sum.inl w) = 1)
    (hx : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) = h.val.val) :
    (∏ᶠ q, C.evaluation q (C.reference q) (a q).val) = (Q.character h : ℂ) := by
  let b : KPGlobalProductPolarizationCharacter.B F ζ hζ P :=
    ⟨h.val, hQ.1 ▸ h.property⟩
  let z (v : KPHilbert.Place F) := KPGlobalProductPolarizationCharacter.adjustedLocalValue
    F ζ hζ P T v (KPGlobalProductPolarizationCharacter.rawCoordinate F ζ hζ P x v)
  have hzfin := KPGlobalProductPolarizationCharacter.rawProduct_finiteSupport F ζ hζ P T x
  have hbval : ∀ v, (KPGlobalProductPolarizationCharacter.rawCoordinate F ζ hζ P x v).val.val =
      KPPGLLocalCover.coverQuotient F ζ hζ v (x.val v) := by
    intro v
    exact Classical.choose_spec
      (KPGlobalProductPolarizationCharacter.raw_coordinate_mem F ζ hζ P x v)
  have hzinf : ∀ w : InfinitePlace F, z (Sum.inl w) = 1 := by
    intro w
    have hbone : KPGlobalProductPolarizationCharacter.rawCoordinate F ζ hζ P x (Sum.inl w) = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      rw [hbval, hinf, map_one]
      rfl
    dsimp only [z]
    rw [hbone]
    simp only [KPGlobalProductPolarizationCharacter.adjustedLocalValue, map_one, one_mul]
    rw [T.complex_unchanged]
    rfl
  have hzqfin : Function.HasFiniteMulSupport (fun q => z (Sum.inr q)) :=
    hzfin.preimage_embedding ⟨Sum.inr, Sum.inr_injective⟩
  have heval : ∀ q, C.evaluation q (C.reference q) (a q).val =
      (z (Sum.inr q) : ℂ) / (‖(z (Sum.inr q) : ℂ)‖ : ℂ) := by
    intro q
    have hab := (ha q).trans (hbval (Sum.inr q)).symm
    have hmem : (C.canonical q).heisenberg.π (a q).val ∈ (C.polarization q).L :=
      (a q).property
    rw [C.evaluation_formula, C.reference_formula, dif_pos hmem,
      C.character_matches q (a q) _ hab,
      raw_local_denominator_eq_adjusted_norm F ζ hζ P T C q (a q) _ hab]
  let χ : ℂˣ →* ℂ := Units.coeHom ℂ
  let nχ : ℂˣ →* ℂ :=
    (Complex.ofRealHom.toMonoidHom).comp ((normHom : ℂ →*₀ ℝ).toMonoidHom.comp χ)
  have hχfin : Function.HasFiniteMulSupport (fun q => (z (Sum.inr q) : ℂ)) :=
    hzqfin.comp χ.map_one
  have hnfin : Function.HasFiniteMulSupport (fun q => (‖(z (Sum.inr q) : ℂ)‖ : ℂ)) :=
    hzqfin.comp nχ.map_one
  simp only [heval]
  rw [finprod_div_distrib hχfin hnfin]
  change (∏ᶠ q, χ (z (Sum.inr q))) / (∏ᶠ q, nχ (z (Sum.inr q))) = _
  rw [← χ.map_finprod hzqfin, ← nχ.map_finprod hzqfin]
  have hprod : (∏ᶠ q, z (Sum.inr q)) = KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T b := by
    rw [← finprod_finite_places F z hzinf]
    exact (KPGlobalProductPolarizationCharacter.lambdaB_raw_formula F ζ hζ P T b x hx).symm
  rw [hprod]
  change (KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T b : ℂ) /
    (‖(KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T b : ℂ)‖ : ℂ) = _
  rw [KPGlobalProductPolarizationCharacter.lambdaB_norm, hQ.2 h b rfl]
  simp [Units.val_div_eq_div_val, KPGlobalCenterRationalCharacter.positiveComplex]

 def covarianceExtension {G : Type*} [Group G] (H S : Subgroup G)
    (χ : H →* ℂˣ) (f : S → ℂ) (g : G) : ℂ :=
  if hg : ∃ (h : H) (x : S), g = h.val * x.val then
    (χ (Classical.choose hg) : ℂ) * f (Classical.choose (Classical.choose_spec hg))
  else 0

private theorem covarianceExtension_formula {G : Type*} [Group G] (H S : Subgroup G)
    (χ : H →* ℂˣ) (f : S → ℂ)
    (hf : ∀ (h : H.comap S.subtype) (x : S),
      f (h.val * x) = (χ ⟨h.val.val, h.property⟩ : ℂ) * f x)
    (h : H) (x : S) : covarianceExtension H S χ f (h.val * x.val) = (χ h : ℂ) * f x := by
  have hg : ∃ (a : H) (y : S), h.val * x.val = a.val * y.val := ⟨h, x, rfl⟩
  rw [covarianceExtension, dif_pos hg]
  let a := Classical.choose hg
  let y := Classical.choose (Classical.choose_spec hg)
  have he : h.val * x.val = a.val * y.val := Classical.choose_spec (Classical.choose_spec hg)
  have hk : a.val⁻¹ * h.val = y.val * x.val⁻¹ := by
    have hh := congrArg (fun g => a.val⁻¹ * g * x.val⁻¹) he
    simpa only [mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left] using hh
  let k : H.comap S.subtype := ⟨⟨a.val⁻¹ * h.val, hk ▸ S.mul_mem y.property (S.inv_mem x.property)⟩,
    H.mul_mem (H.inv_mem a.property) h.property⟩
  have hy : k.val * x = y := by
    apply Subtype.ext
    change (a.val⁻¹ * h.val) * x.val = y.val
    rw [hk, mul_assoc, inv_mul_cancel, mul_one]
  have hh : (⟨k.val.val, k.property⟩ : H) = a⁻¹ * h := rfl
  have hv := hf k x
  rw [hy, hh, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val] at hv
  change (χ a : ℂ) * f y = (χ h : ℂ) * f x
  rw [hv]
  have hne : (χ a : ℂ) ≠ 0 := Units.ne_zero (χ a)
  field_simp

private theorem covarianceExtension_covariance {G : Type*} [Group G] (H S : Subgroup G)
    (χ : H →* ℂˣ) (f : S → ℂ)
    (hf : ∀ (h : H.comap S.subtype) (x : S),
      f (h.val * x) = (χ ⟨h.val.val, h.property⟩ : ℂ) * f x)
    (h : H) (g : G) : covarianceExtension H S χ f (h.val * g) =
      (χ h : ℂ) * covarianceExtension H S χ f g := by
  by_cases hg : ∃ (a : H) (x : S), g = a.val * x.val
  · obtain ⟨a, x, rfl⟩ := hg
    rw [← mul_assoc]
    change covarianceExtension H S χ f ((h * a).val * x.val) = _
    rw [covarianceExtension_formula H S χ f hf,
      covarianceExtension_formula H S χ f hf, map_mul, Units.val_mul, mul_assoc]
  · have hh : ¬ ∃ (a : H) (x : S), h.val * g = a.val * x.val := by
      rintro ⟨a, x, he⟩
      apply hg
      refine ⟨h⁻¹ * a, x, ?_⟩
      have hh := congrArg (fun z => h.val⁻¹ * z) he
      simpa only [mul_assoc, inv_mul_cancel_left, Subgroup.coe_mul, Subgroup.coe_inv] using hh
    simp only [covarianceExtension, dif_neg hg, dif_neg hh, mul_zero]

set_option maxRecDepth 3000 in
theorem raw_pure_scalar_descent_exists
    (C : RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : RawUnitProductModel F ζ hζ P T Q)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S)
    (f : ∀ q : S, KPLocalStoneVonNeumann.InducedModule (C.polarization q)) :
    ∃ v : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ Q,
      RawPureScalarFormula F ζ hζ P T C Q S f v := by
  classical
  let φ := (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ)
  let R : Subgroup (KPGlobalTorusFunctionData.E F ζ hζ) :=
    { carrier := {g | ∃ (raw : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
        (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q),
        (∀ w : InfinitePlace F, raw (Sum.inl w) = 1) ∧
        (∀ q, (t q).val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q))) ∧
        φ raw = g.val}
      one_mem' := by
        refine ⟨1, fun _ => 1, ?_, ?_, ?_⟩
        · intro w; rfl
        · intro q
          change 1 = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) 1
          rw [map_one]
        · exact φ.map_one
      mul_mem' := by
        rintro g k ⟨raw, t, hi, ht, hg⟩ ⟨raw', t', hi', ht', hk⟩
        refine ⟨raw * raw', fun q => t q * t' q, ?_, ?_, ?_⟩
        · intro w
          change raw (Sum.inl w) * raw' (Sum.inl w) = 1
          rw [hi, hi', one_mul]
        · intro q
          change (t q).val * (t' q).val =
            KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q) * raw' (Sum.inr q))
          rw [map_mul, ht, ht']
        · rw [map_mul, hg, hk]; rfl
      inv_mem' := by
        rintro g ⟨raw, t, hi, ht, hg⟩
        refine ⟨raw⁻¹, fun q => (t q)⁻¹, ?_, ?_, ?_⟩
        · intro w
          change (raw (Sum.inl w))⁻¹ = 1
          rw [hi, inv_one]
        · intro q
          change (t q).val⁻¹ =
            KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q))⁻¹
          simpa only [map_inv] using congrArg
            (fun x : KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q) => x⁻¹) (ht q)
        · rw [map_inv, hg]; rfl }
  obtain ⟨w, hw⟩ := raw_pure_product_function_descent F ζ hζ P T C S hS f
  let wR : R → ℂ := fun x => w x.val
  have hcov : ∀ (h : Q.H.comap R.subtype) (x : R),
      wR (h.val * x) = (Q.character ⟨h.val.val, h.property⟩ : ℂ) * wR x := by
    intro h x
    obtain ⟨rawH, tH, hiH, htH, hgH⟩ := h.val.property
    obtain ⟨rawX, tX, hiX, htX, hgX⟩ := x.property
    let hQH : Q.H := ⟨h.val.val, h.property⟩
    let rH : KPGlobalProductPolarizationCharacter.rawB F ζ hζ P :=
      ⟨rawH, by
        change φ rawH ∈ (KPGlobalProductPolarizationCharacter.B F ζ hζ P).map
          (KPGlobalTorusFunctionData.E F ζ hζ).subtype
        rw [hgH]
        exact Subgroup.mem_map.mpr ⟨h.val.val, hQ.1 ▸ h.property, rfl⟩⟩
    choose a ha using raw_local_polarization_lift F ζ hζ P T C rH
    have haH : ∀ q, (a q).val = tH q := by
      intro q
      exact Subtype.ext ((ha q).trans (htH q).symm)
    have htprod : ∀ q, ((a q).val * tX q).val =
        KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) ((rawH * rawX) (Sum.inr q)) := by
      intro q
      change (a q).val.val * (tX q).val =
        KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (rawH (Sum.inr q) * rawX (Sum.inr q))
      rw [map_mul, ha, htX]
    have hiprod : ∀ v : InfinitePlace F, (rawH * rawX) (Sum.inl v) = 1 := by
      intro v
      change rawH (Sum.inl v) * rawX (Sum.inl v) = 1
      rw [hiH, hiX, one_mul]
    have hgprod : φ (rawH * rawX) = (h.val * x).val.val := by
      rw [map_mul, hgH, hgX]
      rfl
    change w (h.val * x).val = (Q.character hQH : ℂ) * w x.val
    rw [hw (rawH * rawX) (fun q => (a q).val * tX q) (h.val * x).val hiprod htprod hgprod,
      hw rawX tX x.val hiX htX hgX,
      raw_pure_product_covariance F ζ hζ P T C S hS f rawH rawX a tX ha htX,
      raw_reference_product_character F ζ hζ P T C Q hQ rH hQH a ha hiH hgH]
  let v : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ Q :=
    ⟨covarianceExtension Q.H R Q.character.toMonoidHom wR,
      covarianceExtension_covariance Q.H R Q.character.toMonoidHom wR hcov⟩
  refine ⟨v, ?_⟩
  intro raw t g hi ht hg
  let x : R := ⟨g, ⟨raw, t, hi, ht, hg⟩⟩
  have hv := covarianceExtension_formula Q.H R Q.character.toMonoidHom wR hcov (1 : Q.H) x
  change covarianceExtension Q.H R Q.character.toMonoidHom wR g = _
  have hv' : covarianceExtension Q.H R Q.character.toMonoidHom wR g = w g := by
    simpa only [Subgroup.coe_one, one_mul, map_one, Units.val_one, wR] using hv
  exact hv'.trans (hw raw t g hi ht hg)

end
end DedekindZetaZeroFree.KPGlobalTorusTensorFibers

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.FiniteClassProjection
section






open scoped NumberField Classical Topology
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalTorusFiniteStagesCofinality
noncomputable section
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def finiteTorusForClassLifts : Subgroup (KPGlobalTorusFunctionData.E F ζ hζ) :=
  (KPGlobalTorusFunctionData.finitePart F ζ hζ).comap
    (KPGlobalTorusFunctionData.torus F ζ hζ).subtype

def finiteTorusClassProjection : finiteTorusForClassLifts F ζ hζ →*
    KPGlobalCubicIdelePairing.D F :=
  (KPGlobalProductPolarizationCharacter.pD F ζ hζ).comp
    (finiteTorusForClassLifts F ζ hζ).subtype

private lemma diag_inverse (A : KPGlobalTorusFunctionData.AdelicMatrixGroup F)
    (h10 : A 1 0 = 0) (h01 : A 0 1 = 0) :
    (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).1.unit⁻¹.val = A⁻¹ 0 0 := by
  have h := congrArg (fun B : Matrix (Fin 2) (Fin 2) (KPAdelicCoverRestrictedProduct.Adeles F) => B 0 0) A.inv_mul
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply, h10, mul_zero, add_zero, if_pos rfl] at h
  have hu := (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).1.unit_spec
  change A⁻¹ 0 0 * A 0 0 = 1 at h
  let u := (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).1.unit
  have hu' : (u : KPAdelicCoverRestrictedProduct.Adeles F) = A 0 0 := hu
  calc
    _ = (u⁻¹ : KPGlobalTorusFunctionData.Ideles F).val * 1 := (mul_one _).symm
    _ = (u⁻¹ : KPGlobalTorusFunctionData.Ideles F).val * (A⁻¹ 0 0 * A 0 0) := by rw [h]
    _ = A⁻¹ 0 0 := by rw [← hu']; simp [← mul_assoc, mul_comm]
private lemma diag_inverse11 (A : KPGlobalTorusFunctionData.AdelicMatrixGroup F)
    (h10 : A 1 0 = 0) (h01 : A 0 1 = 0) :
    (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit⁻¹.val = A⁻¹ 1 1 := by
  have h := congrArg (fun B : Matrix (Fin 2) (Fin 2) (KPAdelicCoverRestrictedProduct.Adeles F) => B 1 1) A.inv_mul
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply, h01, mul_zero, zero_add, if_pos rfl] at h
  have hu := (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit_spec
  change A⁻¹ 1 1 * A 1 1 = 1 at h
  let u := (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit
  have hu' : (u : KPAdelicCoverRestrictedProduct.Adeles F) = A 1 1 := hu
  calc
    _ = (u⁻¹ : KPGlobalTorusFunctionData.Ideles F).val * 1 := (mul_one _).symm
    _ = (u⁻¹ : KPGlobalTorusFunctionData.Ideles F).val * (A⁻¹ 1 1 * A 1 1) := by rw [h]
    _ = A⁻¹ 1 1 := by rw [← hu']; simp [← mul_assoc, mul_comm]
private lemma preimage_diag (A : KPGlobalTorusFunctionData.AdelicMatrixGroup F)
    (hA : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A ∈
      KPGlobalTorusFunctionData.ordinaryTorus F) : A 1 0 = 0 ∧ A 0 1 = 0 := by
  obtain ⟨B, hB, h10, h01⟩ := hA
  rw [QuotientGroup.mk'_eq_mk'] at hB
  obtain ⟨z, hz, he⟩ := hB
  obtain ⟨u, rfl⟩ := hz
  rw [← he]
  simp [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.mul_apply, Matrix.scalar, Fin.sum_univ_two, h01, h10]
private lemma ratio_continuous : Continuous (KPGlobalTorusFunctionData.torusRatio F) := by
  let q := QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
  let S := (KPGlobalTorusFunctionData.ordinaryTorus F : Set (KPAdelicCoverRestrictedProduct.AdelicPGL2 F))
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  apply (hq.restrictPreimage S).isQuotientMap.continuous_iff.mpr
  let u (A : q ⁻¹' S) := (KPGlobalTorusFunctionData.diagonal_entries_units F A.val
    (preimage_diag F A.val A.property).1 (preimage_diag F A.val A.property).2).1.unit
  let w (A : q ⁻¹' S) := (KPGlobalTorusFunctionData.diagonal_entries_units F A.val
    (preimage_diag F A.val A.property).1 (preimage_diag F A.val A.property).2).2.unit
  have hu : Continuous u := by
    apply Units.continuous_iff.mpr
    constructor
    · change Continuous (fun A : q ⁻¹' S => (u A).val)
      have he : (fun A : q ⁻¹' S => (u A).val) = fun A => A.val 0 0 := by
        funext A; exact IsUnit.unit_spec _
      rw [he]
      exact (show Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A 0 0) from (continuous_apply 0).comp ((continuous_apply 0).comp (Units.continuous_val : Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A.val)))).comp continuous_subtype_val
    · have he : (fun A : q ⁻¹' S => (u A)⁻¹.val) = fun A => A.val⁻¹ 0 0 := by
        funext A; exact diag_inverse F A.val (preimage_diag F A.val A.property).1 (preimage_diag F A.val A.property).2
      change Continuous (fun A : q ⁻¹' S => (u A)⁻¹.val)
      rw [he]
      exact (show Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A⁻¹ 0 0) from (continuous_apply 0).comp ((continuous_apply 0).comp (Units.continuous_coe_inv : Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => (A⁻¹ : KPGlobalTorusFunctionData.AdelicMatrixGroup F).val)))).comp continuous_subtype_val
  have hw : Continuous w := by
    apply Units.continuous_iff.mpr
    constructor
    · change Continuous (fun A : q ⁻¹' S => (w A).val)
      have he : (fun A : q ⁻¹' S => (w A).val) = fun A => A.val 1 1 := by
        funext A; exact IsUnit.unit_spec _
      rw [he]
      exact (show Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A 1 1) from (continuous_apply 1).comp ((continuous_apply 1).comp (Units.continuous_val : Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A.val)))).comp continuous_subtype_val
    · have he : (fun A : q ⁻¹' S => (w A)⁻¹.val) = fun A => A.val⁻¹ 1 1 := by
        funext A; exact diag_inverse11 F A.val (preimage_diag F A.val A.property).1 (preimage_diag F A.val A.property).2
      change Continuous (fun A : q ⁻¹' S => (w A)⁻¹.val)
      rw [he]
      exact (show Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A⁻¹ 1 1) from (continuous_apply 1).comp ((continuous_apply 1).comp (Units.continuous_coe_inv : Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => (A⁻¹ : KPGlobalTorusFunctionData.AdelicMatrixGroup F).val)))).comp continuous_subtype_val
  have he : (KPGlobalTorusFunctionData.torusRatio F) ∘ S.restrictPreimage q =
      fun A => u A * (w A)⁻¹ := by
    funext A
    apply Units.ext
    exact KPGlobalTorusFunctionData.ratio_formula F _ A.val rfl
      (preimage_diag F A.val A.property).1 (preimage_diag F A.val A.property).2
  rw [he]
  exact hu.mul hw.inv

theorem finiteTorusClassProjection_continuous :
    Continuous (finiteTorusClassProjection F ζ hζ) := by
  change Continuous (fun x : finiteTorusForClassLifts F ζ hζ =>
    KPGlobalProductPolarizationCharacter.pD F ζ hζ x.val)
  apply Continuous.comp (g := (KPGlobalProductPolarizationCharacter.pD F ζ hζ))
    (f := Subtype.val) _ continuous_subtype_val
  apply QuotientGroup.continuous_mk.comp
  apply (ratio_continuous F).comp
  exact ((KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.2.continuous.comp
    continuous_subtype_val).subtype_mk (fun t => t.property)

private theorem localClass_discrete (v : KPHilbert.Place F) :
    DiscreteTopology (KPGlobalCubicIdelePairing.LocalD F v) := by
  cases v with
  | inl w =>
    letI := KPGlobalCubicIdelePairing.local_complex_trivial F w
    infer_instance
  | inr q =>
    letI : ValuativeRel (q.adicCompletion F) := ClassFieldTheory.finitePlaceCompletionValuativeRel F q
    letI : IsNonarchimedeanLocalField (q.adicCompletion F) := ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F q
    let K := q.adicCompletion F
    obtain ⟨E, hE⟩ := LocalClassFieldTheory.exists_finiteGalois_normSubgroup_le_powMonoidHom_range K 3 (Nat.cast_ne_zero.mpr (by decide))
    letI : FiniteDimensional K (E : IntermediateField K (SeparableClosure K)) := E.finiteDimensional
    letI : IsGalois K (E : IntermediateField K (SeparableClosure K)) := E.isGalois
    have hopen : IsOpen ((powMonoidHom 3 : Kˣ →* Kˣ).range : Set Kˣ) :=
      Subgroup.isOpen_mono hE (LocalClassFieldTheory.localNormSubgroup_isOpen K (E : IntermediateField K (SeparableClosure K)))
    exact QuotientGroup.discreteTopology hopen
private theorem class_totallyDisconnected :
    TotallyDisconnectedSpace (KPGlobalCubicIdelePairing.D F) := by
  letI : ∀ v, DiscreteTopology (KPGlobalCubicIdelePairing.LocalD F v) := localClass_discrete F
  obtain ⟨e, he⟩ := KPGlobalCubicIdelePairing.restricted_cube_quotient F
  let f : KPGlobalCubicIdelePairing.D F → ∀ v, KPGlobalCubicIdelePairing.LocalD F v := fun x => e x
  have hf : Continuous f := RestrictedProduct.continuous_coe.comp e.continuous
  have hi : Function.Injective f := by
    intro x y h
    apply e.injective
    ext v
    exact congrFun h v
  exact ⟨isTotallyDisconnected_of_image hf.continuousOn hi
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

theorem compact_open_transverse_subgroup_in_nhds
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (N : Set (KPGlobalCubicIdelePairing.D F)) (hN : N ∈ nhds 1) :
    ∃ K : Subgroup (KPGlobalCubicIdelePairing.D F),
      K ≤ KPGlobalProductPolarizationCharacter.M F ζ hζ P ∧
      IsCompact (K : Set (KPGlobalCubicIdelePairing.D F)) ∧
      IsOpen (K : Set (KPGlobalCubicIdelePairing.D F)) ∧
      K ⊓ KPGlobalPrincipalCubicLagrangian.A F = ⊥ ∧
      (K : Set (KPGlobalCubicIdelePairing.D F)) ⊆ N := by
  letI := KPGlobalCubicIdelePairing.hausdorff F
  letI := class_totallyDisconnected F
  letI := KPGlobalPrincipalCubicLagrangian.principal_discrete F ζ hζ
  let M := KPGlobalProductPolarizationCharacter.M F ζ hζ P
  letI : CompactSpace M := isCompact_iff_compactSpace.mp (KPGlobalProductPolarizationCharacter.M_compact_open F ζ hζ P).1
  obtain ⟨O, hO, hOA⟩ := isOpen_induced_iff.mp
    (isOpen_discrete ({1} : Set (KPGlobalPrincipalCubicLagrangian.A F)))
  have h1O : (1 : KPGlobalCubicIdelePairing.D F) ∈ O := by
    have : (1 : KPGlobalPrincipalCubicLagrangian.A F) ∈ ({1} : Set (KPGlobalPrincipalCubicLagrangian.A F)) := by simp
    rw [← hOA] at this
    exact this
  have hNM : (Subtype.val : M → KPGlobalCubicIdelePairing.D F) ⁻¹' (N ∩ O) ∈ nhds (1 : M) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (Filter.inter_mem hN (hO.mem_nhds h1O))
  obtain ⟨W, ⟨h1W, hW⟩, hWN⟩ := (nhds_basis_clopen (1 : M)).mem_iff.mp hNM
  obtain ⟨H, hHW⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hW h1W
  let K := H.toSubgroup.map M.subtype
  have hK : (K : Set (KPGlobalCubicIdelePairing.D F)) = Subtype.val '' (H : Set M) := rfl
  refine ⟨K, ?_, ?_, ?_, ?_, ?_⟩
  · exact Subgroup.map_subtype_le _
  · rw [hK]
    exact H.isClosed.isCompact.image continuous_subtype_val
  · rw [hK]
    exact ((KPGlobalProductPolarizationCharacter.M_compact_open F ζ hζ P).2.isOpenEmbedding_subtypeVal).isOpenMap _ H.isOpen
  · apply le_antisymm _ bot_le
    intro x hx
    have hxK : x ∈ K := hx.1
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hxK
    have hyO := (hWN (hHW hy)).2
    have hyA : (y : KPGlobalCubicIdelePairing.D F) ∈ KPGlobalPrincipalCubicLagrangian.A F := hx.2
    have hya : (⟨y.val, hyA⟩ : KPGlobalPrincipalCubicLagrangian.A F) ∈ ({1} : Set _) := by
      rw [← hOA]
      exact hyO
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Set.mem_singleton_iff.mp hya))
  · rintro x ⟨y, hy, rfl⟩
    exact (hWN (hHW hy)).1

theorem phase_trivial_class_lifts_of_open_projection
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)
    (hπ : IsOpenMap (finiteTorusClassProjection F ζ hζ))
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    ∃ K : Subgroup (KPGlobalCubicIdelePairing.D F),
      K ≤ KPGlobalProductPolarizationCharacter.M F ζ hζ P ∧
      IsCompact (K : Set (KPGlobalCubicIdelePairing.D F)) ∧
      IsOpen (K : Set (KPGlobalCubicIdelePairing.D F)) ∧
      K ⊓ KPGlobalPrincipalCubicLagrangian.A F = ⊥ ∧
      ∀ d ∈ K, ∃ j : KPGlobalProductPolarizationCharacter.B F ζ hζ P,
        j.val ∈ (KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap
          (KPGlobalTorusFunctionData.torus F ζ hζ).subtype ∧
        KPGlobalProductPolarizationCharacter.pD F ζ hζ j.val = d ∧
        KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T j /
          KPGlobalCenterRationalCharacter.positiveComplex
            (KPGlobalCenterRationalCharacter.nu F ζ hζ j.val) = 1 := by
  letI := KPGlobalCubicIdelePairing.hausdorff F
  letI := KPGlobalPrincipalCubicLagrangian.principal_discrete F ζ hζ
  have hM := KPGlobalProductPolarizationCharacter.M_compact_open F ζ hζ P
  obtain ⟨V, hV⟩ := finite_level_with_trivial_phase F ζ hζ P T
    (KPGlobalProductPolarizationCharacter.M F ζ hζ P) le_rfl hM.2
  let f : finiteTorusForClassLifts F ζ hζ →* KPGlobalTorusFunctionData.finitePart F ζ hζ :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Continuous f := by
    exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let N : Subgroup (finiteTorusForClassLifts F ζ hζ) :=
    ((U.toOpenSubgroup ⊓ V.toOpenSubgroup).toSubgroup).comap f
  have hN : IsOpen (N : Set (finiteTorusForClassLifts F ζ hζ)) :=
    (U.toOpenSubgroup.isOpen.inter V.toOpenSubgroup.isOpen).preimage hf
  obtain ⟨K, hKM, hKc, hKo, hKA, hK⟩ :=
    compact_open_transverse_subgroup_in_nhds F ζ hζ P
      ((finiteTorusClassProjection F ζ hζ) '' (N : Set _))
      ((hπ _ hN).mem_nhds ⟨1, N.one_mem, map_one _⟩)
  refine ⟨K, hKM, hKc, hKo, hKA, ?_⟩
  intro d hd
  obtain ⟨x, hx, hxd⟩ := hK hd
  have hxU : x.val ∈ (KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap
      (KPGlobalTorusFunctionData.torus F ζ hζ).subtype :=
    ⟨f x, hx.1, rfl⟩
  have hxV : x.val ∈ (KPGlobalTorusFunctionData.globalLevel F ζ hζ V).comap
      (KPGlobalTorusFunctionData.torus F ζ hζ).subtype :=
    ⟨f x, hx.2, rfl⟩
  let b : KPGlobalProductPolarizationCharacter.B F ζ hζ P := ⟨x.val, (hV x.val hxV).1⟩
  exact ⟨b, hxU, hxd, (hV x.val hxV).2 b rfl⟩

private lemma ordinary_torus_closed :
    IsClosed (KPGlobalTorusFunctionData.ordinaryTorus F : Set (KPAdelicCoverRestrictedProduct.AdelicPGL2 F)) := by
  let q := QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
  apply (QuotientGroup.isQuotientMap_mk (KPAdelicCoverRestrictedProduct.scalarSubgroup F)).isClosed_preimage.mp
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
  have hc (i j : Fin 2) : Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp
      (Units.continuous_val : Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A.val)))
  exact (isClosed_eq (hc 1 0) continuous_const).inter (isClosed_eq (hc 0 1) continuous_const)

theorem finiteTorusForClassLifts_locallyCompact : LocallyCompactSpace (finiteTorusForClassLifts F ζ hζ) := by
  letI : LocallyCompactSpace (KPGlobalTorusFunctionData.G F ζ hζ) :=
    (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  have ht : IsClosed (KPGlobalTorusFunctionData.torus F ζ hζ : Set (KPGlobalTorusFunctionData.G F ζ hζ)) :=
    (ordinary_torus_closed F).preimage (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.2.continuous
  letI : LocallyCompactSpace (KPGlobalTorusFunctionData.E F ζ hζ) := ht.locallyCompactSpace
  apply IsClosed.locallyCompactSpace
  change IsClosed ((KPGlobalTorusFunctionData.torus F ζ hζ).subtype ⁻¹'
    (KPGlobalTorusFunctionData.finitePart F ζ hζ : Set (KPGlobalTorusFunctionData.G F ζ hζ)))
  have hf : IsClosed (KPGlobalTorusFunctionData.finitePart F ζ hζ : Set (KPGlobalTorusFunctionData.G F ζ hζ)) := by
    rw [finitePart_eq_closure F ζ hζ]
    exact Subgroup.isClosed_topologicalClosure _
  exact hf.preimage continuous_subtype_val

theorem finiteTorusClassProjection_open_of_surjective
    (hs : Function.Surjective (finiteTorusClassProjection F ζ hζ)) :
    IsOpenMap (finiteTorusClassProjection F ζ hζ) := by
  letI := finiteTorusForClassLifts_locallyCompact F ζ hζ
  letI : SecondCountableTopology (KPGlobalTorusFunctionData.G F ζ hζ) :=
    ActualQuotient.actual_cover_secondCountable F ζ hζ
  letI : SecondCountableTopology (KPGlobalTorusFunctionData.E F ζ hζ) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  letI : SecondCountableTopology (finiteTorusForClassLifts F ζ hζ) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  letI := KPGlobalCubicIdelePairing.hausdorff F
  letI := KPGlobalCubicIdelePairing.locally_compact F
  exact (finiteTorusClassProjection F ζ hζ).isOpenMap_of_sigmaCompact hs
    (finiteTorusClassProjection_continuous F ζ hζ)

 def finiteIdele (y : KPGlobalCubicIdelePairing.Ideles F) : KPGlobalCubicIdelePairing.Ideles F :=
  { val := (1, y.val.2)
    inv := (1, y.inv.2)
    val_inv := by have h := congrArg Prod.snd y.val_inv; exact Prod.ext (one_mul 1) h
    inv_val := by have h := congrArg Prod.snd y.inv_val; exact Prod.ext (one_mul 1) h }
private lemma finiteIdele_infinite (y : KPGlobalCubicIdelePairing.Ideles F) (w : InfinitePlace F) :
    KPGlobalCubicIdelePairing.ideleEval F (Sum.inl w) (finiteIdele F y) = 1 := by
  rfl
private lemma finiteIdele_class (y : KPGlobalCubicIdelePairing.Ideles F) :
    QuotientGroup.mk' (CubicCharacters.cubes (KPGlobalCubicIdelePairing.Ideles F)) (finiteIdele F y) =
    QuotientGroup.mk' _ y := by
  apply KPGlobalCubicIdelePairing.classComparison_injective F
  ext v
  cases v with
  | inl w => letI := KPGlobalCubicIdelePairing.local_complex_trivial F w; exact Subsingleton.elim _ _
  | inr q => rfl
private lemma diag_tuple_projection (y : KPGlobalCubicIdelePairing.Ideles F) :
    KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ (KPGlobalCenterRationalCharacter.diagonalTuple F ζ hζ y) =
      KPGlobalCubicIdelePairing.diagonalHom F y := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  apply Prod.ext
  · funext w
    have h := KPAdelicCoverRestrictedProduct.restrictedProjection_eval F ζ hζ
      (KPGlobalCenterRationalCharacter.diagonalTuple F ζ hζ y) (Sum.inl w)
    have hh := congrArg (fun A : KPLocalCover.LocalGL2 F (Sum.inl w) => A i j) h
    change ((KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ
      (KPGlobalCenterRationalCharacter.diagonalTuple F ζ hζ y)) i j).1 w =
      (KubotaRankTwo.d (KPHilbert.Completion F (Sum.inl w))
      (KPGlobalCubicIdelePairing.ideleEval F (Sum.inl w) y) 1) i j at hh
    fin_cases i <;> fin_cases j
    all_goals simp [KubotaRankTwo.d] at hh
    all_goals convert hh using 1 <;> rfl
  · apply RestrictedProduct.ext
    intro q
    have h := KPAdelicCoverRestrictedProduct.restrictedProjection_eval F ζ hζ
      (KPGlobalCenterRationalCharacter.diagonalTuple F ζ hζ y) (Sum.inr q)
    have hh := congrArg (fun A : KPLocalCover.LocalGL2 F (Sum.inr q) => A i j) h
    change ((KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ
      (KPGlobalCenterRationalCharacter.diagonalTuple F ζ hζ y)) i j).2 q =
      (KubotaRankTwo.d (KPHilbert.Completion F (Sum.inr q))
      (KPGlobalCubicIdelePairing.ideleEval F (Sum.inr q) y) 1) i j at hh
    fin_cases i <;> fin_cases j
    all_goals simp [KubotaRankTwo.d] at hh
    all_goals convert hh using 1 <;> rfl

theorem finiteTorusClassProjection_surjective : Function.Surjective (finiteTorusClassProjection F ζ hζ) := by
  intro d
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective
    (CubicCharacters.cubes (KPGlobalCubicIdelePairing.Ideles F)) d
  let u := finiteIdele F y
  let x := KPGlobalCenterRationalCharacter.diagonalTuple F ζ hζ u
  let g := KPGlobalCenterRationalCharacter.diagonalLift F ζ hζ u
  have hproj : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ g =
      KPGlobalCubicIdelePairing.diagonalPGL F u := by
    change QuotientGroup.mk' _ (KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ x) = _
    rw [diag_tuple_projection F ζ hζ]
    rfl
  have ht : g ∈ KPGlobalTorusFunctionData.torus F ζ hζ := by
    refine ⟨KPGlobalCubicIdelePairing.diagonalHom F u, hproj.symm, ?_, ?_⟩
    all_goals simp [KPGlobalCubicIdelePairing.diagonalHom, KPGlobalCubicIdelePairing.diagonalMatrix]
  let e : KPGlobalTorusFunctionData.E F ζ hζ := ⟨g, ht⟩
  have hf : e ∈ finiteTorusForClassLifts F ζ hζ := by
    refine ⟨x, ?_, rfl⟩
    apply Subgroup.mem_iInf.mpr
    intro w
    change KPStandardLocalRootLifts.A F ζ hζ (Sum.inl w)
      (KPGlobalCubicIdelePairing.ideleEval F (Sum.inl w) u) = 1
    rw [finiteIdele_infinite F y, KPStandardLocalRootLifts.A_one]
  have hp : KPGlobalTorusFunctionData.p F ζ hζ e = u := by
    apply Units.ext
    have h := KPGlobalTorusFunctionData.ratio_formula F
      ⟨_, ht⟩ (KPGlobalCubicIdelePairing.diagonalHom F u) hproj.symm
      (by simp [KPGlobalCubicIdelePairing.diagonalHom, KPGlobalCubicIdelePairing.diagonalMatrix])
      (by simp [KPGlobalCubicIdelePairing.diagonalHom, KPGlobalCubicIdelePairing.diagonalMatrix])
    let A := KPGlobalCubicIdelePairing.diagonalHom F u
    let h10 : A 1 0 = 0 := by simp [A, KPGlobalCubicIdelePairing.diagonalHom, KPGlobalCubicIdelePairing.diagonalMatrix]
    let h01 : A 0 1 = 0 := by simp [A, KPGlobalCubicIdelePairing.diagonalHom, KPGlobalCubicIdelePairing.diagonalMatrix]
    let a := (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).1.unit
    let b := (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit
    have ha : a = u := by
      apply Units.ext
      exact (IsUnit.unit_spec _).trans (by rfl)
    have hb : b = 1 := by
      apply Units.ext
      exact (IsUnit.unit_spec _).trans (by rfl)
    change ↑((KPGlobalTorusFunctionData.p F ζ hζ) e) = (a : KPGlobalCubicIdelePairing.Ideles F).val * b⁻¹.val at h
    rw [ha, hb] at h
    simpa using h
  refine ⟨⟨e, hf⟩, ?_⟩
  change QuotientGroup.mk' _ (KPGlobalTorusFunctionData.p F ζ hζ e) = _
  rw [hp]
  exact finiteIdele_class F y

theorem finite_torus_projection_and_phase_trivial_class_lifts
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P) :
    Continuous (finiteTorusClassProjection F ζ hζ) ∧
    IsOpenMap (finiteTorusClassProjection F ζ hζ) ∧
    Function.Surjective (finiteTorusClassProjection F ζ hζ) ∧
    ∀ U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
    ∃ K : Subgroup (KPGlobalCubicIdelePairing.D F),
      K ≤ KPGlobalProductPolarizationCharacter.M F ζ hζ P ∧
      IsCompact (K : Set (KPGlobalCubicIdelePairing.D F)) ∧
      IsOpen (K : Set (KPGlobalCubicIdelePairing.D F)) ∧
      K ⊓ KPGlobalPrincipalCubicLagrangian.A F = ⊥ ∧
      ∀ d ∈ K, ∃ j : KPGlobalProductPolarizationCharacter.B F ζ hζ P,
        j.val ∈ (KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap
          (KPGlobalTorusFunctionData.torus F ζ hζ).subtype ∧
        KPGlobalProductPolarizationCharacter.pD F ζ hζ j.val = d ∧
        KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T j /
          KPGlobalCenterRationalCharacter.positiveComplex
            (KPGlobalCenterRationalCharacter.nu F ζ hζ j.val) = 1 := by
  have hs := finiteTorusClassProjection_surjective F ζ hζ
  have ho := finiteTorusClassProjection_open_of_surjective F ζ hζ hs
  exact ⟨finiteTorusClassProjection_continuous F ζ hζ, ho, hs,
    phase_trivial_class_lifts_of_open_projection F ζ hζ P T ho⟩

end
end DedekindZetaZeroFree.KPGlobalTorusFiniteStagesCofinality

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.ScalarPhaseLevelsAndAnnihilatorSaturation
section







section

open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalTorusFiniteStagesCofinality
noncomputable section
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 def pairingHom : KPGlobalCubicIdelePairing.D F →*
    KPGlobalCubicIdelePairing.D F →* Fˣ :=
  MonoidHom.mk' (fun x => MonoidHom.mk'
    (fun y => (KPGlobalCubicIdelePairing.beta3 F ζ hζ x y).val)
    (fun y z => congrArg Subtype.val
      ((KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).2.1 x y z)))
    (fun x y => MonoidHom.ext (fun z => congrArg Subtype.val
      ((KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).1 x y z)))

private theorem finite_matching
    (S K : Subgroup (KPGlobalCubicIdelePairing.D F))
    (x : KPGlobalCubicIdelePairing.D F)
    (hx : ∀ a ∈ S,
      (∀ k ∈ K, KPGlobalCubicIdelePairing.beta3 F ζ hζ a k = 1) →
      KPGlobalCubicIdelePairing.beta3 F ζ hζ x a = 1)
    (u : Finset (S)) :
    ∃ k ∈ K, ∀ a ∈ u,
      KPGlobalCubicIdelePairing.beta3 F ζ hζ k a.val =
        KPGlobalCubicIdelePairing.beta3 F ζ hζ x a.val := by
  let H := Subgroup.closure (u : Set (S))
  have hpow (a : H) : a ^ 3 = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    exact KPGlobalCubicIdelePairing.exponent_three F a.val.val
  letI : Finite H := CommGroup.finite_of_fg_isMulTorsion H
    (ExponentExists.isMulTorsion (show Monoid.ExponentExists H from ⟨3, by decide, hpow⟩))
  letI : HasEnoughRootsOfUnity F 3 :=
    ⟨⟨ζ ^ 4, hζ.pow (by decide) (by decide : 12 = 4 * 3)⟩, rootsOfUnity.isCyclic F 3⟩
  letI : HasEnoughRootsOfUnity F (Monoid.exponent H) :=
    HasEnoughRootsOfUnity.of_dvd F (Monoid.exponent_dvd_of_forall_pow_eq_one hpow)
  let r : KPGlobalCubicIdelePairing.D F →* (H →* Fˣ) :=
    MonoidHom.mk' (fun d => (pairingHom F ζ hζ d).comp
      ((S).subtype.comp H.subtype))
      (fun d e => MonoidHom.ext (fun a => by
        change pairingHom F ζ hζ (d * e) a.val.val = _
        exact DFunLike.congr_fun (map_mul (pairingHom F ζ hζ) d e) a.val.val))
  let Φ := K.map r
  let E := CommGroup.subgroupOrderIsoSubgroupMonoidHom H F
  have hr : r x ∈ (E (E.symm (OrderDual.toDual Φ))).ofDual := by
    rw [CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff]
    intro a ha
    have hak : ∀ k ∈ K, KPGlobalCubicIdelePairing.beta3 F ζ hζ a.val.val k = 1 := by
      intro k hk
      have hka : KPGlobalCubicIdelePairing.beta3 F ζ hζ k a.val.val = 1 := by
        apply Subtype.ext
        exact (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_symm_iff F Φ a).mp ha
          (r k) (Subgroup.mem_map.mpr ⟨k, hk, rfl⟩)
      have halt := (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).2.2 (k * a.val.val)
      rw [(KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).1,
        (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).2.1,
        (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).2.1,
        (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).2.2,
        (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).2.2,
        hka] at halt
      simpa using halt
    exact congrArg Subtype.val (hx a.val.val a.val.property hak)
  rw [E.apply_symm_apply] at hr
  obtain ⟨k, hk, he⟩ := Subgroup.mem_map.mp hr
  refine ⟨k, hk, ?_⟩
  intro a ha
  apply Subtype.ext
  exact DFunLike.congr_fun he ⟨a, Subgroup.subset_closure ha⟩

 def ann (S : Subgroup (KPGlobalCubicIdelePairing.D F)) :
    Subgroup (KPGlobalCubicIdelePairing.D F) where
  carrier := {x | ∀ y ∈ S, pairingHom F ζ hζ x y = 1}
  one_mem' := by intro y hy; simp
  mul_mem' := by intro x z hx hz y hy; simp [map_mul, hx y hy, hz y hy]
  inv_mem' := by intro x hx y hy; simp [map_inv, hx y hy]

private theorem mem_ann (S : Subgroup (KPGlobalCubicIdelePairing.D F))
    (x : KPGlobalCubicIdelePairing.D F) :
    x ∈ ann F ζ hζ S ↔ ∀ y ∈ S, KPGlobalCubicIdelePairing.beta3 F ζ hζ x y = 1 := by
  constructor
  · intro h y hy; apply Subtype.ext; exact h y hy
  · intro h y hy; exact congrArg Subtype.val (h y hy)

private theorem swap_one (x y : KPGlobalCubicIdelePairing.D F)
    (h : KPGlobalCubicIdelePairing.beta3 F ζ hζ x y = 1) :
    KPGlobalCubicIdelePairing.beta3 F ζ hζ y x = 1 := by
  have hb := KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ
  have hh := hb.2.2 (x * y)
  rw [hb.1, hb.2.1, hb.2.1, hb.2.2, hb.2.2, h] at hh
  simpa using hh

private theorem compact_matching
    (S T : Subgroup (KPGlobalCubicIdelePairing.D F))
    (hT : IsCompact (T : Set (KPGlobalCubicIdelePairing.D F)))
    (x : KPGlobalCubicIdelePairing.D F)
    (hx : ∀ a ∈ S, (∀ k ∈ T, KPGlobalCubicIdelePairing.beta3 F ζ hζ a k = 1) →
      KPGlobalCubicIdelePairing.beta3 F ζ hζ x a = 1) :
    ∃ t ∈ T, x * t⁻¹ ∈ ann F ζ hζ S := by
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  letI : DiscreteTopology (rootsOfUnity 3 F) := ⟨rfl⟩
  let b := KPGlobalCubicIdelePairing.beta3 F ζ hζ
  let f : S → Set (KPGlobalCubicIdelePairing.D F) := fun a => {k | b k a.val = b x a.val}
  have hclosed : ∀ a, IsClosed (f a) := by
    intro a
    exact isClosed_singleton.preimage
      ((KPGlobalCubicIdelePairing.beta3_continuous F ζ hζ).comp
        (continuous_id.prodMk continuous_const))
  have hfinite : ∀ u : Finset S, ((T : Set _) ∩ ⋂ a ∈ u, f a).Nonempty := by
    intro u
    obtain ⟨k, hk, he⟩ := finite_matching F ζ hζ S T x hx u
    exact ⟨k, hk, Set.mem_iInter.mpr (fun a => Set.mem_iInter.mpr (fun ha => he a ha))⟩
  obtain ⟨k, hk, he⟩ := hT.inter_iInter_nonempty f hclosed hfinite
  refine ⟨k, hk, ?_⟩
  intro a ha
  have hmatch : pairingHom F ζ hζ k a = pairingHom F ζ hζ x a :=
    congrArg Subtype.val (Set.mem_iInter.mp he ⟨a, ha⟩)
  simp only [map_mul, MonoidHom.mul_apply, map_inv, MonoidHom.inv_apply]
  rw [hmatch, mul_inv_cancel]

private theorem maximal_mem_of_annihilates {G : Type*} [CommGroup G]
    (b : G →* (G →* rootsOfUnity 3 F)) (halt : ∀ x, b x x = 1)
    (L : Subgroup G) (hL : KPGlobalProductPolarizationCharacter.IsMaximalIsotropic F (fun x y => b x y) L)
    (x : G) (hx : ∀ l ∈ L, b x l = 1) : x ∈ L := by
  have hswap (u v : G) : b v u = (b u v)⁻¹ := by
    have h := halt (v * u)
    simp only [map_mul, MonoidHom.mul_apply, halt, one_mul, mul_one] at h
    exact eq_inv_of_mul_eq_one_right h
  have hxl (l : G) (hl : l ∈ L) (n : ℤ) : b (x ^ n) l = 1 := by
    simp only [map_zpow, MonoidHom.zpow_apply, hx l hl, one_zpow]
  have hlx (l : G) (hl : l ∈ L) (n : ℤ) : b l (x ^ n) = 1 := by
    rw [hswap, hxl l hl n, inv_one]
  have hxx (n p : ℤ) : b (x ^ n) (x ^ p) = 1 := by
    simp only [map_zpow, MonoidHom.zpow_apply, halt, one_zpow]
  have hiso : ∀ u ∈ L ⊔ Subgroup.zpowers x, ∀ v ∈ L ⊔ Subgroup.zpowers x,
      b u v = 1 := by
    intro u hu v hv
    obtain ⟨l, hl, u', hu', rfl⟩ := Subgroup.mem_sup.mp hu
    obtain ⟨m, hm, v', hv', rfl⟩ := Subgroup.mem_sup.mp hv
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu'
    obtain ⟨p, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv'
    simp only [map_mul, MonoidHom.mul_apply, hL.1 l hl m hm,
      hlx l hl p, hxl m hm n, hxx n p, mul_one, one_mul]
  have heq := hL.2 _ le_sup_left hiso
  rw [← heq]
  exact Subgroup.mem_sup_right (Subgroup.mem_zpowers x)

private theorem product_ann (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ) :
    ann F ζ hζ (KPGlobalProductPolarizationCharacter.M F ζ hζ P) =
      KPGlobalProductPolarizationCharacter.M F ζ hζ P := by
  ext x
  constructor
  · intro hx
    let b : KPGlobalCubicIdelePairing.D F →* (KPGlobalCubicIdelePairing.D F →* rootsOfUnity 3 F) :=
      MonoidHom.mk' (fun x => MonoidHom.mk' (KPGlobalCubicIdelePairing.beta3 F ζ hζ x)
        (fun y z => (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).2.1 x y z))
        (fun x y => MonoidHom.ext (fun z => (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).1 x y z))
    exact maximal_mem_of_annihilates F b
      (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).2.2 _
      (KPGlobalProductPolarizationCharacter.M_maximal_isotropic F ζ hζ P) x
      ((mem_ann F ζ hζ _ x).mp hx)
  · intro hx
    exact (mem_ann F ζ hζ _ x).mpr (fun y hy =>
      (KPGlobalProductPolarizationCharacter.M_maximal_isotropic F ζ hζ P).1 x hx y hy)

private theorem ann_closed (S : Subgroup (KPGlobalCubicIdelePairing.D F)) :
    IsClosed (ann F ζ hζ S : Set (KPGlobalCubicIdelePairing.D F)) := by
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  letI : DiscreteTopology (rootsOfUnity 3 F) := ⟨rfl⟩
  have he : (ann F ζ hζ S : Set _) = ⋂ s : S,
      {x | KPGlobalCubicIdelePairing.beta3 F ζ hζ x s.val = 1} := by
    ext x
    change x ∈ ann F ζ hζ S ↔ _
    rw [mem_ann]
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    exact ⟨fun h s => h s.val s.property, fun h s hs => h ⟨s, hs⟩⟩
  rw [he]
  exact isClosed_iInter (fun s => isClosed_singleton.preimage
    ((KPGlobalCubicIdelePairing.beta3_continuous F ζ hζ).comp
      (continuous_id.prodMk continuous_const)))

private theorem ann_compact
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (K : Subgroup (KPGlobalCubicIdelePairing.D F))
    (hopen : IsOpen (K : Set (KPGlobalCubicIdelePairing.D F))) :
    IsCompact (ann F ζ hζ K : Set (KPGlobalCubicIdelePairing.D F)) := by
  let M := KPGlobalProductPolarizationCharacter.M F ζ hζ P
  let N := ann F ζ hζ K
  let H := M.comap N.subtype
  let KM := K.comap M.subtype
  letI : CompactSpace M := isCompact_iff_compactSpace.mp
    (KPGlobalProductPolarizationCharacter.M_compact_open F ζ hζ P).1
  letI : Finite (M ⧸ KM) :=
    Subgroup.quotient_finite_of_isOpen KM (hopen.preimage continuous_subtype_val)
  let value : N → (M ⧸ KM) → Fˣ := fun x =>
    QuotientGroup.lift KM ((pairingHom F ζ hζ x.val).comp M.subtype)
      (by intro k hk; exact x.property k.val hk)
  let φ : N →* ((M ⧸ KM) → Fˣ) :=
    { toFun := value
      map_one' := by
        funext z
        induction z using QuotientGroup.induction_on with
        | H m => exact DFunLike.congr_fun (map_one (pairingHom F ζ hζ)) m.val
      map_mul' := by
        intro x y
        funext z
        induction z using QuotientGroup.induction_on with
        | H m => exact DFunLike.congr_fun (map_mul (pairingHom F ζ hζ) x.val y.val) m.val }

  let φ3 : N →* ((M ⧸ KM) → rootsOfUnity 3 F) :=
    { toFun x z := ⟨φ x z, by
        induction z using QuotientGroup.induction_on with
        | H m => exact (KPGlobalCubicIdelePairing.beta3 F ζ hζ x.val m.val).property⟩
      map_one' := by funext z; apply Subtype.ext; exact congrFun φ.map_one z
      map_mul' := by intro x y; funext z; apply Subtype.ext; exact congrFun (φ.map_mul x y) z }
  have hker : H ≤ φ3.ker := by
    intro x hx
    funext z
    apply Subtype.ext
    induction z using QuotientGroup.induction_on with
    | H m =>
      exact congrArg Subtype.val
        ((KPGlobalProductPolarizationCharacter.M_maximal_isotropic F ζ hζ P).1 x.val hx m.val m.property)
  let ψ := QuotientGroup.lift H φ3 hker
  have hinj : Function.Injective ψ := by
    apply (injective_iff_map_eq_one ψ).mpr
    intro z
    induction z using QuotientGroup.induction_on with
    | H x =>
      intro hx
      apply (QuotientGroup.eq_one_iff x).mpr
      change x.val ∈ KPGlobalProductPolarizationCharacter.M F ζ hζ P
      rw [← product_ann F ζ hζ P]
      intro m hm
      exact congrArg Subtype.val (congrFun hx (QuotientGroup.mk' KM ⟨m, hm⟩))
  letI : Finite (N ⧸ H) := Finite.of_injective ψ hinj
  choose reps hreps using (QuotientGroup.mk'_surjective H)
  let C : Set (KPGlobalCubicIdelePairing.D F) := (N : Set _) ∩ (M : Set _)
  have hc : IsCompact C := (KPGlobalProductPolarizationCharacter.M_compact_open F ζ hζ P).1.inter_left
    (ann_closed F ζ hζ K)
  have he : (N : Set (KPGlobalCubicIdelePairing.D F)) = ⋃ z : N ⧸ H,
      (fun m : KPGlobalCubicIdelePairing.D F => (reps z).val * m) '' C := by
    ext x
    constructor
    · intro hx
      let n : N := ⟨x, hx⟩
      let z := QuotientGroup.mk' H n
      have hh : QuotientGroup.mk' H (reps z) = QuotientGroup.mk' H n := hreps z
      have hm : (reps z).val⁻¹ * x ∈ M := (QuotientGroup.eq (a := reps z) (b := n)).mp hh
      exact Set.mem_iUnion.mpr ⟨z, (reps z).val⁻¹ * x,
        ⟨N.mul_mem (N.inv_mem (reps z).property) hx, hm⟩, mul_inv_cancel_left _ _⟩
    · intro hx
      obtain ⟨z, m, hm, rfl⟩ := Set.mem_iUnion.mp hx
      exact N.mul_mem (reps z).property hm.1
  rw [he]
  exact isCompact_iUnion (fun z => hc.image (continuous_const.mul continuous_id))

private theorem double_ann
    (K : Subgroup (KPGlobalCubicIdelePairing.D F))
    (hcompact : IsCompact (K : Set (KPGlobalCubicIdelePairing.D F))) :
    ann F ζ hζ (ann F ζ hζ K) = K := by
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk, he⟩ := compact_matching F ζ hζ ⊤ K hcompact x
      (fun a ha hak => (mem_ann F ζ hζ _ x).mp hx a ((mem_ann F ζ hζ _ a).mpr hak))
    have hxk : x * k⁻¹ = 1 := (KPGlobalCubicIdelePairing.beta3_radical_zero F ζ hζ _).mp
      (fun y => (mem_ann F ζ hζ _ _).mp he y (by trivial))
    have heq : x = k := mul_inv_eq_one.mp hxk
    simpa [heq] using hk
  · intro hx
    exact (mem_ann F ζ hζ _ x).mpr (fun y hy =>
      swap_one F ζ hζ y x ((mem_ann F ζ hζ _ y).mp hy x hx))

theorem compact_intersection_annihilator_saturation
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (H : Subgroup (KPGlobalTorusFunctionData.E F ζ hζ))
    (hH : H = KPGlobalCenterRationalCharacter.R F ζ hζ ∨
      H = KPGlobalProductPolarizationCharacter.B F ζ hζ P)
    (K : Subgroup (KPGlobalCubicIdelePairing.D F))
    (hcompact : IsCompact (K : Set (KPGlobalCubicIdelePairing.D F)))
    (hopen : IsOpen (K : Set (KPGlobalCubicIdelePairing.D F)))
    (g : KPGlobalTorusFunctionData.E F ζ hζ) :
    (∀ h : H, KPGlobalProductPolarizationCharacter.pD F ζ hζ h.val ∈ K →
      KPGlobalCubicIdelePairing.beta3 F ζ hζ
        (KPGlobalProductPolarizationCharacter.pD F ζ hζ g)
        (KPGlobalProductPolarizationCharacter.pD F ζ hζ h.val) = 1) ↔
    ∃ (h : H) (x : KPGlobalTorusFunctionData.E F ζ hζ),
      g = h.val * x ∧ ∀ k ∈ K,
        KPGlobalCubicIdelePairing.beta3 F ζ hζ
          (KPGlobalProductPolarizationCharacter.pD F ζ hζ x) k = 1 := by
  let S := if H = KPGlobalCenterRationalCharacter.R F ζ hζ then
      KPGlobalPrincipalCubicLagrangian.A F else KPGlobalProductPolarizationCharacter.M F ζ hζ P
  have hpre : H = S.comap (KPGlobalProductPolarizationCharacter.pD F ζ hζ) := by
    rcases hH with hH | hH
    · simp only [S, if_pos hH]
      exact hH.trans (KPGlobalCenterRationalCharacter.R_eq_principal_preimage F ζ hζ)
    · by_cases hR : H = KPGlobalCenterRationalCharacter.R F ζ hζ
      · rw [hR]
        simp only [S, if_pos hR]
        exact KPGlobalCenterRationalCharacter.R_eq_principal_preimage F ζ hζ
      · simp only [S, if_neg hR]
        exact hH
  have hself : ann F ζ hζ S = S := by
    by_cases hR : H = KPGlobalCenterRationalCharacter.R F ζ hζ
    · simp only [S, if_pos hR]
      ext x
      rw [mem_ann]
      exact Set.ext_iff.mp (KPGlobalPrincipalCubicLagrangian.principal_self_annihilating F ζ hζ) x
    · simpa only [S, if_neg hR] using product_ann F ζ hζ P
  have hsurj : Function.Surjective (KPGlobalProductPolarizationCharacter.pD F ζ hζ) := by
    obtain ⟨T, hT⟩ := KPGlobalProductPolarizationCharacter.exists_finite_compatible_adjustment F ζ hζ P
    have hs := (finite_torus_projection_and_phase_trivial_class_lifts F ζ hζ P T).2.2.1
    intro d
    obtain ⟨x, hx⟩ := hs d
    exact ⟨x.val, hx⟩
  constructor
  · intro hg
    have hgS : ∀ a ∈ S,
        (∀ k ∈ ann F ζ hζ K, KPGlobalCubicIdelePairing.beta3 F ζ hζ a k = 1) →
        KPGlobalCubicIdelePairing.beta3 F ζ hζ
          (KPGlobalProductPolarizationCharacter.pD F ζ hζ g) a = 1 := by
      intro a ha hak
      have haK : a ∈ K := by
        rw [← double_ann F ζ hζ K hcompact]
        exact (mem_ann F ζ hζ _ a).mpr hak
      obtain ⟨h, hh⟩ := hsurj a
      have hmem : h ∈ H := by rw [hpre]; exact show
        KPGlobalProductPolarizationCharacter.pD F ζ hζ h ∈ S from hh.symm ▸ ha
      simpa only [hh] using hg ⟨h, hmem⟩ (hh.symm ▸ haK)
    obtain ⟨k, hk, ha⟩ := compact_matching F ζ hζ S (ann F ζ hζ K)
      (ann_compact F ζ hζ P K hopen) (KPGlobalProductPolarizationCharacter.pD F ζ hζ g) hgS
    rw [hself] at ha
    obtain ⟨h, hh⟩ := hsurj (KPGlobalProductPolarizationCharacter.pD F ζ hζ g * k⁻¹)
    have hmem : h ∈ H := by rw [hpre]; exact show
      KPGlobalProductPolarizationCharacter.pD F ζ hζ h ∈ S from hh.symm ▸ ha
    refine ⟨⟨h, hmem⟩, h⁻¹ * g, by simp, ?_⟩
    have hx : KPGlobalProductPolarizationCharacter.pD F ζ hζ (h⁻¹ * g) = k := by
      rw [map_mul, map_inv, hh]
      simp
    intro y hy
    rw [hx]
    exact (mem_ann F ζ hζ K k).mp hk y hy
  · rintro ⟨h, x, rfl, hx⟩ y hy
    have hhS : KPGlobalProductPolarizationCharacter.pD F ζ hζ h.val ∈ S := by
      have hh := h.property
      exact hpre.le hh
    have hyS : KPGlobalProductPolarizationCharacter.pD F ζ hζ y.val ∈ S := by
      have hh := y.property
      exact hpre.le hh
    have hhorth : KPGlobalCubicIdelePairing.beta3 F ζ hζ
        (KPGlobalProductPolarizationCharacter.pD F ζ hζ h.val)
        (KPGlobalProductPolarizationCharacter.pD F ζ hζ y.val) = 1 := by
      apply (mem_ann F ζ hζ S _).mp
      · rwa [hself]
      · exact hyS
    rw [map_mul, (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).1, hhorth, hx _ hy, one_mul]

end
end DedekindZetaZeroFree.KPGlobalTorusFiniteStagesCofinality

end

section

open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalTorusFiniteStagesCofinality
noncomputable section
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 theorem diagonal_formula (t : KPGlobalTorusFunctionData.ordinaryTorus F) :
    KPGlobalCubicIdelePairing.diagonalPGL F (KPGlobalTorusFunctionData.torusRatio F t) = t.val := by
  let A := Classical.choose t.property
  have hA : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A = t.val ∧
      A 1 0 = 0 ∧ A 0 1 = 0 := Classical.choose_spec t.property
  let u := (KPGlobalTorusFunctionData.diagonal_entries_units F A hA.2.1 hA.2.2).1.unit
  let w := (KPGlobalTorusFunctionData.diagonal_entries_units F A hA.2.1 hA.2.2).2.unit
  have hu : (u : KPAdelicCoverRestrictedProduct.Adeles F) = A 0 0 := IsUnit.unit_spec _
  have hw : (w : KPAdelicCoverRestrictedProduct.Adeles F) = A 1 1 := IsUnit.unit_spec _
  have heq : A = KPGlobalCubicIdelePairing.diagonalHom F (u * w⁻¹) *
      Matrix.GeneralLinearGroup.scalar (Fin 2) w := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KPGlobalCubicIdelePairing.diagonalHom, KPGlobalCubicIdelePairing.diagonalMatrix,
        Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar, hu, hA.2.1, hA.2.2]
    exact hw.symm
  change QuotientGroup.mk' _ (KPGlobalCubicIdelePairing.diagonalHom F (u * w⁻¹)) = t.val
  rw [← hA.1, heq]
  have hs : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
      (Matrix.GeneralLinearGroup.scalar (Fin 2) w) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨w, rfl⟩
  rw [(QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)).map_mul, hs, mul_one]
 def torusPullbackBridge : KPGlobalTorusFunctionData.E F ζ hζ →* KPGlobalCubicIdelePairing.E F ζ hζ where
  toFun e := ⟨(e.val, KPGlobalTorusFunctionData.p F ζ hζ e),
    (diagonal_formula F ⟨_, e.property⟩).symm⟩
  map_one' := by apply Subtype.ext; exact Prod.ext rfl (map_one _)
  map_mul' x y := by apply Subtype.ext; exact Prod.ext rfl (map_mul _ _ _)

private theorem torusPullbackBridge_injective :
    Function.Injective (torusPullbackBridge F ζ hζ) := by
  intro x y h
  exact Subtype.ext (congrArg (fun t : KPGlobalCubicIdelePairing.E F ζ hζ => t.val.1) h)

private theorem commute_iff_beta (x y : KPGlobalTorusFunctionData.E F ζ hζ) :
    Commute x y ↔ KPGlobalCubicIdelePairing.beta3 F ζ hζ
      (KPGlobalProductPolarizationCharacter.pD F ζ hζ x) (KPGlobalProductPolarizationCharacter.pD F ζ hζ y) = 1 := by
  have h := KPGlobalCubicIdelePairing.commutator_annihilators F ζ hζ
    (torusPullbackBridge F ζ hζ x) (torusPullbackBridge F ζ hζ y)
  constructor
  · intro hc
    exact h.mp (hc.map (torusPullbackBridge F ζ hζ))
  · intro hb
    apply torusPullbackBridge_injective F ζ hζ
    simpa only [map_mul] using (h.mpr hb).eq

private theorem central_difference (x y : KPGlobalTorusFunctionData.E F ζ hζ)
    (h : KPGlobalProductPolarizationCharacter.pD F ζ hζ x =
      KPGlobalProductPolarizationCharacter.pD F ζ hζ y) :
    x * y⁻¹ ∈ KPGlobalTorusFunctionData.Z F ζ hζ := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply ((commute_iff_beta F ζ hζ (x * y⁻¹) g).mpr ?_).symm.eq
  rw [map_mul, map_inv, h, mul_inv_cancel]
  exact (KPGlobalCubicIdelePairing.beta3_radical_zero F ζ hζ 1).mpr rfl _

private theorem commutator_root (x y : KPGlobalTorusFunctionData.E F ζ hζ) :
    x * y * x⁻¹ * y⁻¹ =
      (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ
        (KPGlobalCubicIdelePairing.beta3 F ζ hζ
          (KPGlobalProductPolarizationCharacter.pD F ζ hζ x)
          (KPGlobalProductPolarizationCharacter.pD F ζ hζ y) ^ 4)).val := by
  apply Subtype.ext
  have h := congrArg (fun t : KPGlobalCubicIdelePairing.E F ζ hζ => t.val.1)
    (KPGlobalCubicIdelePairing.actual_torus_commutator F ζ hζ
      (torusPullbackBridge F ζ hζ x) (torusPullbackBridge F ζ hζ y))
  rw [KPGlobalCenterRationalCharacter.centralRoot_formula]
  exact h

 def normalizedB
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P) :
    KPGlobalProductPolarizationCharacter.B F ζ hζ P →* ℂˣ where
  toFun b := KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T b /
    KPGlobalCenterRationalCharacter.positiveComplex (KPGlobalCenterRationalCharacter.nu F ζ hζ b.val)
  map_one' := by simp
  map_mul' a b := by simp [div_mul_div_comm]

theorem right_level_lifts_force_orthogonality_and_phase
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)
    (hT : ∀ (b : KPGlobalProductPolarizationCharacter.B F ζ hζ P)
      (r : KPGlobalCenterRationalCharacter.R F ζ hζ), b.val = r.val →
      KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T b =
        KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ :
      (Q.H = KPGlobalCenterRationalCharacter.R F ζ hζ ∧
        ∀ (r : Q.H) (s : KPGlobalCenterRationalCharacter.R F ζ hζ), r.val = s.val →
          Q.character r = KPGlobalCenterRationalCharacter.lambdaR F ζ hζ s /
            KPGlobalCenterRationalCharacter.positiveComplex
              (KPGlobalCenterRationalCharacter.nu F ζ hζ s.val)) ∨
      (Q.H = KPGlobalProductPolarizationCharacter.B F ζ hζ P ∧
        ∀ (r : Q.H) (s : KPGlobalProductPolarizationCharacter.B F ζ hζ P), r.val = s.val →
          Q.character r = KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T s /
            KPGlobalCenterRationalCharacter.positiveComplex
              (KPGlobalCenterRationalCharacter.nu F ζ hζ s.val)))
    (J : Subgroup (KPGlobalTorusFunctionData.E F ζ hζ))
    (K : Subgroup (KPGlobalCubicIdelePairing.D F))
    (hKM : K ≤ KPGlobalProductPolarizationCharacter.M F ζ hζ P)
    (hlifts : ∀ d ∈ K, ∃ j : KPGlobalProductPolarizationCharacter.B F ζ hζ P,
      j.val ∈ J ∧ KPGlobalProductPolarizationCharacter.pD F ζ hζ j.val = d ∧
      KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T j /
        KPGlobalCenterRationalCharacter.positiveComplex
          (KPGlobalCenterRationalCharacter.nu F ζ hζ j.val) = 1)
    (f : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ Q)
    (hf : f ∈ KPGlobalTorusFunctionData.RightLevel Q.H Q.character.toMonoidHom J) :
    (∀ g : KPGlobalTorusFunctionData.E F ζ hζ, f.val g ≠ 0 →
      ∀ h : Q.H, KPGlobalProductPolarizationCharacter.pD F ζ hζ h.val ∈ K →
        KPGlobalCubicIdelePairing.beta3 F ζ hζ
          (KPGlobalProductPolarizationCharacter.pD F ζ hζ g)
          (KPGlobalProductPolarizationCharacter.pD F ζ hζ h.val) = 1) ∧
    (∀ k : KPGlobalProductPolarizationCharacter.B F ζ hζ P,
      KPGlobalProductPolarizationCharacter.pD F ζ hζ k.val ∈ K →
      ∀ x : KPGlobalTorusFunctionData.E F ζ hζ,
        (∀ y ∈ K, KPGlobalCubicIdelePairing.beta3 F ζ hζ
          (KPGlobalProductPolarizationCharacter.pD F ζ hζ x) y = 1) →
        f.val (x * k.val) =
          ((KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T k /
            KPGlobalCenterRationalCharacter.positiveComplex
              (KPGlobalCenterRationalCharacter.nu F ζ hζ k.val) : ℂˣ) : ℂ) * f.val x) := by
  let ψ := normalizedB F ζ hζ P T
  have agree (b : KPGlobalProductPolarizationCharacter.B F ζ hζ P)
      (hb : b.val ∈ Q.H) : Q.character ⟨b.val, hb⟩ = ψ b := by
    rcases hQ with ⟨hH, hc⟩ | ⟨hH, hc⟩
    · let r : KPGlobalCenterRationalCharacter.R F ζ hζ := ⟨b.val, hH ▸ hb⟩
      rw [hc ⟨b.val, hb⟩ r rfl]
      change _ = KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T b / _
      rw [hT b r rfl]
    · exact hc ⟨b.val, hb⟩ b rfl
  have right (g j : KPGlobalTorusFunctionData.E F ζ hζ) (hj : j ∈ J) :
      f.val (g * j) = f.val g :=
    KPGlobalTorusFunctionData.rightLevel_covariance Q.H Q.character.toMonoidHom J
      ⟨f, hf⟩ g j hj
  have centralchar (ε : rootsOfUnity 3 F) :
      Q.character ⟨(KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).val,
        Q.contains_center (KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε).property⟩ =
      KPGlobalTorusFunctionData.iota F ζ hζ ε := by
    let z := KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε
    let b : KPGlobalProductPolarizationCharacter.B F ζ hζ P :=
      ⟨z.val, KPGlobalProductPolarizationCharacter.center_le_B F ζ hζ P z.property⟩
    rw [agree b (Q.contains_center z.property)]
    change KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T b /
      KPGlobalCenterRationalCharacter.positiveComplex (KPGlobalCenterRationalCharacter.nu F ζ hζ z.val) = _
    rw [KPGlobalProductPolarizationCharacter.lambdaB_extends_center F ζ hζ P T b z rfl,
      KPGlobalCenterRationalCharacter.nu_centralRoot, map_one, div_one,
      KPGlobalCenterRationalCharacter.omegaA_genuine]
  constructor
  · intro g hg h hh
    obtain ⟨j, hjJ, hjp, hjψ⟩ := hlifts _ hh
    have hz := central_difference F ζ hζ h.val j.val hjp.symm
    have hjH : j.val ∈ Q.H := by
      have hm := Q.H.mul_mem (Q.H.inv_mem (Q.contains_center hz)) h.property
      simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] using hm
    have hjχ : Q.character ⟨j.val, hjH⟩ = 1 := (agree j hjH).trans hjψ
    let ε := KPGlobalCubicIdelePairing.beta3 F ζ hζ
      (KPGlobalProductPolarizationCharacter.pD F ζ hζ g)
      (KPGlobalProductPolarizationCharacter.pD F ζ hζ j.val) ^ 4
    let z := KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε
    have he : z.val * (j.val * g) = g * j.val := by
      rw [← commutator_root F ζ hζ g j.val]
      group
    have hc : f.val g = (KPGlobalTorusFunctionData.iota F ζ hζ ε : ℂ) * f.val g := by
      calc
        f.val g = f.val (g * j.val) := (right g j.val hjJ).symm
        _ = f.val (z.val * (j.val * g)) := congrArg f.val he.symm
        _ = (Q.character ⟨z.val, Q.contains_center z.property⟩ : ℂ) * f.val (j.val * g) :=
          f.property ⟨z.val, Q.contains_center z.property⟩ (j.val * g)
        _ = (KPGlobalTorusFunctionData.iota F ζ hζ ε : ℂ) * f.val g := by
          rw [centralchar ε, f.property ⟨j.val, hjH⟩ g]
          change _ * ((Q.character ⟨j.val, hjH⟩ : ℂ) * _) = _
          rw [hjχ]
          simp
    have hi : KPGlobalTorusFunctionData.iota F ζ hζ ε = 1 := by
      apply Units.ext
      exact (mul_right_cancel₀ hg (hc.symm.trans (one_mul (f.val g)).symm))
    apply (KPGlobalCubicIdelePairing.coefficient_annihilators F ζ hζ _ _).mp
    rw [← hjp]
    exact hi
  · intro k hk x hx
    obtain ⟨j, hjJ, hjp, hjψ⟩ := hlifts _ hk
    let b := k * j⁻¹
    have hz : b.val ∈ KPGlobalTorusFunctionData.Z F ζ hζ :=
      central_difference F ζ hζ k.val j.val hjp.symm
    have hbH := Q.contains_center hz
    have he : x * k.val = b.val * (x * j.val) := by
      have hc := Subgroup.mem_center_iff.mp hz x
      change x * k.val = (k.val * j.val⁻¹) * (x * j.val)
      calc
        x * k.val = (x * (k.val * j.val⁻¹)) * j.val := by group
        _ = ((k.val * j.val⁻¹) * x) * j.val := by exact congrArg (fun t => t * j.val) hc
        _ = (k.val * j.val⁻¹) * (x * j.val) := by group
    change ψ j = 1 at hjψ
    have hbψ : ψ b = ψ k := by
      change ψ (k * j⁻¹) = ψ k
      rw [map_mul, map_inv, hjψ, inv_one, mul_one]
    calc
      f.val (x * k.val) = f.val (b.val * (x * j.val)) := congrArg f.val he
      _ = (Q.character ⟨b.val, hbH⟩ : ℂ) * f.val (x * j.val) := f.property ⟨b.val, hbH⟩ _
      _ = (ψ k : ℂ) * f.val x := by rw [agree b hbH, hbψ, right x j.val hjJ]

end
end DedekindZetaZeroFree.KPGlobalTorusFiniteStagesCofinality

end

section
open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalTorusFiniteStagesCofinality
noncomputable section
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem smooth_level_has_scalar_phase_conditions
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)
    (hT : ∀ (b : KPGlobalProductPolarizationCharacter.B F ζ hζ P)
      (r : KPGlobalCenterRationalCharacter.R F ζ hζ), b.val = r.val →
      KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T b =
        KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ :
      (Q.H = KPGlobalCenterRationalCharacter.R F ζ hζ ∧
        ∀ (r : Q.H) (s : KPGlobalCenterRationalCharacter.R F ζ hζ), r.val = s.val →
          Q.character r = KPGlobalCenterRationalCharacter.lambdaR F ζ hζ s /
            KPGlobalCenterRationalCharacter.positiveComplex
              (KPGlobalCenterRationalCharacter.nu F ζ hζ s.val)) ∨
      (Q.H = KPGlobalProductPolarizationCharacter.B F ζ hζ P ∧
        ∀ (r : Q.H) (s : KPGlobalProductPolarizationCharacter.B F ζ hζ P), r.val = s.val →
          Q.character r = KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T s /
            KPGlobalCenterRationalCharacter.positiveComplex
              (KPGlobalCenterRationalCharacter.nu F ζ hζ s.val)))
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    ∃ K : Subgroup (KPGlobalCubicIdelePairing.D F),
      K ≤ KPGlobalProductPolarizationCharacter.M F ζ hζ P ∧
      IsCompact (K : Set (KPGlobalCubicIdelePairing.D F)) ∧
      IsOpen (K : Set (KPGlobalCubicIdelePairing.D F)) ∧
      K ⊓ KPGlobalPrincipalCubicLagrangian.A F = ⊥ ∧
      ∀ f : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ Q,
        f ∈ KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q U →
        (∀ g, (¬ ∃ (h : Q.H) (x : KPGlobalTorusFunctionData.E F ζ hζ),
        g = h.val * x ∧ ∀ k ∈ K,
          KPGlobalCubicIdelePairing.beta3 F ζ hζ
            (KPGlobalProductPolarizationCharacter.pD F ζ hζ x) k = 1) → f.val g = 0) ∧
      (∀ (k : KPGlobalProductPolarizationCharacter.B F ζ hζ P),
        KPGlobalProductPolarizationCharacter.pD F ζ hζ k.val ∈ K →
        ∀ (x : KPGlobalTorusFunctionData.E F ζ hζ),
          (∀ y ∈ K, KPGlobalCubicIdelePairing.beta3 F ζ hζ
            (KPGlobalProductPolarizationCharacter.pD F ζ hζ x) y = 1) →
          f.val (x * k.val) =
            ((KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T k /
              KPGlobalCenterRationalCharacter.positiveComplex
                (KPGlobalCenterRationalCharacter.nu F ζ hζ k.val) : ℂˣ) : ℂ) * f.val x) := by
  obtain ⟨K, hKM, hcompact, hopen, htransverse, hlifts⟩ :=
    (finite_torus_projection_and_phase_trivial_class_lifts F ζ hζ P T).2.2.2 U
  refine ⟨K, hKM, hcompact, hopen, htransverse, ?_⟩
  intro f hf
  have hfRight : f ∈ KPGlobalTorusFunctionData.RightLevel
      Q.H Q.character.toMonoidHom
      ((KPGlobalTorusFunctionData.globalLevel F ζ hζ U).comap
        (KPGlobalTorusFunctionData.torus F ζ hζ).subtype) := hf.2
  obtain ⟨horthogonal, hphase⟩ := right_level_lifts_force_orthogonality_and_phase
    F ζ hζ P T hT Q hQ _ K hKM hlifts f hfRight
  refine ⟨?_, hphase⟩
  intro g hg
  by_contra hnonzero
  have hH : Q.H = KPGlobalCenterRationalCharacter.R F ζ hζ ∨
      Q.H = KPGlobalProductPolarizationCharacter.B F ζ hζ P :=
    hQ.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  exact hg ((compact_intersection_annihilator_saturation
    F ζ hζ P Q.H hH K hcompact hopen g).mp (horthogonal g hnonzero))
end
end DedekindZetaZeroFree.KPGlobalTorusFiniteStagesCofinality

end

section

open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalTorusTensorFibers
noncomputable section
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem archSmooth_of_chart_character_one
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hchart : ∀ z : KPGlobalTorusFunctionData.TorusArch F,
      ∃ h : Q.H, h.val = KPGlobalTorusFunctionData.torusArchChart F ζ hζ z ∧
        Q.character h = 1)
    (f : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ Q) :
    f ∈ KPGlobalTorusFunctionData.ArchSmooth Q.H Q.character.toMonoidHom
      (KPGlobalTorusFunctionData.torusArchChart F ζ hζ)
      (KPGlobalTorusFunctionData.torusArchDomain F) := by
  intro g
  have he : (fun z => f.val (KPGlobalTorusFunctionData.torusArchChart F ζ hζ z * g)) =
      fun _ => f.val g := by
    funext z
    obtain ⟨h, hh, hc⟩ := hchart z
    rw [← hh, f.property h g]
    simp [hc]
  rw [he]
  exact contDiffOn_const

theorem scalar_phase_right_invariance
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (K : Subgroup (KPGlobalCubicIdelePairing.D F))
    (hKM : K ≤ KPGlobalProductPolarizationCharacter.M F ζ hζ P)
    (hiso : ∀ a ∈ K, ∀ b ∈ K, KPGlobalCubicIdelePairing.beta3 F ζ hζ a b = 1)
    (f : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ Q)
    (hsupport : ∀ g, (¬ ∃ (h : Q.H) (x : KPGlobalTorusFunctionData.E F ζ hζ),
      g = h.val * x ∧ ∀ y ∈ K,
        KPGlobalCubicIdelePairing.beta3 F ζ hζ
          (KPGlobalProductPolarizationCharacter.pD F ζ hζ x) y = 1) → f.val g = 0)
    (hphase : ∀ (b : KPGlobalProductPolarizationCharacter.B F ζ hζ P),
      KPGlobalProductPolarizationCharacter.pD F ζ hζ b.val ∈ K →
      ∀ (x : KPGlobalTorusFunctionData.E F ζ hζ),
        (∀ y ∈ K, KPGlobalCubicIdelePairing.beta3 F ζ hζ
          (KPGlobalProductPolarizationCharacter.pD F ζ hζ x) y = 1) →
        f.val (x * b.val) =
          ((KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T b /
            KPGlobalCenterRationalCharacter.positiveComplex
              (KPGlobalCenterRationalCharacter.nu F ζ hζ b.val) : ℂˣ) : ℂ) * f.val x)
    (j : KPGlobalTorusFunctionData.E F ζ hζ)
    (hj : KPGlobalProductPolarizationCharacter.pD F ζ hζ j ∈ K)
    (hchar : ∀ b : KPGlobalProductPolarizationCharacter.B F ζ hζ P, b.val = j →
      KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T b /
        KPGlobalCenterRationalCharacter.positiveComplex
          (KPGlobalCenterRationalCharacter.nu F ζ hζ b.val) = 1) :
    ∀ g, f.val (g * j) = f.val g := by
  let b : KPGlobalProductPolarizationCharacter.B F ζ hζ P := ⟨j, hKM hj⟩
  have hbj : b.val = j := rfl
  have htranslate (x : KPGlobalTorusFunctionData.E F ζ hζ) :
      (∀ y ∈ K, KPGlobalCubicIdelePairing.beta3 F ζ hζ
        (KPGlobalProductPolarizationCharacter.pD F ζ hζ (x * j)) y = 1) ↔
      (∀ y ∈ K, KPGlobalCubicIdelePairing.beta3 F ζ hζ
        (KPGlobalProductPolarizationCharacter.pD F ζ hζ x) y = 1) := by
    simp only [map_mul, (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).1]
    constructor <;> intro hx y hy
    · simpa only [hiso _ hj y hy, mul_one] using hx y hy
    · simpa only [hiso _ hj y hy, mul_one] using hx y hy
  intro g
  by_cases hg : ∃ (h : Q.H) (x : KPGlobalTorusFunctionData.E F ζ hζ),
      g = h.val * x ∧ ∀ y ∈ K, KPGlobalCubicIdelePairing.beta3 F ζ hζ
        (KPGlobalProductPolarizationCharacter.pD F ζ hζ x) y = 1
  · obtain ⟨h, x, rfl, hx⟩ := hg
    rw [mul_assoc, f.property h (x * j), f.property h x]
    have he := hphase b hj x hx
    rw [hchar b hbj] at he
    simpa using congrArg (fun z : ℂ => (Q.character h : ℂ) * z) he
  · rw [hsupport g hg]
    apply hsupport
    rintro ⟨h, x, hxg, hx⟩
    apply hg
    refine ⟨h, x * j⁻¹, ?_, ?_⟩
    · have he := congrArg (fun z => z * j⁻¹) hxg
      simpa only [mul_assoc, mul_inv_cancel, mul_one] using he
    · apply (htranslate (x * j⁻¹)).mp
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using hx

theorem scalar_phase_global_covariance
    {G : Type*} [Group G] (H N : Subgroup G) (χ : H →* ℂˣ)
    (f : KPGlobalTorusFunctionData.ScalarFunctions H χ)
    (hsupport : ∀ g, (¬ ∃ (h : H) (x : N), g = h.val * x.val) → f.val g = 0)
    (k : G) (hk : k ∈ N) (c : ℂ)
    (hphase : ∀ x : N, f.val (x.val * k) = c * f.val x.val) :
    ∀ g, f.val (g * k) = c * f.val g := by
  intro g
  by_cases hg : ∃ (h : H) (x : N), g = h.val * x.val
  · obtain ⟨h, x, rfl⟩ := hg
    rw [mul_assoc, f.property h (x.val * k), f.property h x.val, hphase x]
    ring
  · have hgk : ¬ ∃ (h : H) (x : N), g * k = h.val * x.val := by
      rintro ⟨h, x, hx⟩
      apply hg
      refine ⟨h, ⟨x.val * k⁻¹, N.mul_mem x.property (N.inv_mem hk)⟩, ?_⟩
      change g = h.val * (x.val * k⁻¹)
      rw [← mul_assoc, ← hx]
      simp
    rw [hsupport g hg, hsupport (g * k) hgk, mul_zero]

theorem scalar_phase_levels_cofinal
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)
    (hT : ∀ (b : KPGlobalProductPolarizationCharacter.B F ζ hζ P)
      (r : KPGlobalCenterRationalCharacter.R F ζ hζ), b.val = r.val →
      KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T b =
        KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ :
      (Q.H = KPGlobalCenterRationalCharacter.R F ζ hζ ∧
        ∀ (r : Q.H) (s : KPGlobalCenterRationalCharacter.R F ζ hζ), r.val = s.val →
          Q.character r = KPGlobalCenterRationalCharacter.lambdaR F ζ hζ s /
            KPGlobalCenterRationalCharacter.positiveComplex
              (KPGlobalCenterRationalCharacter.nu F ζ hζ s.val)) ∨
      (Q.H = KPGlobalProductPolarizationCharacter.B F ζ hζ P ∧
        ∀ (r : Q.H) (s : KPGlobalProductPolarizationCharacter.B F ζ hζ P), r.val = s.val →
          Q.character r = KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T s /
            KPGlobalCenterRationalCharacter.positiveComplex
              (KPGlobalCenterRationalCharacter.nu F ζ hζ s.val)))
    (S : Subgroup (KPGlobalCubicIdelePairing.D F) →
      Submodule ℂ (KPGlobalTorusFunctionData.TorusFunctions F ζ hζ Q))
    (hS : ∀ K f, f ∈ S K ↔
      (∀ g, (¬ ∃ (h : Q.H) (x : KPGlobalTorusFunctionData.E F ζ hζ),
        g = h.val * x ∧ ∀ k ∈ K,
          KPGlobalCubicIdelePairing.beta3 F ζ hζ
            (KPGlobalProductPolarizationCharacter.pD F ζ hζ x) k = 1) → f.val g = 0) ∧
      (∀ (k : KPGlobalProductPolarizationCharacter.B F ζ hζ P),
        KPGlobalProductPolarizationCharacter.pD F ζ hζ k.val ∈ K →
        ∀ (x : KPGlobalTorusFunctionData.E F ζ hζ),
          (∀ y ∈ K, KPGlobalCubicIdelePairing.beta3 F ζ hζ
            (KPGlobalProductPolarizationCharacter.pD F ζ hζ x) y = 1) →
          f.val (x * k.val) =
            ((KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T k /
              KPGlobalCenterRationalCharacter.positiveComplex
                (KPGlobalCenterRationalCharacter.nu F ζ hζ k.val) : ℂˣ) : ℂ) * f.val x)) :
    (∀ K : Subgroup (KPGlobalCubicIdelePairing.D F),
      K ≤ KPGlobalProductPolarizationCharacter.M F ζ hζ P →
      IsCompact (K : Set (KPGlobalCubicIdelePairing.D F)) →
      IsOpen (K : Set (KPGlobalCubicIdelePairing.D F)) →
      K ⊓ KPGlobalPrincipalCubicLagrangian.A F = ⊥ →
      ∃ U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
        S K ≤ KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q U) ∧
    (∀ U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      ∃ K : Subgroup (KPGlobalCubicIdelePairing.D F),
        K ≤ KPGlobalProductPolarizationCharacter.M F ζ hζ P ∧
        IsCompact (K : Set (KPGlobalCubicIdelePairing.D F)) ∧
        IsOpen (K : Set (KPGlobalCubicIdelePairing.D F)) ∧
        K ⊓ KPGlobalPrincipalCubicLagrangian.A F = ⊥ ∧
        KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q U ≤ S K) := by
  constructor
  · intro K hKM _hcompact hopen _hdisjoint
    obtain ⟨U, hU⟩ :=
      KPGlobalTorusFiniteStagesCofinality.finite_level_with_trivial_phase
        F ζ hζ P T K hKM hopen
    refine ⟨U, ?_⟩
    intro f hf
    obtain ⟨hsupport, hphase⟩ := (hS K f).mp hf
    constructor
    · exact archSmooth_of_chart_character_one F ζ hζ Q
        (KPGlobalTorusFiniteStagesCofinality.normalized_arch_chart_character_one
          F ζ hζ P T Q hQ) f
    · intro j
      apply Subtype.ext
      funext g
      obtain ⟨hj, hchar⟩ := hU j.val j.property
      exact scalar_phase_right_invariance F ζ hζ P T Q K hKM
        (fun a ha b hb =>
          (KPGlobalProductPolarizationCharacter.M_maximal_isotropic F ζ hζ P).1
            a (hKM ha) b (hKM hb))
        f hsupport hphase j.val hj hchar g
  · intro U
    obtain ⟨K, hKM, hcompact, hopen, hdisjoint, hconditions⟩ :=
      KPGlobalTorusFiniteStagesCofinality.smooth_level_has_scalar_phase_conditions
        F ζ hζ P T hT Q hQ U
    refine ⟨K, hKM, hcompact, hopen, hdisjoint, ?_⟩
    intro f hf
    exact (hS K f).mpr (hconditions f hf)
end
end DedekindZetaZeroFree.KPGlobalTorusTensorFibers

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.FiniteTensorFunctionalsAndSmoothLevels
section







section

open scoped NumberField Classical ComplexOrder
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalTorusTensorFibers
noncomputable section

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
open KPAdelicCoverRestrictedProduct
private theorem raw_diagonal (g : KPGlobalTorusFunctionData.E F ζ hζ)
    (x : RestrictedCover F ζ hζ)
    (hx : scalarQuotient F ζ hζ (amalgamation F ζ hζ x) = g.val) :
    ∀ v, (x v).g 1 0 = 0 ∧ (x v).g 0 1 = 0 := by
  obtain ⟨A, hA, h10, h01⟩ := g.property
  have he : QuotientGroup.mk' (scalarSubgroup F) (restrictedProjection F ζ hζ x) =
      QuotientGroup.mk' (scalarSubgroup F) A := by
    change pglProjection F ζ hζ (scalarQuotient F ζ hζ (amalgamation F ζ hζ x)) = _
    rw [hx, hA]
  obtain ⟨s, ⟨u, hu⟩, hs⟩ := (QuotientGroup.mk'_eq_mk' (scalarSubgroup F)).mp he
  have hm : restrictedProjection F ζ hζ x = A * (Matrix.GeneralLinearGroup.scalar (Fin 2) u)⁻¹ := by
    rw [← hu] at hs
    exact eq_mul_inv_of_mul_eq hs
  have hd : (restrictedProjection F ζ hζ x) 1 0 = 0 ∧
      (restrictedProjection F ζ hζ x) 0 1 = 0 := by
    rw [hm]
    simp [Matrix.GeneralLinearGroup.coe_mul, ← map_inv,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply, Matrix.scalar, h10, h01]
  intro v
  have h := congrArg (adeleEval F v) hd.1
  have h' := congrArg (adeleEval F v) hd.2
  have hev := restrictedProjection_eval F ζ hζ x v
  have hh := congrArg (fun M : KPLocalCover.LocalGL2 F v => M 1 0) hev
  have hh' := congrArg (fun M : KPLocalCover.LocalGL2 F v => M 0 1) hev
  exact ⟨hh.symm.trans (by simpa [matrixEval] using h),
    hh'.symm.trans (by simpa [matrixEval] using h')⟩

private theorem raw_image_torus (x : RestrictedCover F ζ hζ)
    (hd : ∀ v, (x v).g 1 0 = 0 ∧ (x v).g 0 1 = 0) :
    scalarQuotient F ζ hζ (amalgamation F ζ hζ x) ∈ KPGlobalTorusFunctionData.E F ζ hζ := by
  refine ⟨restrictedProjection F ζ hζ x, rfl, ?_, ?_⟩
  · apply Prod.ext
    · funext w; exact (hd (Sum.inl w)).1
    · apply RestrictedProduct.ext; intro q; exact (hd (Sum.inr q)).1
  · apply Prod.ext
    · funext w; exact (hd (Sum.inl w)).2
    · apply RestrictedProduct.ext; intro q; exact (hd (Sum.inr q)).2

private theorem arch_mem_B
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ) (x : RestrictedCover F ζ hζ)
    (hd : ∀ v, (x v).g 1 0 = 0 ∧ (x v).g 0 1 = 0)
    (hf : ∀ q, x (Sum.inr q) = 1) :
    (⟨scalarQuotient F ζ hζ (amalgamation F ζ hζ x), raw_image_torus F ζ hζ x hd⟩ :
      KPGlobalTorusFunctionData.E F ζ hζ) ∈ KPGlobalProductPolarizationCharacter.B F ζ hζ P := by
  let e : KPGlobalTorusFunctionData.E F ζ hζ :=
    ⟨scalarQuotient F ζ hζ (amalgamation F ζ hζ x), raw_image_torus F ζ hζ x hd⟩
  change ∀ v, KPGlobalCubicIdelePairing.classComparison F
    (KPGlobalProductPolarizationCharacter.pD F ζ hζ e) v ∈ (P.localData v).L
  intro v
  cases v with
  | inl w => rw [P.complex_full]; trivial
  | inr q =>
    change KPGlobalCubicIdelePairing.localClass F (Sum.inr q)
      (KPGlobalCubicIdelePairing.ideleEval F (Sum.inr q) (KPGlobalTorusFunctionData.p F ζ hζ e)) ∈ _
    have hmat : (restrictedProjection F ζ hζ x) 1 0 = 0 ∧
        (restrictedProjection F ζ hζ x) 0 1 = 0 := by
      constructor
      · apply Prod.ext
        · funext w; exact (hd (Sum.inl w)).1
        · apply RestrictedProduct.ext; intro q; exact (hd (Sum.inr q)).1
      · apply Prod.ext
        · funext w; exact (hd (Sum.inl w)).2
        · apply RestrictedProduct.ext; intro q; exact (hd (Sum.inr q)).2
    have hr := KPGlobalTorusFunctionData.ratio_formula F
      ⟨_, e.property⟩ (restrictedProjection F ζ hζ x) rfl hmat.1 hmat.2
    have heval : KPGlobalCubicIdelePairing.ideleEval F (Sum.inr q)
        (KPGlobalTorusFunctionData.p F ζ hζ e) = 1 := by
      apply Units.ext
      have h := congrArg (adeleEval F (Sum.inr q)) hr
      have hev := restrictedProjection_eval F ζ hζ x (Sum.inr q)
      rw [hf q, map_one] at hev
      have h00 := congrArg (fun M : KPLocalCover.LocalGL2 F (Sum.inr q) => M 0 0) hev
      have h11 := congrArg (fun M : KPLocalCover.LocalGL2 F (Sum.inr q) => M 1 1) hev
      have h00' : adeleEval F (Sum.inr q) ((restrictedProjection F ζ hζ x) 0 0) = 1 := by
        simpa [matrixEval] using h00
      have h11' : adeleEval F (Sum.inr q) ((restrictedProjection F ζ hζ x) 1 1) = 1 := by
        simpa [matrixEval] using h11
      change adeleEval F (Sum.inr q)
        ((KPGlobalTorusFunctionData.torusRatio F ⟨_, e.property⟩ : Ideles F) : Adeles F) = 1
      simpa [map_mul, IsUnit.unit_spec, h00', h11'] using h
    rw [heval, map_one]
    exact (P.localData (Sum.inr q)).L.one_mem

theorem raw_product_polarization_finite_coset_cover
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hH : Q.H = KPGlobalProductPolarizationCharacter.B F ζ hζ P)
    (g : KPGlobalTorusFunctionData.E F ζ hζ) :
    ∃ (b : Q.H) (a : KPGlobalTorusFunctionData.E F ζ hζ)
      (raw : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
      (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q),
      g = b.val * a ∧
      (∀ w : InfinitePlace F, raw (Sum.inl w) = 1) ∧
      (∀ q, (t q).val = KPPGLLocalCover.coverQuotient F ζ hζ
        (Sum.inr q) (raw (Sum.inr q))) ∧
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ raw) = a.val := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective (splitScalarSubgroup F ζ hζ) g.val
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (M F ζ hζ) u
  have hxg : scalarQuotient F ζ hζ (amalgamation F ζ hζ x) = g.val :=
    (congrArg (scalarQuotient F ζ hζ) hx).trans hu
  have hd := raw_diagonal F ζ hζ g x hxg
  let xi : RestrictedCover F ζ hζ :=
    ⟨fun v => match v with | Sum.inl w => x (Sum.inl w) | Sum.inr _ => 1,
      Filter.Eventually.of_forall (by intro v; cases v <;> simp [compact, Subgroup.one_mem])⟩
  let xf : RestrictedCover F ζ hζ :=
    ⟨fun v => match v with | Sum.inl _ => 1 | Sum.inr q => x (Sum.inr q),
      x.property.mono (by
        intro v hv
        cases v with
        | inl w => trivial
        | inr q => exact hv)⟩
  have hdi : ∀ v, (xi v).g 1 0 = 0 ∧ (xi v).g 0 1 = 0 := by
    intro v; cases v with
    | inl w => exact hd (Sum.inl w)
    | inr q => simp [xi, KPLocalCover.one_g]
  have hdf : ∀ v, (xf v).g 1 0 = 0 ∧ (xf v).g 0 1 = 0 := by
    intro v; cases v with
    | inl w => simp [xf, KPLocalCover.one_g]
    | inr q => exact hd (Sum.inr q)
  let bi : KPGlobalTorusFunctionData.E F ζ hζ :=
    ⟨scalarQuotient F ζ hζ (amalgamation F ζ hζ xi), raw_image_torus F ζ hζ xi hdi⟩
  have hb : bi ∈ Q.H := by
    rw [hH]
    exact arch_mem_B F ζ hζ P xi hdi (fun _ => rfl)
  let af : KPGlobalTorusFunctionData.E F ζ hζ :=
    ⟨scalarQuotient F ζ hζ (amalgamation F ζ hζ xf), raw_image_torus F ζ hζ xf hdf⟩
  have ht : ∀ q, KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (xf (Sum.inr q)) ∈
      KPLocalExceptionalConstruction.actualTorus F ζ hζ q := by
    intro q
    refine ⟨(xf (Sum.inr q)).g, rfl, (hdf (Sum.inr q)).1, (hdf (Sum.inr q)).2⟩
  refine ⟨⟨bi, hb⟩, af, xf, fun q => ⟨_, ht q⟩, ?_,
    (fun _ => rfl), (fun _ => rfl), rfl⟩
  apply Subtype.ext
  change g.val = scalarQuotient F ζ hζ (amalgamation F ζ hζ xi) *
    scalarQuotient F ζ hζ (amalgamation F ζ hζ xf)
  rw [← map_mul, ← map_mul, ← hxg]
  congr 2
  apply RestrictedProduct.ext
  intro v
  change x v = xi v * xf v
  cases v <;> simp [xi, xf]

end
end DedekindZetaZeroFree.KPGlobalTorusTensorFibers

end

section

open scoped NumberField Classical ComplexOrder
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalTorusTensorFibers
noncomputable section

private theorem diagonal_torus_closed
    (F : Type) [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F)) :
    IsClosed (KPRankOneInduction.diagonalTorus F q : Set (KPRankOneInduction.PGL2 F q)) := by
  apply (QuotientGroup.isQuotientMap_mk
    (Subgroup.center (KPRankOneInduction.GL2 F q))).isClosed_preimage.mp
  have he : Matrix.ProjGenLinGroup.mk ⁻¹'
      (KPRankOneInduction.diagonalTorus F q : Set _) =
      {A : KPRankOneInduction.GL2 F q | A 1 0 = 0 ∧ A 0 1 = 0} := by
    ext A
    constructor
    · rintro ⟨B, hB, h10, h01⟩
      obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hB
      rw [← hu]
      simp [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.mul_apply, Matrix.scalar, Fin.sum_univ_two, h01, h10]
    · intro h
      exact ⟨A, rfl, h⟩
  change IsClosed ((Matrix.ProjGenLinGroup.mk :
    KPRankOneInduction.GL2 F q → KPRankOneInduction.PGL2 F q) ⁻¹'
    (KPRankOneInduction.diagonalTorus F q : Set (KPRankOneInduction.PGL2 F q)))
  rw [he]
  have hc (i j : Fin 2) : Continuous (fun A : KPRankOneInduction.GL2 F q => A i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp
      (Units.continuous_val : Continuous (fun A : KPRankOneInduction.GL2 F q =>
        (A : Matrix (Fin 2) (Fin 2) (q.adicCompletion F)))))
  exact (isClosed_eq (hc 1 0) continuous_const).inter
    (isClosed_eq (hc 0 1) continuous_const)

theorem raw_local_vector_compact_norm_one_stabilizer
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)
    (C : RawLocalScalarData F ζ hζ P T)
    (q : HeightOneSpectrum (𝓞 F))
    (f : KPLocalStoneVonNeumann.InducedModule (C.polarization q)) :
    ∃ K : OpenSubgroup (KPLocalExceptionalConstruction.actualTorus F ζ hζ q),
      IsCompact (K : Set (KPLocalExceptionalConstruction.actualTorus F ζ hζ q)) ∧
      (∀ k : K, KPLocalStoneVonNeumann.tau (C.polarization q) k.val f = f) ∧
      (∀ k : K, KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
        ((C.canonical q).borel.coordinate k.val) = 1) := by
  let S := C.canonical q
  let ht := KPPGLLocalCover.finite_topological_cover F ζ hζ q
    (KPAdelicCoverRestrictedProduct.depth F ζ hζ q)
    (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)
  have hp : Continuous (KPLocalSmoothRepresentation.projection F ζ hζ q) :=
    (by
      letI := KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr q)
      apply (QuotientGroup.isQuotientMap_mk
        (KPPGLLocalCover.scalarSubgroup F (Sum.inr q))).continuous_iff.mpr
      exact QuotientGroup.continuous_mk :
        Continuous (KPLocalSmoothRepresentation.ordinaryPGLMap F q)).comp
          ht.2.2.2.1.continuous
  have hclosed : IsClosed
      (KPLocalExceptionalConstruction.actualTorus F ζ hζ q : Set
        (KPLocalExceptionalConstruction.ActualCover F ζ hζ q)) :=
    (diagonal_torus_closed F q).preimage hp
  let U := OpenSubgroup.comap
    (KPLocalExceptionalConstruction.actualTorus F ζ hζ q).subtype
    continuous_subtype_val S.iwasawa.compact.toOpenSubgroup
  have hUc : IsCompact (U : Set (KPLocalExceptionalConstruction.actualTorus F ζ hζ q)) :=
    hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage S.iwasawa.compact.isCompact
  obtain ⟨J, hJ⟩ := KPLocalStoneVonNeumann.tau_smooth S.heisenberg (C.polarization q) f
  refine ⟨J ⊓ U, hUc.inter_left J.isClosed, ?_, ?_⟩
  · intro k
    exact hJ k.val k.property.1
  · intro k
    have hnorm : KPLocalPrincipalSeries.localAbs (q.adicCompletion F)
        (S.borel.coordinate k.val) = 1 := by
      have h := S.iwasawa.intersection_norm (S.borel.torus k.val) (by
        rw [S.torus_full]
        exact k.property.2)
      change KPLocalPrincipalSeries.localAbs (q.adicCompletion F)
        (S.borel.coordinate (S.borel.retract (S.borel.torus k.val))) = 1 at h
      simpa only [S.borel.retract_torus] using h
    have hroot : Real.rpow
        (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
          (S.borel.coordinate k.val)) (1 / 6 : ℝ) = 1 := by
      have h := congrArg (fun u : ℂˣ => (u : ℂ))
        (ProductPolarization.fullnorm_bridgefinite F q (S.borel.coordinate k.val))
      have hc : (Real.rpow
          (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
            (S.borel.coordinate k.val)) (1 / 6 : ℝ) : ℂ) = 1 := by
        simpa [KPGlobalCenterRationalCharacter.positiveComplex,
          KPGlobalCenterRationalCharacter.sixthPower, ActualFiniteTorus.normUnit,
          KPLocalPrincipalSeries.normPower, hnorm, NNReal.coe_rpow] using h
      exact_mod_cast hc
    apply NNReal.eq
    exact (Real.rpow_left_inj (by positivity) (by positivity)
      (by norm_num : (1 / 6 : ℝ) ≠ 0)).mp (by simpa using hroot)

end
end DedekindZetaZeroFree.KPGlobalTorusTensorFibers

end

section

open scoped NumberField Classical ComplexOrder Topology NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalTorusTensorFibers
noncomputable section
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology
attribute [local instance] KPAdelicCoverRestrictedProduct.pglLocalTopology

private theorem local_subordinate (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (q : HeightOneSpectrum (𝓞 F))
    (K : OpenSubgroup (KPLocalExceptionalConstruction.actualTorus F ζ hζ q)) :
    ∃ L : CompactOpenLevel (KPLocalExceptionalConstruction.ActualCover F ζ hζ q),
      ∀ t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q,
        t.val ∈ L.toOpenSubgroup → t ∈ K := by
  obtain ⟨V, hV, he⟩ := isOpen_induced_iff.mp K.isOpen
  have h1 : (1 : KPLocalExceptionalConstruction.ActualCover F ζ hζ q) ∈ V := by
    change (1 : KPLocalExceptionalConstruction.actualTorus F ζ hζ q).val ∈ V
    rw [← Set.mem_preimage, he]
    exact K.one_mem
  obtain ⟨L, hL⟩ := KPLocalPrincipalSeriesCuspidalExclusion.actual_cover_compact_open_basis
    F ζ hζ q (KPAdelicCoverRestrictedProduct.depth F ζ hζ q)
    (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q) V (hV.mem_nhds h1)
  refine ⟨L, ?_⟩
  intro t ht
  change t ∈ (K : Set _)
  rw [← he]
  exact hL ht
private theorem norm_one_bridge (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (q : HeightOneSpectrum (𝓞 F)) (y : (q.adicCompletion F)ˣ)
    (h : KPLocalPrincipalSeries.localAbs (q.adicCompletion F) y = 1) :
    KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q) y = 1 := by
  have hb := congrArg (fun u : ℂˣ => (u : ℂ))
    (ProductPolarization.fullnorm_bridgefinite F q y)
  have he : ((KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q) y ^
      (1 / 6 : ℝ) : ℝ≥0) : ℂ) = 1 := by
    simpa [KPGlobalCenterRationalCharacter.positiveComplex,
      KPGlobalCenterRationalCharacter.sixthPower, ActualFiniteTorus.normUnit,
      KPLocalPrincipalSeries.normPower, h, NNReal.coe_rpow] using hb
  apply NNReal.rpow_left_injective (by norm_num : (1 / 6 : ℝ) ≠ 0)
  apply NNReal.eq
  apply Complex.ofReal_injective
  simpa using he

theorem raw_finite_level_subordinate_to_local_torus_subgroups
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
    (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)
    (C : RawLocalScalarData F ζ hζ P T)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S)
    (K : ∀ q : S, OpenSubgroup
      (KPLocalExceptionalConstruction.actualTorus F ζ hζ q.val))
    (hcompact : ∀ q : S, IsCompact
      (K q : Set (KPLocalExceptionalConstruction.actualTorus F ζ hζ q.val)))
    (hnorm : ∀ (q : S) (k : K q),
      KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q.val)
        ((C.canonical q.val).borel.coordinate k.val) = 1) :
    ∃ J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      ∀ j : KPGlobalTorusFunctionData.E F ζ hζ,
        j ∈ (KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
          (KPGlobalTorusFunctionData.torus F ζ hζ).subtype →
        ∃ (raw : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
          (k : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q),
          (∀ w : InfinitePlace F, raw (Sum.inl w) = 1) ∧
          (∀ q, (k q).val = KPPGLLocalCover.coverQuotient F ζ hζ
            (Sum.inr q) (raw (Sum.inr q))) ∧
          KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
            (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ raw) = j.val ∧
          (∀ q : S, k q.val ∈ K q) ∧
          (∀ q, q ∉ S → k q ∈ KPLocalGoodSphericalImage.compactTorus
            (C.canonical q).borel (C.canonical q).iwasawa) ∧
          (∀ q, KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
            ((C.canonical q).borel.coordinate (k q)) = 1) := by
  classical
  obtain ⟨L, hL⟩ := Classical.axiomOfChoice (fun q : S =>
    local_subordinate F ζ hζ q.val (K q))
  let D : ActualFiniteFactor.ProductLevelData F ζ hζ :=
    ⟨fun q => if h : q ∈ S then
      ⟨⟨(L ⟨q, h⟩).toOpenSubgroup.toSubgroup, (L ⟨q, h⟩).toOpenSubgroup.isOpen⟩,
        (L ⟨q, h⟩).isCompact⟩ else
      ⟨⟨(C.canonical q).iwasawa.compact.toOpenSubgroup.toSubgroup,
        (C.canonical q).iwasawa.compact.toOpenSubgroup.isOpen⟩,
        (C.canonical q).iwasawa.compact.isCompact⟩, by
      filter_upwards [S.eventually_cofinite_notMem,
        (KPAdelicCoverRestrictedProduct.bad_finite F).eventually_cofinite_notMem] with q hq hb
      simp only [dif_neg hq]
      obtain ⟨ht, hc⟩ := C.actual_compact q (fun he => hq (hS he))
      rw [hc]
      change (KPLocalExceptionalConstruction.actualGoodCompactSplit F ζ hζ q ht).range =
        (KPAdelicCoverRestrictedProduct.finiteCompact F ζ hζ q).map
          (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q))
      simp only [KPAdelicCoverRestrictedProduct.finiteCompact, dif_neg hb]
      rw [KPLocalExceptionalConstruction.actualGoodCompactSplit, MonoidHom.range_comp]⟩
  have hf := KPGlobalTorusFiniteStagesCofinality.finitePart_eq_closure F ζ hζ
  have hc := ActualFiniteFactor.productSubgroup_compact_open F ζ hζ D
  rw [← hf] at hc
  let J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ :=
    ⟨⟨(ActualFiniteFactor.productSubgroup F ζ hζ D).comap
      (KPGlobalTorusFunctionData.finitePart F ζ hζ).subtype, hc.2⟩, hc.1⟩
  refine ⟨J, ?_⟩
  intro j hj
  obtain ⟨u, hu, heu⟩ := hj
  obtain ⟨raw, hr, he⟩ := hu
  have heglobal : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ raw) = j.val :=
    he.trans heu
  have hd : ∀ v, (raw v).g 1 0 = 0 ∧ (raw v).g 0 1 = 0 := by
    obtain ⟨A, hA, h10, h01⟩ := j.property
    have heq : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
        (KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ raw) =
        QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A := by
      change KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
        (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
          (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ raw)) = _
      rw [heglobal, hA]
    obtain ⟨s, ⟨a, ha⟩, hs⟩ :=
      (QuotientGroup.mk'_eq_mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)).mp heq
    have hm : KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ raw =
        A * (Matrix.GeneralLinearGroup.scalar (Fin 2) a)⁻¹ := by
      rw [← ha] at hs
      exact eq_mul_inv_of_mul_eq hs
    have hdiag : (KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ raw) 1 0 = 0 ∧
        (KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ raw) 0 1 = 0 := by
      rw [hm]
      simp [Matrix.GeneralLinearGroup.coe_mul, ← map_inv,
        Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply, Matrix.scalar, h10, h01]
    intro v
    have hv := KPAdelicCoverRestrictedProduct.restrictedProjection_eval F ζ hζ raw v
    have hv10 := congrArg (fun M : KPLocalCover.LocalGL2 F v => M 1 0) hv
    have hv01 := congrArg (fun M : KPLocalCover.LocalGL2 F v => M 0 1) hv
    exact ⟨hv10.symm.trans (by simpa [KPAdelicCoverRestrictedProduct.matrixEval] using
      (congrArg (KPAdelicCoverRestrictedProduct.adeleEval F v) hdiag.1)),
      hv01.symm.trans (by simpa [KPAdelicCoverRestrictedProduct.matrixEval] using
        (congrArg (KPAdelicCoverRestrictedProduct.adeleEval F v) hdiag.2))⟩
  let k (q : HeightOneSpectrum (𝓞 F)) :
      KPLocalExceptionalConstruction.actualTorus F ζ hζ q :=
    ⟨KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q)),
      ⟨(raw (Sum.inr q)).g, rfl, (hd (Sum.inr q)).1, (hd (Sum.inr q)).2⟩⟩
  have hk : ∀ q, (k q).val ∈ (D.localLevel q).toOpenSubgroup :=
    fun q => Subgroup.mem_iInf.mp hr.2 q
  have hkS : ∀ q : S, k q.val ∈ K q := by
    intro q
    apply hL q
    have ht := hk q.val
    change (k q.val).val ∈ ((D.localLevel q.val).toOpenSubgroup : Subgroup _) at ht
    change (k q.val).val ∈ ((L q).toOpenSubgroup : Subgroup _)
    simpa only [D, dif_pos q.property] using ht
  have hkI : ∀ q, q ∉ S → (k q).val ∈ (C.canonical q).iwasawa.compact.toOpenSubgroup := by
    intro q hq
    have ht := hk q
    change (k q).val ∈ ((D.localLevel q).toOpenSubgroup : Subgroup _) at ht
    change (k q).val ∈ ((C.canonical q).iwasawa.compact.toOpenSubgroup : Subgroup _)
    simpa only [D, dif_neg hq] using ht
  refine ⟨raw, k, hr.1, fun _ => rfl, heglobal, hkS, ?_, ?_⟩
  · intro q hq
    change ((C.canonical q).borel.torus (k q) :
      KPLocalExceptionalConstruction.ActualCover F ζ hζ q) ∈
        (C.canonical q).iwasawa.compact.toOpenSubgroup
    rw [(C.canonical q).torus_full]
    exact hkI q hq
  · intro q
    by_cases hq : q ∈ S
    · exact hnorm ⟨q, hq⟩ ⟨k q, hkS ⟨q, hq⟩⟩
    · apply norm_one_bridge F ζ hζ q
      have hn := (C.canonical q).iwasawa.intersection_norm
        ((C.canonical q).borel.torus (k q)) (by
          rw [(C.canonical q).torus_full]
          exact hkI q hq)
      simpa only [(C.canonical q).borel.retract_torus] using hn

end
end DedekindZetaZeroFree.KPGlobalTorusTensorFibers

end

section

open scoped NumberField Classical ComplexOrder
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalTorusTensorFibers
noncomputable section
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
variable (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)

theorem raw_pure_scalar_archSmooth
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : RawUnitProductModel F ζ hζ P T Q)
    (v : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ Q) :
    v ∈ KPGlobalTorusFunctionData.ArchSmooth Q.H Q.character.toMonoidHom
      (KPGlobalTorusFunctionData.torusArchChart F ζ hζ)
      (KPGlobalTorusFunctionData.torusArchDomain F) := by
  apply archSmooth_of_chart_character_one F ζ hζ Q
  exact KPGlobalTorusFiniteStagesCofinality.normalized_arch_chart_character_one
    F ζ hζ P T Q (Or.inr hQ)

theorem raw_local_evaluation_right_invariant
    (C : RawLocalScalarData F ζ hζ P T)
    (q : HeightOneSpectrum (𝓞 F))
    (f : KPLocalStoneVonNeumann.InducedModule (C.polarization q))
    (k : KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (hfix : KPLocalStoneVonNeumann.tau (C.polarization q) k f = f)
    (hnorm : KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
      ((C.canonical q).borel.coordinate k) = 1)
    (t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q) :
    C.evaluation q f (t * k) = C.evaluation q f t := by
  have hf : f.val (t * k) = f.val t :=
    congrArg (fun v : KPLocalStoneVonNeumann.InducedModule (C.polarization q) => v.val t)
      hfix
  rw [C.evaluation_formula, C.evaluation_formula, hf, map_mul]
  have hn : KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
      ((C.canonical q).borel.coordinate t * (C.canonical q).borel.coordinate k) =
      KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
        ((C.canonical q).borel.coordinate t) := by
    change ‖((C.canonical q).borel.coordinate t *
      (C.canonical q).borel.coordinate k : (q.adicCompletion F)ˣ).val‖₊ = _
    change ‖((C.canonical q).borel.coordinate k).val‖₊ = 1 at hnorm
    simp only [Units.val_mul, nnnorm_mul, hnorm, mul_one]
    rfl
  rw [hn]

theorem raw_reference_fixed_of_character_one
    (C : RawLocalScalarData F ζ hζ P T)
    (q : HeightOneSpectrum (𝓞 F))
    (k : (C.polarization q).L.comap (C.canonical q).heisenberg.π)
    (hk : (C.polarization q).ωL k = 1) :
    KPLocalStoneVonNeumann.tau (C.polarization q) k.val (C.reference q) =
      C.reference q := by
  apply Subtype.ext
  funext t
  change (C.reference q).val (t * k.val) = (C.reference q).val t
  have hmem : (C.canonical q).heisenberg.π (t * k.val) ∈ (C.polarization q).L ↔
      (C.canonical q).heisenberg.π t ∈ (C.polarization q).L := by
    rw [map_mul]
    exact (C.polarization q).L.mul_mem_cancel_right k.property
  rw [C.reference_formula, C.reference_formula]
  split_ifs with htk ht ht
  · have he : (⟨t * k.val, htk⟩ :
        (C.polarization q).L.comap (C.canonical q).heisenberg.π) =
        ⟨t, ht⟩ * k := rfl
    rw [he, map_mul, hk, mul_one]
  · exact False.elim (ht (hmem.mp htk))
  · exact False.elim (htk (hmem.mpr ht))
  · rfl

theorem raw_reference_compact_fixed
    (C : RawLocalScalarData F ζ hζ P T)
    (q : HeightOneSpectrum (𝓞 F)) (hq : q ∉ C.exceptional) :
    C.reference q ∈ fixedSubmodule (KPLocalStoneVonNeumann.tau (C.polarization q))
      (KPLocalGoodSphericalImage.compactTorus (C.canonical q).borel
        (C.canonical q).iwasawa) := by
  intro k
  have hpol : (C.canonical q).heisenberg.π k.val ∈ (C.polarization q).L := by
    rw [← (C.unramified q hq).polarization_image]
    exact Subgroup.mem_map.mpr ⟨k.val, k.property, rfl⟩
  exact raw_reference_fixed_of_character_one F ζ hζ P T C q ⟨k.val, hpol⟩
    ((C.unramified q hq).character_trivial k hpol)

theorem raw_pure_scalar_smooth_level_of_raw_lifts
    (C : RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : RawUnitProductModel F ζ hζ P T Q)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (f : ∀ q : S, KPLocalStoneVonNeumann.InducedModule (C.polarization q))
    (v : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ Q)
    (hv : RawPureScalarFormula F ζ hζ P T C Q S f v)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (hcover : ∀ g : KPGlobalTorusFunctionData.E F ζ hζ,
      ∃ (b : Q.H) (a : KPGlobalTorusFunctionData.E F ζ hζ)
        (raw : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
        (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q),
        g = b.val * a ∧
        (∀ w : InfinitePlace F, raw (Sum.inl w) = 1) ∧
        (∀ q, (t q).val = KPPGLLocalCover.coverQuotient F ζ hζ
          (Sum.inr q) (raw (Sum.inr q))) ∧
        KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
          (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ raw) = a.val)
    (hlifts : ∀ j : KPGlobalTorusFunctionData.E F ζ hζ,
      j ∈ (KPGlobalTorusFunctionData.globalLevel F ζ hζ J).comap
        (KPGlobalTorusFunctionData.torus F ζ hζ).subtype →
      ∃ (raw : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
        (k : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q),
        (∀ w : InfinitePlace F, raw (Sum.inl w) = 1) ∧
        (∀ q, (k q).val = KPPGLLocalCover.coverQuotient F ζ hζ
          (Sum.inr q) (raw (Sum.inr q))) ∧
        KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
          (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ raw) = j.val ∧
        (∀ q, KPLocalStoneVonNeumann.tau (C.polarization q) (k q)
          (if h : q ∈ S then f ⟨q, h⟩ else C.reference q) =
          (if h : q ∈ S then f ⟨q, h⟩ else C.reference q)) ∧
        (∀ q, KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
          ((C.canonical q).borel.coordinate (k q)) = 1)) :
    v ∈ KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q J := by
  refine ⟨raw_pure_scalar_archSmooth F ζ hζ P T Q hQ v, ?_⟩
  intro j
  ext g
  change v.val (g * j.val) = v.val g
  obtain ⟨b, a, raw, t, rfl, hraw, ht, ha⟩ := hcover g
  obtain ⟨rj, k, hrj, hk, hj, hfix, hnorm⟩ := hlifts j.val j.property
  rw [mul_assoc, v.property b, v.property b]
  congr 1
  rw [hv raw t a hraw ht ha]
  have harch : ∀ w : InfinitePlace F, (raw * rj) (Sum.inl w) = 1 := by
    intro w
    change raw (Sum.inl w) * rj (Sum.inl w) = 1
    rw [hraw, hrj, one_mul]
  have hlocal : ∀ q, (t q * k q).val =
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
        ((raw * rj) (Sum.inr q)) := by
    intro q
    change (t q).val * (k q).val = _
    rw [ht, hk, ← map_mul]
    rfl
  have hglobal : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (raw * rj)) =
      (a * j.val).val := by
    rw [map_mul, map_mul, ha, hj]
    rfl
  rw [hv (raw * rj) (fun q => t q * k q) (a * j.val) harch hlocal hglobal]
  apply finprod_congr
  intro q
  exact raw_local_evaluation_right_invariant F ζ hζ P T C q _ (k q)
    (hfix q) (hnorm q) (t q)

theorem raw_pure_scalar_has_smooth_level
    (C : RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : RawUnitProductModel F ζ hζ P T Q)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S)
    (f : ∀ q : S, KPLocalStoneVonNeumann.InducedModule (C.polarization q))
    (v : KPGlobalTorusFunctionData.TorusFunctions F ζ hζ Q)
    (hv : RawPureScalarFormula F ζ hζ P T C Q S f v) :
    ∃ J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      v ∈ KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q J := by
  classical
  have hlocal := fun q : S =>
    raw_local_vector_compact_norm_one_stabilizer F ζ hζ P T C q.val (f q)
  choose K hcompact hfix hnorm using hlocal
  obtain ⟨J, hlifts⟩ := raw_finite_level_subordinate_to_local_torus_subgroups
    F ζ hζ P T C S hS K hcompact hnorm
  refine ⟨J, raw_pure_scalar_smooth_level_of_raw_lifts F ζ hζ P T C Q hQ
    S f v hv J (raw_product_polarization_finite_coset_cover F ζ hζ P Q hQ.1) ?_⟩
  intro j hj
  obtain ⟨raw, k, harch, htorus, hglobal, hKS, hgood, hkNorm⟩ := hlifts j hj
  refine ⟨raw, k, harch, htorus, hglobal, ?_, hkNorm⟩
  intro q
  by_cases hq : q ∈ S
  · rw [dif_pos hq]
    exact hfix ⟨q, hq⟩ ⟨k q, hKS ⟨q, hq⟩⟩
  · rw [dif_neg hq]
    exact raw_reference_compact_fixed F ζ hζ P T C q
      (fun he => hq (hS he)) ⟨k q, hgood q hq⟩

end
end DedekindZetaZeroFree.KPGlobalTorusTensorFibers

end

section
open scoped NumberField Classical ComplexOrder
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalTorusTensorFibers
noncomputable section
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : KPGlobalProductPolarizationCharacter.CompatibleLocalData F ζ hζ)
variable (T : KPGlobalProductPolarizationCharacter.FiniteAdjustment F ζ hζ P)

private theorem finprod_finite_modification {ι : Type*} (S : Finset ι)
    (a : S → ℂ) (b : ι → ℂ)
    (hf : Function.HasFiniteMulSupport (fun q => if h : q ∈ S then a ⟨q,h⟩ else b q)) :
    (∏ᶠ q, if h : q ∈ S then a ⟨q,h⟩ else b q) =
      (∏ q : S, a q) * (∏ᶠ q, if q ∈ S then 1 else b q) := by
  classical
  let f := fun q => if h : q ∈ S then a ⟨q,h⟩ else b q
  have hsplit := finprod_mem_inter_mul_sdiff' (f := f) (s := Set.univ) (S : Set ι)
    (by simpa only [Set.univ_inter, Function.HasFiniteMulSupport, f] using hf)
  simp only [Set.univ_inter, finprod_mem_univ] at hsplit
  have hin : (∏ᶠ q ∈ (S : Set ι), f q) = ∏ q : S, a q := by
    rw [← finprod_subtype_eq_finprod_cond, finprod_eq_prod_of_fintype]
    simp [f]
  have hout : (∏ᶠ q ∈ Set.univ \ (S : Set ι), f q) = ∏ᶠ q, if q ∈ S then 1 else b q := by
    rw [finprod_mem_def]
    apply finprod_congr
    intro q
    by_cases hq : q ∈ S <;> simp [Set.mulIndicator, hq, f]
  rw [hin, hout] at hsplit
  exact hsplit.symm

def IsUnitProductModel (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ) : Prop :=
  Q.H = KPGlobalProductPolarizationCharacter.B F ζ hζ P ∧
  ∀ (r : Q.H) (s : KPGlobalProductPolarizationCharacter.B F ζ hζ P), r.val = s.val →
    Q.character r = KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P T s /
      KPGlobalCenterRationalCharacter.positiveComplex
        (KPGlobalCenterRationalCharacter.nu F ζ hζ s.val)

def RawTensorFormula
    (C : RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (R : RestrictedTensorSimple.Stage
      (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q)) S →ₗ[ℂ]
        KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ Q) : Prop :=
  ∀ (f : ∀ q : S, KPLocalStoneVonNeumann.InducedModule (C.polarization q))
    (raw : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (g : KPGlobalTorusFunctionData.E F ζ hζ),
    (∀ w : InfinitePlace F, raw (Sum.inl w) = 1) →
    (∀ q, (t q).val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q))) →
    KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ raw) = g.val →
    (R (PiTensorProduct.tprod ℂ f)).val.val g =
      ∏ᶠ q, C.evaluation q (if h : q ∈ S then f ⟨q, h⟩ else C.reference q) (t q)

def rawEvaluationLinear (C : RawLocalScalarData F ζ hζ P T)
    (q : HeightOneSpectrum (𝓞 F)) (t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q) :
    KPLocalStoneVonNeumann.InducedModule (C.polarization q) →ₗ[ℂ] ℂ where
  toFun f := C.evaluation q f t
  map_add' f k := by
    simp only [C.evaluation_formula, Submodule.coe_add, Pi.add_apply, add_div]
  map_smul' c f := by
    simp only [C.evaluation_formula, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_div_assoc c _ _

def rawFiniteTensorFunctional (C : RawLocalScalarData F ζ hζ P T)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q) :
    RestrictedTensorSimple.Stage
      (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q)) S →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift ((∏ᶠ q, if q ∈ S then 1 else C.evaluation q (C.reference q) (t q)) •
    ((MultilinearMap.mkPiAlgebra ℂ S ℂ).compLinearMap
      (fun q => rawEvaluationLinear F ζ hζ P T C q.val (t q.val))))

theorem rawFiniteTensorFunctional_tprod
    (C : RawLocalScalarData F ζ hζ P T)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S)
    (f : ∀ q : S, KPLocalStoneVonNeumann.InducedModule (C.polarization q))
    (raw : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (ht : ∀ q, (t q).val =
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q))) :
    rawFiniteTensorFunctional F ζ hζ P T C S t (PiTensorProduct.tprod ℂ f) =
      ∏ᶠ q, C.evaluation q (if h : q ∈ S then f ⟨q,h⟩ else C.reference q) (t q) := by
  have hf := restricted_local_evaluations_finite_support F ζ hζ P T C S hS f raw t ht
  have he : (fun q => C.evaluation q
      (if h : q ∈ S then f ⟨q,h⟩ else C.reference q) (t q)) =
      (fun q => if h : q ∈ S then C.evaluation q (f ⟨q,h⟩) (t q)
        else C.evaluation q (C.reference q) (t q)) := by
    funext q
    split <;> rfl
  rw [he] at hf ⊢
  rw [finprod_finite_modification S
    (fun q : S => C.evaluation q.val (f q) (t q.val))
    (fun q => C.evaluation q (C.reference q) (t q)) hf]
  simp only [rawFiniteTensorFunctional, PiTensorProduct.lift.tprod,
    MultilinearMap.smul_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, rawEvaluationLinear, LinearMap.coe_mk,
    AddHom.coe_mk, smul_eq_mul]
  exact mul_comm _ _

theorem rawTensorFormula_eq_functional
    (C : RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S)
    (R : RestrictedTensorSimple.Stage
      (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q)) S →ₗ[ℂ]
        KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ Q)
    (hR : RawTensorFormula F ζ hζ P T C Q S R)
    (raw : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (g : KPGlobalTorusFunctionData.E F ζ hζ)
    (hraw : ∀ w : InfinitePlace F, raw (Sum.inl w) = 1)
    (ht : ∀ q, (t q).val =
      KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q)))
    (hg : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ raw) = g.val)
    (x : RestrictedTensorSimple.Stage
      (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q)) S) :
    (R x).val.val g = rawFiniteTensorFunctional F ζ hζ P T C S t x := by
  let ev : KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ Q →ₗ[ℂ] ℂ :=
    (KPGlobalTorusFunctionData.evaluation Q.H Q.character.toMonoidHom g).comp
      (KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ Q).subtype
  have he : ev.comp R = rawFiniteTensorFunctional F ζ hζ P T C S t := by
    apply PiTensorProduct.ext
    ext f
    change (R (PiTensorProduct.tprod ℂ f)).val.val g =
      rawFiniteTensorFunctional F ζ hζ P T C S t (PiTensorProduct.tprod ℂ f)
    rw [rawFiniteTensorFunctional_tprod F ζ hζ P T C S hS f raw t ht]
    exact hR f raw t g hraw ht hg
  exact LinearMap.congr_fun he x

structure RawEvaluationPoint where
  raw : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ
  t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q
  g : KPGlobalTorusFunctionData.E F ζ hζ
  infinite_one : ∀ w : InfinitePlace F, raw (Sum.inl w) = 1
  local_lift : ∀ q, (t q).val =
    KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q))
  global_lift : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ raw) = g.val

def rawSmoothRestriction (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ) :
    KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ Q →ₗ[ℂ]
      (RawEvaluationPoint F ζ hζ → ℂ) where
  toFun u a := u.val.val a.g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rawTensorRestriction (C : RawLocalScalarData F ζ hζ P T)
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    RestrictedTensorSimple.Stage
      (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q)) S →ₗ[ℂ]
        (RawEvaluationPoint F ζ hζ → ℂ) where
  toFun x a := rawFiniteTensorFunctional F ζ hζ P T C S a.t x
  map_add' x y := by
    funext a
    exact (rawFiniteTensorFunctional F ζ hζ P T C S a.t).map_add x y
  map_smul' c x := by
    funext a
    exact (rawFiniteTensorFunctional F ζ hζ P T C S a.t).map_smul c x

theorem rawTensorFormula_iff_restriction_comp
    (C : RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S)
    (R : RestrictedTensorSimple.Stage
      (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q)) S →ₗ[ℂ]
        KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ Q) :
    RawTensorFormula F ζ hζ P T C Q S R ↔
      (rawSmoothRestriction F ζ hζ Q).comp R = rawTensorRestriction F ζ hζ P T C S := by
  constructor
  · intro hR
    apply LinearMap.ext
    intro x
    funext a
    exact rawTensorFormula_eq_functional F ζ hζ P T C Q S hS R hR
      a.raw a.t a.g a.infinite_one a.local_lift a.global_lift x
  · intro hR f raw t g hraw ht hg
    let a : RawEvaluationPoint F ζ hζ := ⟨raw, t, g, hraw, ht, hg⟩
    have h := congrFun (LinearMap.congr_fun hR (PiTensorProduct.tprod ℂ f)) a
    change (R (PiTensorProduct.tprod ℂ f)).val.val g =
      rawFiniteTensorFunctional F ζ hζ P T C S t (PiTensorProduct.tprod ℂ f) at h
    rw [rawFiniteTensorFunctional_tprod F ζ hζ P T C S hS f raw t ht] at h
    exact h

set_option backward.isDefEq.respectTransparency false in

theorem raw_finite_tensor_realization_iff_pure_extensions
    (C : RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S) :
    (∃ R : RestrictedTensorSimple.Stage
      (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q)) S →ₗ[ℂ]
        KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ Q,
      RawTensorFormula F ζ hζ P T C Q S R) ↔
    ∀ f : ∀ q : S, KPLocalStoneVonNeumann.InducedModule (C.polarization q),
      ∃ u : KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ Q,
        ∀ a : RawEvaluationPoint F ζ hζ, u.val.val a.g =
          ∏ᶠ q, C.evaluation q (if h : q ∈ S then f ⟨q,h⟩ else C.reference q) (a.t q) := by
  constructor
  · rintro ⟨R, hR⟩ f
    exact ⟨R (PiTensorProduct.tprod ℂ f), fun a =>
      hR f a.raw a.t a.g a.infinite_one a.local_lift a.global_lift⟩
  · intro hext
    let A := rawSmoothRestriction F ζ hζ Q
    let B := rawTensorRestriction F ζ hζ P T C S
    have hpure (f : ∀ q : S, KPLocalStoneVonNeumann.InducedModule (C.polarization q)) :
        B (PiTensorProduct.tprod ℂ f) ∈ A.range := by
      obtain ⟨u, hu⟩ := hext f
      refine ⟨u, ?_⟩
      funext a
      change u.val.val a.g =
        rawFiniteTensorFunctional F ζ hζ P T C S a.t (PiTensorProduct.tprod ℂ f)
      rw [rawFiniteTensorFunctional_tprod F ζ hζ P T C S hS f a.raw a.t a.local_lift]
      exact hu a
    have hmem (x : RestrictedTensorSimple.Stage
        (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q)) S) :
        B x ∈ A.range := by
      induction x using PiTensorProduct.induction_on with
      | smul_tprod c f =>
        rw [B.map_smul]
        exact A.range.smul_mem c (hpure f)
      | add x y hx hy =>
        rw [B.map_add]
        exact A.range.add_mem hx hy
    letI : Module.Free ℂ (RestrictedTensorSimple.Stage
      (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q)) S) :=
        Module.Free.of_divisionRing ℂ (RestrictedTensorSimple.Stage
          (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q)) S)
    letI : Module.Projective ℂ (RestrictedTensorSimple.Stage
      (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q)) S) :=
        Module.Projective.of_free
    obtain ⟨R, hR⟩ := Module.projective_lifting_property A.rangeRestrict
      (B.codRestrict A.range hmem) A.surjective_rangeRestrict
    refine ⟨R, (rawTensorFormula_iff_restriction_comp F ζ hζ P T C Q S hS R).mpr ?_⟩
    apply LinearMap.ext
    intro x
    funext a
    exact congrArg (fun z : A.range => z.val a) (LinearMap.congr_fun hR x)

theorem raw_finite_tensor_realization_exists
    (C : RawLocalScalarData F ζ hζ P T)
    (Q : KPGlobalTorusFunctionData.Polarization F ζ hζ)
    (hQ : IsUnitProductModel F ζ hζ P T Q)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : C.exceptional ⊆ S) :
    ∃ R : RestrictedTensorSimple.Stage
      (fun q => KPLocalStoneVonNeumann.InducedModule (C.polarization q)) S →ₗ[ℂ]
        KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ Q,
      RawTensorFormula F ζ hζ P T C Q S R := by
  apply (raw_finite_tensor_realization_iff_pure_extensions F ζ hζ P T C Q S hS).mpr
  intro f
  have hQraw : RawUnitProductModel F ζ hζ P T Q := hQ
  obtain ⟨v, hv⟩ := raw_pure_scalar_descent_exists F ζ hζ P T C Q hQraw S hS f
  obtain ⟨J, hJ⟩ := raw_pure_scalar_has_smooth_level F ζ hζ P T C Q hQraw S hS f v hv
  have hmem : v ∈ KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ Q :=
    (le_iSup (fun J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ =>
      KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q J) J) hJ
  refine ⟨⟨v, hmem⟩, ?_⟩
  intro a
  exact hv a.raw a.t a.g a.infinite_one a.local_lift a.global_lift
end
end DedekindZetaZeroFree.KPGlobalTorusTensorFibers

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.FiniteTupleRepresentatives
section






open scoped NumberField Classical ComplexOrder
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGlobalTorusFiniteStagesIdentification

noncomputable section

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

open KPGlobalTorusTensorFibers

def FiniteRawRepresentatives (S : Finset (HeightOneSpectrum (𝓞 F)))
    (R : (∀ q : S, KPLocalExceptionalConstruction.actualTorus F ζ hζ q.val) →
      RawEvaluationPoint F ζ hζ) : Prop :=
  ∀ t, (∀ q : S, (R t).t q.val = t q) ∧
    ∀ q, q ∉ S → (R t).raw (Sum.inr q) = 1

open KPAdelicCoverRestrictedProduct
 def localRaw (q : HeightOneSpectrum (𝓞 F))
    (t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q) :
    KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q) :=
  KPLocalCover.centralInjection F ζ hζ (Sum.inr q) (ActualFiniteTorus.sheet F ζ hζ q t) *
    KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) (ActualFiniteTorus.coordinate F ζ hζ q t)
private theorem localRaw_spec (q : HeightOneSpectrum (𝓞 F))
    (t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q) :
    KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (localRaw F ζ hζ q t) = t.val := by
  rw [localRaw, map_mul]
  exact ((ActualFiniteTorus.actual_torus_normal_form F ζ hζ q).2.2.1 t).symm
private theorem localRaw_diagonal (q : HeightOneSpectrum (𝓞 F))
    (t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q) :
    (localRaw F ζ hζ q t).g 1 0 = 0 ∧ (localRaw F ζ hζ q t).g 0 1 = 0 := by
  simp [localRaw, KPLocalCover.centralInjection, KPStandardLocalRootLifts.A,
    KPLocalCover.projection, KubotaRankTwo.d, Matrix.mul_apply,
    MonoidHom.coe_mk, OneHom.coe_mk]
  exact ⟨rfl, rfl⟩
 def finiteRawTuple (S : Finset (HeightOneSpectrum (𝓞 F)))
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q) : RestrictedCover F ζ hζ :=
  ⟨fun v => match v with
    | Sum.inl _ => 1
    | Sum.inr q => if q ∈ S then localRaw F ζ hζ q (t q) else 1,
    by
      apply Filter.eventually_cofinite.mpr
      apply (S.finite_toSet.image (Sum.inr : HeightOneSpectrum (𝓞 F) → KPHilbert.Place F)).subset
      intro v hv
      cases v with
      | inl w => exact False.elim (hv (Subgroup.one_mem _))
      | inr q =>
        by_cases hq : q ∈ S
        · exact ⟨q, hq, rfl⟩
        · apply False.elim
          apply hv
          change (if q ∈ S then localRaw F ζ hζ q (t q) else 1) ∈ compact F ζ hζ (Sum.inr q)
          rw [if_neg hq]
          exact (compact F ζ hζ (Sum.inr q)).one_mem⟩
private theorem finiteRawTuple_diagonal (S : Finset (HeightOneSpectrum (𝓞 F)))
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q) :
    restrictedProjection F ζ hζ (finiteRawTuple F ζ hζ S t) 1 0 = 0 ∧
      restrictedProjection F ζ hζ (finiteRawTuple F ζ hζ S t) 0 1 = 0 := by
  have hd (i j : Fin 2) (hij : i ≠ j) :
      restrictedProjection F ζ hζ (finiteRawTuple F ζ hζ S t) i j = 0 := by
    apply Prod.ext
    · funext w
      simp [restrictedProjection, matrixValue, KPAdelicCoverCertificatesRaw.matrixValue,
        KPAdelicCoverCertificatesRaw.matrixEntry, matrixEntry, finiteRawTuple, hij]
      rfl
    · apply RestrictedProduct.ext
      intro q
      change (if q ∈ S then localRaw F ζ hζ q (t q) else 1).g i j = 0
      by_cases hq : q ∈ S
      · rw [if_pos hq]
        fin_cases i <;> fin_cases j <;> simp_all [localRaw_diagonal F ζ hζ q (t q)]
      · simp [hq, hij]
  exact ⟨hd 1 0 (by decide), hd 0 1 (by decide)⟩

theorem finite_raw_representatives_exist
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ R : (∀ q : S, KPLocalExceptionalConstruction.actualTorus F ζ hζ q.val) →
      RawEvaluationPoint F ζ hζ,
      FiniteRawRepresentatives F ζ hζ S R := by
  classical
  let extend (t : ∀ q : S, KPLocalExceptionalConstruction.actualTorus F ζ hζ q.val) :
      ∀ q, KPLocalExceptionalConstruction.actualTorus F ζ hζ q :=
    fun q => if h : q ∈ S then t ⟨q, h⟩ else 1
  have hpoint (t : ∀ q : S, KPLocalExceptionalConstruction.actualTorus F ζ hζ q.val) :
      ∃ a : RawEvaluationPoint F ζ hζ,
        (∀ q : S, a.t q.val = t q) ∧ ∀ q, q ∉ S → a.raw (Sum.inr q) = 1 := by
    let raw := finiteRawTuple F ζ hζ S (extend t)
    let g := scalarQuotient F ζ hζ (amalgamation F ζ hζ raw)
    have hg : g ∈ KPGlobalTorusFunctionData.torus F ζ hζ := by
      refine ⟨restrictedProjection F ζ hζ raw, ?_,
        (finiteRawTuple_diagonal F ζ hζ S (extend t)).1,
        (finiteRawTuple_diagonal F ζ hζ S (extend t)).2⟩
      rfl
    have hlocal : ∀ q, (extend t q).val =
        KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (raw (Sum.inr q)) := by
      intro q
      change (extend t q).val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
        (if q ∈ S then localRaw F ζ hζ q (extend t q) else 1)
      by_cases hq : q ∈ S
      · rw [if_pos hq, localRaw_spec]
      · simp [extend, hq]
    refine ⟨⟨raw, extend t, ⟨g, hg⟩, fun w => rfl, hlocal, rfl⟩, ?_, ?_⟩
    · intro q
      simp [extend, q.property]
    · intro q hq
      change (if q ∈ S then localRaw F ζ hζ q (extend t q) else 1) = 1
      exact if_neg hq
  choose R hR using hpoint
  exact ⟨R, hR⟩

end
end DedekindZetaZeroFree.KPGlobalTorusFiniteStagesIdentification

end
