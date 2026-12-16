-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0254
public import DZ436.P0265
public import DZ436.P0263
public import DZ436.P0262
public import DZ436.P0256
public import DZ436.P0260
public import DZ436.P0251
public import DZ436.P0247
public import DZ436.P0266
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.IsRayCongruent
public import DZ436.P0073
public import DZ436.P0261

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.ConvergenceChamberUniqueness
section







noncomputable section
namespace DedekindZetaZeroFree.KPRankOneChamberUniqueness
open scoped Topology
open KPLocalStoneVonNeumann KPLocalPrincipalSeries KPRankOneShellContinuation

theorem convergence_chamber_open (ε : Sign) :
    IsOpen {s : ℂ | convergenceHalfPlane ε s} := by
  cases ε with
  | plus =>
    change IsOpen {s : ℂ | -(1 / 6 : ℝ) < s.re}
    exact isOpen_lt continuous_const Complex.continuous_re
  | minus =>
    change IsOpen {s : ℂ | s.re < -(1 / 6 : ℝ)}
    exact isOpen_lt Complex.continuous_re continuous_const

theorem convergence_chamber_nonempty (ε : Sign) :
    {s : ℂ | convergenceHalfPlane ε s}.Nonempty := by
  cases ε with
  | plus => exact ⟨0, by norm_num [convergenceHalfPlane]⟩
  | minus => exact ⟨-1, by norm_num [convergenceHalfPlane]⟩

theorem chamber_identity_germ (ε : Sign) {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hg : Meromorphic g)
    (he : ∀ s, convergenceHalfPlane ε s → f s = g s) (s₀ : ℂ) :
    f =ᶠ[𝓝[≠] s₀] g := by
  apply KPMsSameContinuationGreen.ContinuationUniqueness.meromorphic_germ_unique
    (O := Set.univ) (V := {s : ℂ | convergenceHalfPlane ε s})
    (fun s _ => hf s) (fun s _ => hg s) isPreconnected_univ
    (convergence_chamber_open ε) (Set.subset_univ _) (convergence_chamber_nonempty ε)
    (fun s hs => he s hs) (Set.mem_univ s₀)

theorem chamber_identity_value (ε : Sign) {f g : ℂ → ℂ}
    (hf : Meromorphic f) (hg : Meromorphic g)
    (he : ∀ s, convergenceHalfPlane ε s → f s = g s) (s₀ : ℂ)
    (hfc : ContinuousAt f s₀) (hgc : ContinuousAt g s₀) : f s₀ = g s₀ := by
  exact ((hfc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hgc).mp
    (chamber_identity_germ ε hf hg he s₀)).eq_of_nhds

end DedekindZetaZeroFree.KPRankOneChamberUniqueness

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.MeromorphicGroupEquivariance
section







noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
  (π : (LocalField F q)ˣ)
  (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
    (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
  (ε : Sign)

theorem actualContinued_section_intertwines (s : ℂ)
    (hs : denominator (LocalField F q) ε s ≠ 0)
    (g : ActualCover F ζ hζ q)
    (f : sectionSpace S.borel P (sourceSign ε) (sourceParameter ε s)) :
    transportToSections (LocalField F q) S.borel P S.iwasawa ε s
        (actualContinued F ζ hζ q S P μ hμ π hπ ε s)
      (principalSeries S.borel P (sourceSign ε) (sourceParameter ε s) g f) =
    principalSeries S.borel P (targetSign ε) (targetParameter ε s) g
      (transportToSections (LocalField F q) S.borel P S.iwasawa ε s
        (actualContinued F ζ hζ q S P μ hμ π hπ ε s) f) := by
  let φ := (compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s)).symm f
  apply Subtype.ext
  funext x
  apply Subtype.ext
  funext h
  have hL := KPRankOneTranslatedMeromorphy.translated_continued_section_regular
    F ζ hζ q S P μ hμ π hπ ε φ g x h
  have hR := KPRankOneTranslatedMeromorphy.continued_section_regular
    F ζ hζ q S P μ hμ π hπ ε φ (x * g) h
  have he := KPRankOneChamberUniqueness.chamber_identity_value ε hL.1 hR.1
    (fun t ht => congrArg (fun u => (u.val x).val h)
      (actualContinued_section_intertwines_chamber F ζ hζ q S P μ hμ π hπ ε t ht g
        (compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε t) φ)))
    s (hL.2 s hs) (hR.2 s hs)
  change ((transportToSections (LocalField F q) S.borel P S.iwasawa ε s
    (actualContinued F ζ hζ q S P μ hμ π hπ ε s)
    (principalSeries S.borel P (sourceSign ε) (sourceParameter ε s) g f)).val x).val h =
    ((transportToSections (LocalField F q) S.borel P S.iwasawa ε s
      (actualContinued F ζ hζ q S P μ hμ π hπ ε s) f).val (x * g)).val h
  simpa only [φ, LinearEquiv.apply_symm_apply] using he

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.ContinuedOperatorFamilies
section







noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation
variable (F : Type) [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F))

 theorem uniformizer_exists : ∃ π : (LocalField F q)ˣ,
    IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ) := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
  obtain ⟨x, hx⟩ := valuation_surjective (K := LocalField F q) (e.symm (WithZero.exp (-1 : ℤ)))
  have hv : valuation (LocalField F q) x ≠ 0 := by
    rw [hx]
    exact (map_ne_zero e.symm).mpr (by simp)
  have hn : x ≠ 0 := fun h => hv (by simp [h])
  refine ⟨Units.mk0 x hn, ?_⟩
  change e (valuation (LocalField F q) x) = _
  rw [hx, e.apply_symm_apply]

def actualFamilyUniformizer : (LocalField F q)ˣ := (uniformizer_exists F q).choose

theorem actualFamilyUniformizer_spec :
    IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (actualFamilyUniformizer F q : LocalField F q)) =
      WithZero.exp (-1 : ℤ) := (uniformizer_exists F q).choose_spec

variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
  (ε : Sign)

def actualCanonicalContinued (s : ℂ) :
    compactPicture S.borel P S.iwasawa (sourceSign ε) →ₗ[ℂ]
      compactPicture S.borel P S.iwasawa (targetSign ε) :=
  actualContinued F ζ hζ q S P μ hμ (actualFamilyUniformizer F q)
    (actualFamilyUniformizer_spec F q) ε s

theorem actualCanonicalContinued_eq_level (s : ℂ)
    (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
    (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J) :
    actualCanonicalContinued F q ζ hζ S P μ hμ ε s φ.val =
      (continuedLevel (LocalField F q) S.borel P S.iwasawa J ε
        (actualCanonicalLevelNumerator F ζ hζ q S P J hJ μ hμ ε) s φ).val := by
  unfold actualCanonicalContinued
  rw [actualContinued_eq_level F ζ hζ q S P μ hμ (actualFamilyUniformizer F q)
    (actualFamilyUniformizer_spec F q) ε s J hJ φ,
    actualCanonicalLevelNumerator_eq_actual F ζ hζ q S P J hJ μ hμ ε
      (actualFamilyUniformizer F q) (actualFamilyUniformizer_spec F q)]
  rfl

theorem actualCanonicalContinued_intertwines (s : ℂ)
    (hs : denominator (LocalField F q) ε s ≠ 0) (g : ActualCover F ζ hζ q)
    (f : sectionSpace S.borel P (sourceSign ε) (sourceParameter ε s)) :
    transportToSections (LocalField F q) S.borel P S.iwasawa ε s
      (actualCanonicalContinued F q ζ hζ S P μ hμ ε s)
      (principalSeries S.borel P (sourceSign ε) (sourceParameter ε s) g f) =
    principalSeries S.borel P (targetSign ε) (targetParameter ε s) g
      (transportToSections (LocalField F q) S.borel P S.iwasawa ε s
        (actualCanonicalContinued F q ζ hζ S P μ hμ ε s) f) :=
  actualContinued_section_intertwines F ζ hζ q S P μ hμ (actualFamilyUniformizer F q)
    (actualFamilyUniformizer_spec F q) ε s hs g f

theorem actualCanonicalContinued_chamber (s : ℂ) (hs : convergenceHalfPlane ε s)
    (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
    (g : ActualCover F ζ hζ q) (h : actualTorus F ζ hζ q) :
    ((transportToSections (LocalField F q) S.borel P S.iwasawa ε s
      (actualCanonicalContinued F q ζ hζ S P μ hμ ε s)
      (compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s) φ)).val g).val h =
    standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s φ g h :=
  actualContinued_section_eq_integral F ζ hζ q S P μ hμ (actualFamilyUniformizer F q)
    (actualFamilyUniformizer_spec F q) ε s hs
    (compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s) φ) g h

include hμ in

theorem actualCanonicalContinued_integrable (s : ℂ) (hs : convergenceHalfPlane ε s)
    (f : sectionSpace S.borel P (sourceSign ε) (sourceParameter ε s))
    (g : ActualCover F ζ hζ q) (h : actualTorus F ζ hζ q) :
    Integrable (fun x : LocalField F q =>
      (f.val (kernelW (LocalField F q) S.borel ε *
        S.borel.upperRoot (Multiplicative.ofAdd x) * g)).val h) μ :=
  actual_section_integrable F ζ hζ q S P μ hμ (actualFamilyUniformizer F q)
    (actualFamilyUniformizer_spec F q) ε s hs f g h

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.GlobalContinuationFromLevelIntegrals
section






noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellContinuation
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellRepair
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
  (π : (LocalField F q)ˣ)
  (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
    (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))

include hμ π hπ in

theorem actual_exists_global_intertwining_continuation :
    ∃ B : ∀ (ε : Sign) (s : ℂ),
        compactPicture S.borel P S.iwasawa (sourceSign ε) →ₗ[ℂ]
          compactPicture S.borel P S.iwasawa (targetSign ε),
      ∀ (ε : Sign) (s : ℂ), denominator (LocalField F q) ε s ≠ 0 →
        (∀ (J : CompactOpenLevel (ActualCover F ζ hζ q))
          (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
          (p : LevelLaurentOperator (LocalField F q) S.borel P S.iwasawa J ε),
          IsLevelNumerator (LocalField F q) S.borel P S.iwasawa J μ ε p →
          ∀ (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J),
            B ε s (φ : compactPicture S.borel P S.iwasawa (sourceSign ε)) =
              (continuedLevel (LocalField F q) S.borel P S.iwasawa J ε p s φ :
                compactPicture S.borel P S.iwasawa (targetSign ε))) ∧
        (∀ (g : ActualCover F ζ hζ q)
          (f : sectionSpace S.borel P (sourceSign ε) (sourceParameter ε s)),
          transportToSections (LocalField F q) S.borel P S.iwasawa ε s (B ε s)
            (principalSeries S.borel P (sourceSign ε) (sourceParameter ε s) g f) =
          principalSeries S.borel P (targetSign ε) (targetParameter ε s) g
            (transportToSections (LocalField F q) S.borel P S.iwasawa ε s (B ε s) f)) := by
  refine ⟨fun ε s => actualContinued F ζ hζ q S P μ hμ π hπ ε s, ?_⟩
  intro ε s hs
  constructor
  · intro J hJ p hp φ
    rw [actualLevelNumerator_unique F ζ hζ q S P J hJ μ hμ π hπ ε p hp]
    exact actualContinued_eq_level F ζ hζ q S P μ hμ π hπ ε s J hJ φ
  · exact actualContinued_section_intertwines F ζ hζ q S P μ hμ π hπ ε s hs
end DedekindZetaZeroFree.KPRankOneShellContinuation

end

section

noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellContinuation
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellRepair
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
  (π : (LocalField F q)ˣ)
  (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
    (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
include hμ π hπ in

theorem actual_level_integrable_full_cover
    (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤
      S.iwasawa.compact.toOpenSubgroup)
    (ε : Sign) (s : ℂ) (hs : convergenceHalfPlane ε s)
    (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
    (g : ActualCover F ζ hζ q) (h : actualTorus F ζ hζ q) :
    Integrable (fun x : LocalField F q =>
      ((compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s)
        (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))).val
        (kernelW (LocalField F q) S.borel ε *
          (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) * g)).val h) μ := by
  exact actual_section_integrable F ζ hζ q S P μ hμ π hπ ε s hs _ g h

end DedekindZetaZeroFree.KPRankOneShellContinuation

end
end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.OpenCellTestVector
section








namespace DedekindZetaZeroFree.KPRankOneForwardTestVector

open scoped Valued NumberField
open Classical MeasureTheory ValuativeRel KPLocalPrincipalSeries KPRankOneRootParameter
open KPLocalPrincipalSeries KPLocalStoneVonNeumann KPRankOneShellContinuation
open NumberField IsDedekindDomain KPLocalExceptionalConstruction

noncomputable section

variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K]
variable {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
variable {T : LocalHeisenbergData H D}

theorem r_zero : r K 0 = 1 := by simp [r]

theorem t_zero : t K 0 = (residueCardinality K : ℂ)⁻¹ := by
  simp [t, r_zero]

end
end DedekindZetaZeroFree.KPRankOneForwardTestVector

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.LaurentContinuation
section







noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellContinuation
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellRepair
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)

include hμ in

theorem actual_integral_integrable_at_level_without_uniformizer
    (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤
      S.iwasawa.compact.toOpenSubgroup)
    (ε : Sign) (s : ℂ) (hs : convergenceHalfPlane ε s)
    (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
    (g : ActualCover F ζ hζ q) (h : actualTorus F ζ hζ q) :
    Integrable (fun x : LocalField F q =>
      ((compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s)
        (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))).val
        (kernelW (LocalField F q) S.borel ε *
          (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) * g)).val h) μ := by
  exact actual_level_integrable_full_cover F ζ hζ q S P μ hμ
    (actualFamilyUniformizer F q) (actualFamilyUniformizer_spec F q) J hJ ε s hs φ g h

end DedekindZetaZeroFree.KPRankOneShellContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.ForwardIntegralOperator
section






noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)

 def forwardIntegralContinuationLinearWitness :
    sectionSpace S.borel P .plus 0 →ₗ[ℂ] sectionSpace S.borel P .minus 0 :=
  (compactTrivialization S.borel P S.iwasawa .minus 0).toLinearMap.comp
    ((actualCanonicalContinued F q ζ hζ S P μ hμ .plus 0).comp
      (compactTrivialization S.borel P S.iwasawa .plus 0).symm.toLinearMap)

private theorem forwardIntegralContinuationLinearWitness_intertwines
    (g : ActualCover F ζ hζ q) (f : sectionSpace S.borel P .plus 0) :
    forwardIntegralContinuationLinearWitness F ζ hζ q S P μ hμ (IPlus S.borel P g f) =
      IMinus S.borel P g
        (forwardIntegralContinuationLinearWitness F ζ hζ q S P μ hμ f) := by
  have H := actualCanonicalContinued_intertwines F q ζ hζ S P μ hμ .plus 0
    (denominator_ne_zero_at_zero (LocalField F q) .plus) g f
  apply Subtype.ext
  funext x
  apply Subtype.ext
  funext h
  have he := congrArg (fun u => (u.val x).val h) H
  change (inducingAction S.borel P .minus (-0) (S.iwasawa.borelPart x)
    (((actualCanonicalContinued F q ζ hζ S P μ hμ .plus 0)
      ((compactTrivialization S.borel P S.iwasawa .plus 0).symm (IPlus S.borel P g f))).val
        (S.iwasawa.compactPart x))).val h =
    (inducingAction S.borel P .minus (-0) (S.iwasawa.borelPart (x * g))
      (((actualCanonicalContinued F q ζ hζ S P μ hμ .plus 0)
        ((compactTrivialization S.borel P S.iwasawa .plus 0).symm f)).val
          (S.iwasawa.compactPart (x * g)))).val h at he
  change (inducingAction S.borel P .minus 0 (S.iwasawa.borelPart x)
    (((actualCanonicalContinued F q ζ hζ S P μ hμ .plus 0)
      ((compactTrivialization S.borel P S.iwasawa .plus 0).symm (IPlus S.borel P g f))).val
        (S.iwasawa.compactPart x))).val h =
    (inducingAction S.borel P .minus 0 (S.iwasawa.borelPart (x * g))
      (((actualCanonicalContinued F q ζ hζ S P μ hμ .plus 0)
        ((compactTrivialization S.borel P S.iwasawa .plus 0).symm f)).val
          (S.iwasawa.compactPart (x * g)))).val h
  simpa only [neg_zero] using he

 theorem forwardIntegralContinuationLinearWitness_eq_integral
    (f : sectionSpace S.borel P .plus 0)
    (g : ActualCover F ζ hζ q) (h : actualTorus F ζ hζ q) :
    ((forwardIntegralContinuationLinearWitness F ζ hζ q S P μ hμ f).val g).val h =
      ∫ x : LocalField F q,
        (f.val (S.borel.liftedW⁻¹ *
          (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) * g)).val h ∂μ := by
  have H := actualContinued_section_eq_integral F ζ hζ q S P μ hμ
    (actualFamilyUniformizer F q) (actualFamilyUniformizer_spec F q) .plus 0
    (by norm_num [convergenceHalfPlane]) f g h
  change (inducingAction S.borel P .minus (-0) (S.iwasawa.borelPart g)
    (((actualCanonicalContinued F q ζ hζ S P μ hμ .plus 0)
      ((compactTrivialization S.borel P S.iwasawa .plus 0).symm f)).val
        (S.iwasawa.compactPart g))).val h = _ at H
  rw [neg_zero] at H
  exact H

def actualCanonicalForwardLinear :
    sectionSpace S.borel P .plus 0 →ₗ[ℂ] sectionSpace S.borel P .minus 0 where
  toFun f :=
    ⟨fun g => ⟨fun h => ∫ x : LocalField F q,
      (f.val (S.borel.liftedW⁻¹ *
        (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) * g)).val h ∂μ, by
      have he := funext (fun h =>
        (forwardIntegralContinuationLinearWitness_eq_integral F ζ hζ q S P μ hμ
          f g h).symm)
      rw [he]
      exact ((forwardIntegralContinuationLinearWitness F ζ hζ q S P μ hμ f).val g).property⟩, by
      convert (forwardIntegralContinuationLinearWitness F ζ hζ q S P μ hμ f).property using 1
      funext g
      apply Subtype.ext
      funext h
      exact (forwardIntegralContinuationLinearWitness_eq_integral F ζ hζ q S P μ hμ
        f g h).symm⟩
  map_add' f₁ f₂ := by
    apply Subtype.ext
    funext g
    apply Subtype.ext
    funext h
    have he := congrArg
      (fun u : sectionSpace S.borel P .minus 0 => (u.val g).val h)
      (map_add (forwardIntegralContinuationLinearWitness F ζ hζ q S P μ hμ) f₁ f₂)
    change ((forwardIntegralContinuationLinearWitness F ζ hζ q S P μ hμ (f₁ + f₂)).val g).val h =
      ((forwardIntegralContinuationLinearWitness F ζ hζ q S P μ hμ f₁).val g).val h +
        ((forwardIntegralContinuationLinearWitness F ζ hζ q S P μ hμ f₂).val g).val h at he
    change _ =
      (∫ x : LocalField F q,
        (f₁.val (S.borel.liftedW⁻¹ *
          (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) * g)).val h ∂μ) +
      (∫ x : LocalField F q,
        (f₂.val (S.borel.liftedW⁻¹ *
          (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) * g)).val h ∂μ)
    simpa only [forwardIntegralContinuationLinearWitness_eq_integral] using he
  map_smul' c f := by
    apply Subtype.ext
    funext g
    apply Subtype.ext
    funext h
    have he := congrArg
      (fun u : sectionSpace S.borel P .minus 0 => (u.val g).val h)
      (map_smul (forwardIntegralContinuationLinearWitness F ζ hζ q S P μ hμ) c f)
    change ((forwardIntegralContinuationLinearWitness F ζ hζ q S P μ hμ (c • f)).val g).val h =
      c • ((forwardIntegralContinuationLinearWitness F ζ hζ q S P μ hμ f).val g).val h at he
    change _ = c •
      (∫ x : LocalField F q,
        (f.val (S.borel.liftedW⁻¹ *
          (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) * g)).val h ∂μ)
    simpa only [forwardIntegralContinuationLinearWitness_eq_integral] using he

theorem forwardIntegralLinear_eq_continuationWitness :
    actualCanonicalForwardLinear F ζ hζ q S P μ hμ =
      forwardIntegralContinuationLinearWitness F ζ hζ q S P μ hμ := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext g
  apply Subtype.ext
  funext h
  exact (forwardIntegralContinuationLinearWitness_eq_integral F ζ hζ q S P μ hμ
    f g h).symm

theorem actualCanonicalForwardLinear_intertwines
    (g : ActualCover F ζ hζ q) (f : sectionSpace S.borel P .plus 0) :
    actualCanonicalForwardLinear F ζ hζ q S P μ hμ (IPlus S.borel P g f) =
      IMinus S.borel P g (actualCanonicalForwardLinear F ζ hζ q S P μ hμ f) := by
  simpa only [forwardIntegralLinear_eq_continuationWitness] using
    forwardIntegralContinuationLinearWitness_intertwines F ζ hζ q S P μ hμ g f

def actualCanonicalForwardMap : (IPlus S.borel P).IntertwiningMap (IMinus S.borel P) where
  toLinearMap := actualCanonicalForwardLinear F ζ hζ q S P μ hμ
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    exact actualCanonicalForwardLinear_intertwines F ζ hζ q S P μ hμ g f

theorem actualCanonicalForwardMap_eq_integral
    (f : sectionSpace S.borel P .plus 0)
    (g : ActualCover F ζ hζ q) (h : actualTorus F ζ hζ q) :
    ((actualCanonicalForwardMap F ζ hζ q S P μ hμ f).val g).val h =
      ∫ x : LocalField F q,
        (f.val (S.borel.liftedW⁻¹ *
          (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) * g)).val h ∂μ := by
  rfl

include hμ in

theorem actualCanonicalForwardMap_integrable
    (f : sectionSpace S.borel P .plus 0)
    (g : ActualCover F ζ hζ q) (h : actualTorus F ζ hζ q) :
    Integrable (fun x : LocalField F q =>
      (f.val (S.borel.liftedW⁻¹ *
        (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) * g)).val h) μ := by
  exact actualCanonicalContinued_integrable F q ζ hζ S P μ hμ .plus 0
    (by norm_num [convergenceHalfPlane]) f g h

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.ReverseOperatorEvaluation
section






noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)

def actualCanonicalReverseLinear :
    sectionSpace S.borel P .minus 0 →ₗ[ℂ] sectionSpace S.borel P .plus 0 :=
  (compactTrivialization S.borel P S.iwasawa .plus 0).toLinearMap.comp
    ((actualCanonicalContinued F q ζ hζ S P μ hμ .minus 0).comp
      (compactTrivialization S.borel P S.iwasawa .minus 0).symm.toLinearMap)

theorem actualCanonicalReverseLinear_intertwines
    (g : ActualCover F ζ hζ q) (f : sectionSpace S.borel P .minus 0) :
    actualCanonicalReverseLinear F ζ hζ q S P μ hμ (IMinus S.borel P g f) =
      IPlus S.borel P g (actualCanonicalReverseLinear F ζ hζ q S P μ hμ f) := by
  let f' : sectionSpace S.borel P (sourceSign .minus) (sourceParameter .minus 0) :=
    ⟨f.val, by simpa [sourceSign, sourceParameter] using f.property⟩
  have H := actualCanonicalContinued_intertwines F q ζ hζ S P μ hμ .minus 0
    (denominator_ne_zero_at_zero (LocalField F q) .minus) g f'
  apply Subtype.ext
  funext x
  apply Subtype.ext
  funext h
  have he := congrArg (fun u => (u.val x).val h) H
  have hp : (compactTrivialization S.borel P S.iwasawa (sourceSign .minus)
      (sourceParameter .minus 0)).symm f' =
      (compactTrivialization S.borel P S.iwasawa .minus 0).symm f := by
    apply Subtype.ext
    funext k
    rfl
  have hg : (compactTrivialization S.borel P S.iwasawa (sourceSign .minus)
      (sourceParameter .minus 0)).symm
      (principalSeries S.borel P (sourceSign .minus) (sourceParameter .minus 0) g f') =
      (compactTrivialization S.borel P S.iwasawa .minus 0).symm (IMinus S.borel P g f) := by
    apply Subtype.ext
    funext k
    rfl
  change (inducingAction S.borel P .plus (targetParameter .minus 0) (S.iwasawa.borelPart x)
    (((actualCanonicalContinued F q ζ hζ S P μ hμ .minus 0)
      ((compactTrivialization S.borel P S.iwasawa (sourceSign .minus) (sourceParameter .minus 0)).symm
        (principalSeries S.borel P (sourceSign .minus) (sourceParameter .minus 0) g f'))).val
          (S.iwasawa.compactPart x))).val h =
    (inducingAction S.borel P .plus (targetParameter .minus 0) (S.iwasawa.borelPart (x * g))
      (((actualCanonicalContinued F q ζ hζ S P μ hμ .minus 0)
        ((compactTrivialization S.borel P S.iwasawa (sourceSign .minus) (sourceParameter .minus 0)).symm f')).val
          (S.iwasawa.compactPart (x * g)))).val h at he
  rw [hp, hg] at he
  have ht : targetParameter .minus (0 : ℂ) = 0 := by norm_num [targetParameter, sourceParameter]
  rw [ht] at he
  exact he

def actualCanonicalReverseMap : (IMinus S.borel P).IntertwiningMap (IPlus S.borel P) where
  toLinearMap := actualCanonicalReverseLinear F ζ hζ q S P μ hμ
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    exact actualCanonicalReverseLinear_intertwines F ζ hζ q S P μ hμ g f

theorem actualCanonicalReverseMap_level
    (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
    (φ : compactLevel S.borel P S.iwasawa .minus J) :
    actualCanonicalReverseMap F ζ hζ q S P μ hμ
      (compactTrivialization S.borel P S.iwasawa .minus 0 φ.val) =
      compactTrivialization S.borel P S.iwasawa .plus 0
        (continuedLevel (LocalField F q) S.borel P S.iwasawa J .minus
          (actualCanonicalLevelNumerator F ζ hζ q S P J hJ μ hμ .minus) 0 φ).val := by
  change compactTrivialization S.borel P S.iwasawa .plus 0
    (actualCanonicalContinued F q ζ hζ S P μ hμ .minus 0
      ((compactTrivialization S.borel P S.iwasawa .minus 0).symm
        (compactTrivialization S.borel P S.iwasawa .minus 0 φ.val))) = _
  rw [LinearEquiv.symm_apply_apply,
    actualCanonicalContinued_eq_level F q ζ hζ S P μ hμ .minus 0 J hJ φ]

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.ZeroMapNonvanishing
section







noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair

open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneRootParameter

set_option autoImplicit false

namespace OpenCellNonzero

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)

private theorem evaluation_entire (ε : Sign) :
    Differentiable ℂ (fun s => (evaluationUnit (LocalField F q) ε s : ℂ)) := by
  have hr : Differentiable ℂ (r (LocalField F q)) := by unfold r; fun_prop
  cases ε with
  | plus => exact hr
  | minus => exact hr.inv (fun s => Complex.exp_ne_zero _)

private theorem denominator_entire (ε : Sign) :
    Differentiable ℂ (denominator (LocalField F q) ε) := by
  cases ε with
  | plus =>
    unfold denominator t r
    simp only [if_pos rfl, if_true]
    fun_prop
  | minus =>
    unfold denominator
    simp only [Sign.noConfusion, reduceCtorEq, if_false]
    exact differentiable_const 1 |>.sub ((differentiable_const _).mul
      ((evaluation_entire F q .minus).pow 6))

private theorem numerator_coordinate_entire
    (J : CompactOpenLevel (ActualCover F ζ hζ q)) (ε : Sign)
    (p : LevelLaurentOperator (LocalField F q) S.borel P S.iwasawa J ε)
    (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
    (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q) :
    Differentiable ℂ (fun s =>
      ((evaluate (LocalField F q) S.borel P S.iwasawa J ε p
        (evaluationUnit (LocalField F q) ε s) φ).val.val k).val h) := by
  classical
  simp only [evaluate, Finsupp.sum, LinearMap.smul_apply, Submodule.coe_smul,
    Submodule.coe_sum, LinearMap.sum_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Differentiable.fun_sum
  intro n hn
  exact ((evaluation_entire F q ε).zpow (Or.inl (fun s => Units.ne_zero _))).mul_const _

theorem both_actual_maps_nonzero_of_compact
    (hnonzero : ∀ ε : Sign, actualCanonicalContinued F q ζ hζ S P μ hμ ε 0 ≠ 0) :
    actualCanonicalForwardMap F ζ hζ q S P μ hμ ≠ 0 ∧
      actualCanonicalReverseMap F ζ hζ q S P μ hμ ≠ 0 := by
  constructor
  · intro hz
    have he := congrArg (fun M : (IPlus S.borel P).IntertwiningMap (IMinus S.borel P) => M.toLinearMap) hz
    change actualCanonicalForwardLinear F ζ hζ q S P μ hμ = 0 at he
    have hlinear : actualCanonicalForwardLinear F ζ hζ q S P μ hμ =
        forwardIntegralContinuationLinearWitness F ζ hζ q S P μ hμ := by
      apply LinearMap.ext
      intro f
      apply Subtype.ext
      funext g
      apply Subtype.ext
      funext h
      exact (forwardIntegralContinuationLinearWitness_eq_integral F ζ hζ q S P μ hμ
        f g h).symm
    rw [hlinear] at he
    apply hnonzero .plus
    change (actualCanonicalContinued F q ζ hζ S P μ hμ .plus 0 :
      compactPicture S.borel P S.iwasawa .plus →ₗ[ℂ] compactPicture S.borel P S.iwasawa .minus) = 0
    apply LinearMap.ext
    intro φ
    have hv := congrArg (fun M => M (compactTrivialization S.borel P S.iwasawa .plus 0 φ)) he
    change compactTrivialization S.borel P S.iwasawa .minus 0
      (actualCanonicalContinued F q ζ hζ S P μ hμ .plus 0
        ((compactTrivialization S.borel P S.iwasawa .plus 0).symm
          (compactTrivialization S.borel P S.iwasawa .plus 0 φ))) = 0 at hv
    have hφ := (compactTrivialization S.borel P S.iwasawa .plus 0).symm_apply_apply φ
    have hv' := (congrArg (fun ψ : compactPicture S.borel P S.iwasawa .plus =>
      compactTrivialization S.borel P S.iwasawa .minus 0
        (actualCanonicalContinued F q ζ hζ S P μ hμ .plus 0 ψ)) hφ).symm.trans hv
    apply (compactTrivialization S.borel P S.iwasawa .minus 0).injective
    change _ = compactTrivialization S.borel P S.iwasawa .minus 0 0
    rw [LinearEquiv.map_zero]
    exact hv'
  · intro hz
    have he := congrArg (fun M : (IMinus S.borel P).IntertwiningMap (IPlus S.borel P) => M.toLinearMap) hz
    change actualCanonicalReverseLinear F ζ hζ q S P μ hμ = 0 at he
    apply hnonzero .minus
    change (actualCanonicalContinued F q ζ hζ S P μ hμ .minus 0 :
      compactPicture S.borel P S.iwasawa .minus →ₗ[ℂ] compactPicture S.borel P S.iwasawa .plus) = 0
    apply LinearMap.ext
    intro φ
    have hv := congrArg (fun M => M (compactTrivialization S.borel P S.iwasawa .minus 0 φ)) he
    change compactTrivialization S.borel P S.iwasawa .plus 0
      (actualCanonicalContinued F q ζ hζ S P μ hμ .minus 0
        ((compactTrivialization S.borel P S.iwasawa .minus 0).symm
          (compactTrivialization S.borel P S.iwasawa .minus 0 φ))) = 0 at hv
    have hφ := (compactTrivialization S.borel P S.iwasawa .minus 0).symm_apply_apply φ
    have hv' := (congrArg (fun ψ : compactPicture S.borel P S.iwasawa .minus =>
      compactTrivialization S.borel P S.iwasawa .plus 0
        (actualCanonicalContinued F q ζ hζ S P μ hμ .minus 0 ψ)) hφ).symm.trans hv
    apply (compactTrivialization S.borel P S.iwasawa .plus 0).injective
    change _ = compactTrivialization S.borel P S.iwasawa .plus 0 0
    rw [LinearEquiv.map_zero]
    exact hv'

theorem zero_coordinate_of_holomorphic_combination
    (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
    (ε : Sign) {ι : Type} [Fintype ι]
    (φ : ι → compactLevel S.borel P S.iwasawa (sourceSign ε) J)
    (a : ι → ℂ → ℂ) (ha : ∀ i, Differentiable ℂ (a i))
    (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q)
    (C : ℂ)
    (hchamber : ∀ s : ℂ, convergenceHalfPlane ε s →
      ∑ i, a i s * standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s
        (φ i).val k h = C) :
    ((actualCanonicalContinued F q ζ hζ S P μ hμ ε 0
      (∑ i, a i 0 • (φ i).val)).val k).val h = C := by
  classical
  let p := actualCanonicalLevelNumerator F ζ hζ q S P J hJ μ hμ ε
  let f : ℂ → ℂ := fun s => ∑ i, a i s *
    ((evaluate (LocalField F q) S.borel P S.iwasawa J ε p
      (evaluationUnit (LocalField F q) ε s) (φ i)).val.val k).val h
  let g : ℂ → ℂ := fun s => denominator (LocalField F q) ε s * C
  have hf : AnalyticOnNhd ℂ f Set.univ := by
    have hd : Differentiable ℂ f := Differentiable.fun_sum (fun i _ =>
      (ha i).mul (numerator_coordinate_entire F ζ hζ q S P J ε p (φ i) k h))
    exact fun z _ => hd.analyticAt z
  have hg : AnalyticOnNhd ℂ g Set.univ := fun z _ =>
    ((denominator_entire F q ε).mul_const C).analyticAt z
  have hopen : IsOpen {s : ℂ | convergenceHalfPlane ε s} := by
    cases ε with
    | plus => exact isOpen_lt continuous_const Complex.continuous_re
    | minus =>
      change IsOpen {s : ℂ | s.re < -(1 / 6 : ℝ)}
      exact isOpen_lt Complex.continuous_re continuous_const
  let z : ℂ := if ε = .plus then 0 else -1
  have hz : convergenceHalfPlane ε z := by cases ε <;> norm_num [z, convergenceHalfPlane]
  have he : f =ᶠ[nhds z] g := by
    filter_upwards [hopen.mem_nhds hz] with s hs
    dsimp [f, g]
    have hp (i : ι) :
        ((evaluate (LocalField F q) S.borel P S.iwasawa J ε p
          (evaluationUnit (LocalField F q) ε s) (φ i)).val.val k).val h =
        denominator (LocalField F q) ε s *
          standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s (φ i).val k h :=
      actualCanonicalLevelNumerator_spec F ζ hζ q S P J hJ μ hμ ε s hs (φ i) k h
    simp_rw [hp]
    rw [show (∑ i, a i s * (denominator (LocalField F q) ε s *
        standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s (φ i).val k h)) =
        denominator (LocalField F q) ε s * ∑ i, a i s *
          standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s (φ i).val k h by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring, hchamber s hs]
  have hzero := hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_univ
    (Set.mem_univ z) he (Set.mem_univ (0 : ℂ))
  have hsum : ((actualCanonicalContinued F q ζ hζ S P μ hμ ε 0
      (∑ i, a i 0 • (φ i).val)).val k).val h =
      (denominator (LocalField F q) ε 0)⁻¹ * f 0 := by
    simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    simp_rw [actualCanonicalContinued_eq_level F q ζ hζ S P μ hμ ε 0 J hJ]
    change (∑ i, a i 0 * ((continuedLevel (LocalField F q) S.borel P S.iwasawa J ε p 0 (φ i)).val.val k).val h) = _
    change (∑ i, a i 0 * ((denominator (LocalField F q) ε 0)⁻¹ *
      ((evaluate (LocalField F q) S.borel P S.iwasawa J ε p
        (evaluationUnit (LocalField F q) ε 0) (φ i)).val.val k).val h)) = _
    dsimp [f]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hsum, hzero]
  dsimp [g]
  rw [← mul_assoc, inv_mul_cancel₀ (denominator_ne_zero_at_zero (LocalField F q) ε), one_mul]

theorem both_actual_maps_nonzero_of_holomorphic_tests
    (htest : ∀ ε : Sign,
      ∃ (J : CompactOpenLevel (ActualCover F ζ hζ q))
        (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
        (n : ℕ) (φ : Fin n → compactLevel S.borel P S.iwasawa (sourceSign ε) J)
        (a : Fin n → ℂ → ℂ) (k : S.iwasawa.compact.toOpenSubgroup)
        (h : actualTorus F ζ hζ q) (C : ℂ),
        (∀ i, Differentiable ℂ (a i)) ∧ C ≠ 0 ∧
        ∀ s : ℂ, convergenceHalfPlane ε s →
          ∑ i, a i s * standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s
            (φ i).val k h = C) :
    actualCanonicalForwardMap F ζ hζ q S P μ hμ ≠ 0 ∧
      actualCanonicalReverseMap F ζ hζ q S P μ hμ ≠ 0 := by
  apply both_actual_maps_nonzero_of_compact F ζ hζ q S P μ hμ
  intro ε hz
  obtain ⟨J, hJ, n, φ, a, k, h, C, ha, hC, hch⟩ := htest ε
  have he := zero_coordinate_of_holomorphic_combination F ζ hζ q S P μ hμ
    J hJ ε φ a ha k h C hch
  have hz' := congrArg (fun M =>
    ((M (∑ i, a i 0 • (φ i).val) : compactPicture S.borel P S.iwasawa (targetSign ε)).val k).val h) hz
  exact hC (he.symm.trans hz')

include hμ in

theorem chamber_coordinate_of_characteristic_combination
    (ε : Sign) {ι : Type} [Fintype ι]
    (φ : ι → compactPicture S.borel P S.iwasawa (sourceSign ε))
    (a : ι → ℂ → ℂ)
    (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q)
    (U : Set (LocalField F q)) (hU : MeasurableSet U) (v : InducedModule P)
    (hcell : ∀ (s : ℂ), convergenceHalfPlane ε s → ∀ x : LocalField F q,
      ∑ i, a i s •
        (compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s) (φ i)).val
          (kernelW (LocalField F q) S.borel ε * S.borel.upperRoot (Multiplicative.ofAdd x) * k) =
            U.indicator (fun _ => v) x) :
    ∀ s : ℂ, convergenceHalfPlane ε s →
      ∑ i, a i s * standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s
        (φ i) k h = (μ U).toReal * v.val h := by
  classical
  intro s hs
  let b : ι → LocalField F q → ℂ := fun i x =>
    ((compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s) (φ i)).val
      (kernelW (LocalField F q) S.borel ε * S.borel.upperRoot (Multiplicative.ofAdd x) * k)).val h
  have hint (i : ι) : Integrable (b i) μ :=
    actualCanonicalContinued_integrable F q ζ hζ S P μ hμ ε s hs
      (compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s) (φ i)) k h
  have he : (fun x => ∑ i, a i s * b i x) = U.indicator (fun _ => v.val h) := by
    funext x
    have hx := congrArg (fun v : InducedModule P => v.val h) (hcell s hs x)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hx
    by_cases hxu : x ∈ U
    · simp only [Set.indicator_of_mem hxu] at hx ⊢
      exact hx
    · simp only [Set.indicator_of_notMem hxu] at hx ⊢
      exact hx
  calc
    (∑ i, a i s * standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s (φ i) k h) =
        ∑ i, ∫ x, a i s * b i x ∂μ := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (integral_const_mul (a i s) (b i)).symm
    _ = ∫ x, ∑ i, a i s * b i x ∂μ :=
      (integral_finsetSum _ (fun i _ => (hint i).const_mul (a i s))).symm
    _ = ∫ x, U.indicator (fun _ => v.val h) x ∂μ := by rw [he]
    _ = (μ U).toReal * v.val h := by
      rw [integral_indicator hU, integral_const]
      simp [Measure.real, Measure.restrict_apply, Complex.real_smul]

theorem exists_nonzero_inducing_coordinate :
    ∃ (v : InducedModule P) (h : actualTorus F ζ hζ q), v.val h ≠ 0 := by
  have hfin : Module.Finite ℂ (InducedModule P) := tau_moduleFinite S.heisenberg P
  letI := hfin
  have hpos : 0 < Module.finrank ℂ (InducedModule P) := by
    rw [tau_finrank_eq_index S.heisenberg P]
    exact Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := P.L.comap S.heisenberg.π))
  letI := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : InducedModule P)
  have hh : ∃ h, v.val h ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hv
    apply Subtype.ext
    funext h
    exact hn h
  obtain ⟨h, hh⟩ := hh
  exact ⟨v, h, hh⟩

theorem both_actual_maps_nonzero_of_bruhat_families
    (htest : ∀ (ε : Sign) (v : InducedModule P),
      ∃ (J : CompactOpenLevel (ActualCover F ζ hζ q))
        (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
        (n : ℕ) (φ : Fin n → compactLevel S.borel P S.iwasawa (sourceSign ε) J)
        (a : Fin n → ℂ → ℂ) (k : S.iwasawa.compact.toOpenSubgroup)
        (U : Set (LocalField F q)),
        IsCompact U ∧ IsOpen U ∧ 0 < μ U ∧ μ U ≠ ⊤ ∧
        (∀ i, Differentiable ℂ (a i)) ∧
        ∀ (s : ℂ) (x : LocalField F q),
          ∑ i, a i s •
            (compactTrivialization S.borel P S.iwasawa (sourceSign ε)
              (sourceParameter ε s) (φ i).val).val
              (kernelW (LocalField F q) S.borel ε * S.borel.upperRoot (Multiplicative.ofAdd x) * k) =
            U.indicator (fun _ => v) x) :
    actualCanonicalForwardMap F ζ hζ q S P μ hμ ≠ 0 ∧
      actualCanonicalReverseMap F ζ hζ q S P μ hμ ≠ 0 := by
  apply both_actual_maps_nonzero_of_holomorphic_tests F ζ hζ q S P μ hμ
  intro ε
  obtain ⟨v, h, hv⟩ := exists_nonzero_inducing_coordinate F ζ hζ q S P
  obtain ⟨J, hJ, n, φ, a, k, U, hUc, hUo, hUp, hUf, ha, hcell⟩ := htest ε v
  refine ⟨J, hJ, n, φ, a, k, h, (μ U).toReal * v.val h, ha, ?_, ?_⟩
  · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (ne_of_gt (ENNReal.toReal_pos hUp.ne' hUf))) hv
  · exact chamber_coordinate_of_characteristic_combination F ζ hζ q S P μ hμ ε
      (fun i => (φ i).val) a k h U hUo.measurableSet v (fun s _ => hcell s)

end OpenCellNonzero

namespace OpenCellNonzero.BruhatConstruction
open scoped NumberField Valued Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneRootParameter
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)

private theorem small_subgroup : ∃ U : OpenAddSubgroup (LocalField F q),
    IsCompact (U : Set (LocalField F q)) ∧
    ∀ x ∈ U, (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) ∈ S.iwasawa.compact.toOpenSubgroup := by
  let n : LocalField F q → ActualCover F ζ hζ q := fun x => (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q)
  have hn : Continuous n := continuous_subtype_val.comp (S.borel.upperRoot_continuous.comp continuous_ofAdd)
  let V : Set (LocalField F q) := n ⁻¹' (S.iwasawa.compact.toOpenSubgroup : Set (ActualCover F ζ hζ q)) ∩ ((valuation (LocalField F q)).integer : Set (LocalField F q))
  have hV : V ∈ nhds 0 := by
    apply Filter.inter_mem
    · apply hn.continuousAt.preimage_mem_nhds
      simpa [n] using S.iwasawa.compact.toOpenSubgroup.isOpen.mem_nhds S.iwasawa.compact.toOpenSubgroup.one_mem
    · exact (valuation (LocalField F q)).isOpen_integer.mem_nhds (by simp)
  obtain ⟨U, hU⟩ := NonarchimedeanAddGroup.is_nonarchimedean V hV
  refine ⟨U, ?_, fun x hx => (hU hx).1⟩
  exact (IsNonarchimedeanLocalField.isCompact_closedBall (LocalField F q) 1).of_isClosed_subset U.isClosed (fun x hx => (hU hx).2)

private theorem norm_right_compact (g : ActualCover F ζ hζ q)
    (k : S.iwasawa.compact.toOpenSubgroup) :
    localAbs (LocalField F q) (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart (g * k)))) =
      localAbs (LocalField F q) (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart g))) := by
  let b := S.iwasawa.borelPart g
  let b' := S.iwasawa.borelPart (g * k)
  have hmem : ((b'⁻¹ * b : S.borel.B) : ActualCover F ζ hζ q) ∈ S.iwasawa.compact.toOpenSubgroup := by
    have he : ((b'⁻¹ * b : S.borel.B) : ActualCover F ζ hζ q) =
        (S.iwasawa.compactPart (g * k) : ActualCover F ζ hζ q) *
          ((S.iwasawa.compactPart g : ActualCover F ζ hζ q) * k)⁻¹ := by
      have h1 := S.iwasawa.decomposition g
      have h2 := S.iwasawa.decomposition (g * k)
      change g = (b : ActualCover F ζ hζ q) * _ at h1
      change g * k = (b' : ActualCover F ζ hζ q) * _ at h2
      calc
        ((b'⁻¹ * b : S.borel.B) : ActualCover F ζ hζ q) =
            (b' : ActualCover F ζ hζ q)⁻¹ * g * (S.iwasawa.compactPart g : ActualCover F ζ hζ q)⁻¹ := by
          have hb : (b : ActualCover F ζ hζ q) = g * (S.iwasawa.compactPart g : ActualCover F ζ hζ q)⁻¹ := (eq_mul_inv_iff_mul_eq.mpr h1.symm)
          rw [Subgroup.coe_mul, Subgroup.coe_inv, hb, mul_assoc]
        _ = (b' : ActualCover F ζ hζ q)⁻¹ * (g * k) *
            ((S.iwasawa.compactPart g : ActualCover F ζ hζ q) * k)⁻¹ := by simp [mul_inv_rev, mul_assoc]
        _ = _ := by
          have hb : (b' : ActualCover F ζ hζ q)⁻¹ * (g * k) = (S.iwasawa.compactPart (g * k) : ActualCover F ζ hζ q) := (inv_mul_eq_iff_eq_mul.mpr h2)
          rw [hb]
    rw [he]
    exact S.iwasawa.compact.toOpenSubgroup.mul_mem (S.iwasawa.compactPart _).property
      (S.iwasawa.compact.toOpenSubgroup.inv_mem (S.iwasawa.compact.toOpenSubgroup.mul_mem (S.iwasawa.compactPart g).property k.property))
  have he := S.iwasawa.intersection_norm (b'⁻¹ * b) hmem
  have hm : localAbs (LocalField F q) (S.borel.coordinate (S.borel.retract b')) *
      localAbs (LocalField F q) (S.borel.coordinate (S.borel.retract (b'⁻¹ * b))) =
      localAbs (LocalField F q) (S.borel.coordinate (S.borel.retract b)) := by
    rw [← localAbs_mul, ← map_mul, ← map_mul, mul_inv_cancel_left]
  simpa only [he, mul_one] using hm

private theorem deformation_value (P : Polarization S.heisenberg) (ε : Sign)
    (f : sectionSpace S.borel P ε 0) (z : ℂ) (g : ActualCover F ζ hζ q) :
    (compactTrivialization S.borel P S.iwasawa ε z
      ((compactTrivialization S.borel P S.iwasawa ε 0).symm f)).val g =
      normPower (LocalField F q) (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart g))) z • f.val g := by
  have he := congrArg (fun f : sectionSpace S.borel P ε 0 => f.val g)
    ((compactTrivialization S.borel P S.iwasawa ε 0).apply_symm_apply f)
  change inducingAction S.borel P ε 0 (S.iwasawa.borelPart g) _ = f.val g at he
  rw [← he]
  let v := ((compactTrivialization S.borel P S.iwasawa ε 0).symm f).val (S.iwasawa.compactPart g)
  change (inducingScalar S.borel z (S.iwasawa.borelPart g)) • (borelAction S.borel P ε (S.iwasawa.borelPart g) v) =
    _ • ((inducingScalar S.borel 0 (S.iwasawa.borelPart g)) • (borelAction S.borel P ε (S.iwasawa.borelPart g) v))
  simp only [inducingScalar, normPower, zero_mul, Complex.exp_zero, mul_one, smul_smul]
  rw [mul_comm]

private theorem weyl_inverse (P : Polarization S.heisenberg) : S.borel.liftedW⁻¹ = S.borel.liftedW := by
  have hs : S.borel.liftedW ^ 2 = 1 := by
    rw [(S.openCell P).weyl_eq]
    simpa only [KPRankOneOpenCellKernel.signedWeyl,
      KPRankOneOpenCellKernel.signedWeyl_eq_prescribed_signed, KPPGLLocalCover.signedW] using
      KPPGLLocalCover.signedW_sq F ζ hζ (Sum.inr q)
  exact inv_eq_of_mul_eq_one_left (by simpa [pow_two] using hs)

private theorem section_common_level (P : Polarization S.heisenberg) (ε : Sign)
    (f : sectionSpace S.borel P ε 0) :
    ∃ J : CompactOpenLevel (ActualCover F ζ hζ q),
      (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup ∧
      (compactTrivialization S.borel P S.iwasawa ε 0).symm f ∈ compactLevel S.borel P S.iwasawa ε J := by
  obtain ⟨U, hU⟩ := f.property.2
  let J : CompactOpenLevel (ActualCover F ζ hζ q) :=
    ⟨U ⊓ S.iwasawa.compact.toOpenSubgroup, S.iwasawa.compact.isCompact.inter_left U.isClosed⟩
  refine ⟨J, inf_le_right, ?_⟩
  apply (compact_level_identification S.borel P S.iwasawa ε J inf_le_right 0 _).mpr
  simp only [LinearEquiv.apply_symm_apply]
  intro j
  exact Subtype.ext (hU j j.property.1)

private theorem test_section (P : Polarization S.heisenberg) (ε : Sign) (v : InducedModule P)
    (U : OpenAddSubgroup (LocalField F q)) (hUc : IsCompact (U : Set (LocalField F q))) :
    ∃ f : sectionSpace S.borel P ε 0,
      ∀ x, f.val (S.borel.liftedW * (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q)) =
        if x ∈ U then v else 0 := by
    classical
  classical
  let profile : LocalField F q → InducedModule P := fun x => if x ∈ U then v else 0
  have hl : IsLocallyConstant profile := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x ∈ U
    · filter_upwards [U.isOpen.mem_nhds hx] with y hy
      simp [profile, hx, show y ∈ U from hy]
    · filter_upwards [U.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [profile, hx, show y ∉ U from hy]
  have hc : HasCompactSupport profile := HasCompactSupport.intro hUc (by intro x hx; simp [profile, show x ∉ U from hx])
  obtain ⟨f, hf, _⟩ := (KPRankOneOpenCellKernel.open_cell_correspondence F ζ hζ q S.borel P (S.openCell P) ε 0).2 profile hl hc
  refine ⟨f, ?_⟩
  intro x
  have he := hf.2 x
  simpa only [KPRankOneOpenCellKernel.openCoordinate, ← (S.openCell P).weyl_eq,
    ← (S.openCell P).upper_eq, weyl_inverse F ζ hζ q S P] using he

variable (P : Polarization S.heisenberg)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]

private theorem corrected_test
    (ε : Sign) (v : InducedModule P)
    (U : OpenAddSubgroup (LocalField F q))
    (hU : ∀ x ∈ U, (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) ∈ S.iwasawa.compact.toOpenSubgroup)
    (f : sectionSpace S.borel P (sourceSign ε) 0)
    (hf : ∀ x, f.val (S.borel.liftedW * (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q)) = if x ∈ U then v else 0)
    (s : ℂ) (x : LocalField F q) :
    Complex.exp (-sourceParameter ε s * (Real.log (localAbs (LocalField F q)
      (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart S.borel.liftedW)))) : ℂ)) •
      (compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s)
        ((compactTrivialization S.borel P S.iwasawa (sourceSign ε) 0).symm f)).val
        (kernelW (LocalField F q) S.borel ε * S.borel.upperRoot (Multiplicative.ofAdd x) * 1) =
          (U : Set (LocalField F q)).indicator (fun _ => v) x := by
  have hw : kernelW (LocalField F q) S.borel ε = S.borel.liftedW := by
    cases ε <;> simp [kernelW, weyl_inverse F ζ hζ q S P]
  rw [hw, mul_one, deformation_value F ζ hζ q S P (sourceSign ε), hf]
  by_cases hx : x ∈ U
  · rw [ite_eq_left hx, Set.indicator_of_mem hx, normPower,
      norm_right_compact F ζ hζ q S S.borel.liftedW ⟨_, hU x hx⟩,
      smul_smul, ← Complex.exp_add]
    simp
  · simp [hx]

private theorem bruhat_families (ε : Sign) (v : InducedModule P) :
    ∃ (J : CompactOpenLevel (ActualCover F ζ hζ q))
      (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
      (n : ℕ) (φ : Fin n → compactLevel S.borel P S.iwasawa (sourceSign ε) J)
      (a : Fin n → ℂ → ℂ) (k : S.iwasawa.compact.toOpenSubgroup)
      (U : Set (LocalField F q)),
      IsCompact U ∧ IsOpen U ∧ 0 < μ U ∧ μ U ≠ ⊤ ∧
      (∀ i, Differentiable ℂ (a i)) ∧
      ∀ (s : ℂ) (x : LocalField F q),
        ∑ i, a i s •
          (compactTrivialization S.borel P S.iwasawa (sourceSign ε)
            (sourceParameter ε s) (φ i).val).val
            (kernelW (LocalField F q) S.borel ε * S.borel.upperRoot (Multiplicative.ofAdd x) * k) =
          U.indicator (fun _ => v) x := by
  obtain ⟨U, hUc, hU⟩ := small_subgroup F ζ hζ q S
  obtain ⟨f, hf⟩ := test_section F ζ hζ q S P (sourceSign ε) v U hUc
  obtain ⟨J, hJ, hφ⟩ := section_common_level F ζ hζ q S P (sourceSign ε) f
  let φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J := ⟨_, hφ⟩
  let a : ℂ → ℂ := fun s => Complex.exp (-sourceParameter ε s *
    (Real.log (localAbs (LocalField F q)
      (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart S.borel.liftedW)))) : ℂ))
  refine ⟨J, hJ, 1, fun _ => φ, fun _ => a, 1, U, hUc, U.isOpen, ?_, ?_, ?_, ?_⟩
  · exact IsOpen.measure_pos μ U.isOpen ⟨0, U.zero_mem⟩
  · exact hUc.measure_ne_top
  · intro i
    dsimp [a]
    cases ε <;> simp only [sourceParameter, reduceCtorEq, ite_true, ite_false] <;> fun_prop
  · intro s x
    simpa only [Fin.sum_univ_one, a, φ, OneMemClass.coe_one] using corrected_test F ζ hζ q S P ε v U hU f hf s x

end OpenCellNonzero.BruhatConstruction

theorem actual_zero_maps_nonzero
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1) :
    actualCanonicalForwardMap F ζ hζ q S P μ hμ ≠ 0 ∧
      actualCanonicalReverseMap F ζ hζ q S P μ hμ ≠ 0 := by
  exact OpenCellNonzero.both_actual_maps_nonzero_of_bruhat_families
    F ζ hζ q S P μ hμ
    (OpenCellNonzero.BruhatConstruction.bruhat_families F ζ hζ q S P μ)

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.OpenCellKernel
section








section

open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory
namespace DedekindZetaZeroFree.KPRankOneOpenCellKernel
open KPLocalPrincipalSeries KPLocalStoneVonNeumann KPRankOneShellContinuation
open KPLocalExceptionalConstruction
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))
variable [ValuativeRel (LocalField F q)] [IsNonarchimedeanLocalField (LocalField F q)]
variable {H D : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CommGroup D] [Finite D]
variable {T : LocalHeisenbergData H D}

variable (A : LocalBorelData (K := LocalField F q) (G := Cover F ζ hζ q) T)
variable (P : Polarization T)

variable [MeasurableSpace (LocalField F q)] [BorelSpace (LocalField F q)]

abbrev multiplicativeMeasure (μ : Measure (LocalField F q)) :=
  KPCubicHaar.multiplicativeHaar (LocalField F q) μ

end

end DedekindZetaZeroFree.KPRankOneOpenCellKernel

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.GlobalIntegralContinuation
section







noncomputable section
namespace DedekindZetaZeroFree.KPRankOneActualShellCaller
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneRootParameter
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)

include hμ in
 theorem integral_integrable_at_level
    (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
    (ε : Sign) (s : ℂ) (hs : convergenceHalfPlane ε s)
    (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
    (g : ActualCover F ζ hζ q) (h : actualTorus F ζ hζ q) :
    Integrable (fun x : LocalField F q =>
      ((compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s)
        (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))).val
        (kernelW (LocalField F q) S.borel ε *
          (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) * g)).val h) μ := by
  exact actual_integral_integrable_at_level_without_uniformizer F ζ hζ q S P μ hμ J hJ ε s hs φ g h

include hμ in
 theorem existsUnique_level_numerator
    (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
    (ε : Sign) :
    ∃! p : LevelLaurentOperator (LocalField F q) S.borel P S.iwasawa J ε,
      IsLevelNumerator (LocalField F q) S.borel P S.iwasawa J μ ε p := by
  exact ⟨actualCanonicalLevelNumerator F ζ hζ q S P J hJ μ hμ ε,
    actualCanonicalLevelNumerator_spec F ζ hζ q S P J hJ μ hμ ε,
    fun p hp => actualCanonicalLevelNumerator_unique
      F ζ hζ q S P J hJ μ hμ ε p hp⟩

include hμ in
 theorem exists_global_intertwining_continuation :
    ∃ B : ∀ (ε : Sign) (_s : ℂ),
        compactPicture S.borel P S.iwasawa (sourceSign ε) →ₗ[ℂ]
          compactPicture S.borel P S.iwasawa (targetSign ε),
      ∀ (ε : Sign) (s : ℂ), denominator (LocalField F q) ε s ≠ 0 →
        (∀ (J : CompactOpenLevel (ActualCover F ζ hζ q))
          (_hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
          (p : LevelLaurentOperator (LocalField F q) S.borel P S.iwasawa J ε),
          IsLevelNumerator (LocalField F q) S.borel P S.iwasawa J μ ε p →
          ∀ (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J),
            B ε s (φ : compactPicture S.borel P S.iwasawa (sourceSign ε)) =
              (continuedLevel (LocalField F q) S.borel P S.iwasawa J ε p s φ :
                compactPicture S.borel P S.iwasawa (targetSign ε))) ∧
        (∀ (g : ActualCover F ζ hζ q)
          (f : sectionSpace S.borel P (sourceSign ε) (sourceParameter ε s)),
          transportToSections (LocalField F q) S.borel P S.iwasawa ε s (B ε s)
            (principalSeries S.borel P (sourceSign ε) (sourceParameter ε s) g f) =
          principalSeries S.borel P (targetSign ε) (targetParameter ε s) g
            (transportToSections (LocalField F q) S.borel P S.iwasawa ε s (B ε s) f)) := by
  refine ⟨KPRankOneShellRepair.actualCanonicalContinued F q ζ hζ S P μ hμ, ?_⟩
  intro ε s hs
  constructor
  · intro J hJ p hp φ
    rw [actualCanonicalLevelNumerator_unique
      F ζ hζ q S P J hJ μ hμ ε p hp]
    exact KPRankOneShellRepair.actualCanonicalContinued_eq_level
      F q ζ hζ S P μ hμ ε s J hJ φ
  · exact KPRankOneShellRepair.actualCanonicalContinued_intertwines
      F q ζ hζ S P μ hμ ε s hs

end DedekindZetaZeroFree.KPRankOneActualShellCaller

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.OppositeCompositionVanishing
section







namespace DedekindZetaZeroFree.KPRankOneOppositeZero

open scoped Valued
open MeasureTheory ValuativeRel KPLocalPrincipalSeries KPRankOneRootParameter
open KPLocalPrincipalSeries KPLocalStoneVonNeumann KPRankOneShellContinuation
open KPRankOneForwardTestVector

noncomputable section

variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K]
variable {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
variable {T : LocalHeisenbergData H D}

set_option backward.isDefEq.respectTransparency false in

theorem both_level_compositions_zero (A : LocalBorelData (K := K) (G := G) T)
    (P : Polarization T) (I : IwasawaData A) (J : CompactOpenLevel G)
    (hJ : (J.toOpenSubgroup : Subgroup G) ≤ I.compact.toOpenSubgroup)
    (μ : Measure K) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation K).integer : Set K) = 1)
    (ζ : (valuation K).integer) (hζ : IsPrimitiveRoot ζ 3)
    (hResidue : KPRankOneCubicResidueReduction.RegularPointResidueOutput K A P I μ)
    (p : LevelLaurentOperator K A P I J .plus)
    (pRev : LevelLaurentOperator K A P I J .minus)
    (hp : IsLevelNumerator K A P I J μ .plus p)
    (hpRev : IsLevelNumerator K A P I J μ .minus pRev) :
    (continuedLevel K A P I J .minus pRev 0).comp
      (continuedLevel K A P I J .plus p 0) = 0 ∧
    (continuedLevel K A P I J .plus p 0).comp
      (continuedLevel K A P I J .minus pRev 0) = 0 := by
  have hq : (residueCardinality K : ℂ) ≠ 0 := by
    exact_mod_cast Nat.card_pos (α := 𝓀[K]) |>.ne'
  have hq1 : (residueCardinality K : ℂ) ≠ 1 := by
    exact_mod_cast (ne_of_gt (Finite.one_lt_card (α := 𝓀[K])))
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (t K 0) (by norm_num : 0 < 3)
  have hz0 : z ≠ 0 := by
    intro h
    apply (inv_ne_zero hq)
    simpa [h, t_zero] using hz.symm
  have hr := hResidue 0 z hz0 hz
      (denominator_ne_zero_at_zero K .plus) (denominator_ne_zero_at_zero K .minus)
      J hJ p pRev hp hpRev
  have hζK : IsPrimitiveRoot (ζ : K) 3 := hζ.map_of_injective
    (Subring.subtype_injective (valuation K).integer)
  have hc := KPRankoneCubicScalarSum.finiteScalar_eq K (ζ : K) hζK
    (KPRankOneCubicResidueReduction.integerMass K μ) (KPCubicHaar.abs K (3 : K))
    z (t K 0) hz0 hz (by simp [t_zero, inv_eq_one, hq1])
  have hc0 : KPRankOneCubicResidueReduction.residueScalar K μ z = 0 := by
    change KPRankoneCubicScalarSum.finiteScalar K _ _ z = 0
    rw [hc]
    change (_ : ℂ) * ((1 - (residueCardinality K : ℂ)⁻¹ * t K 0) *
      (1 - (residueCardinality K : ℂ)⁻¹ * (t K 0)⁻¹) / _) = 0
    simp [t_zero, hq]
  constructor
  · rw [hr.1, hc0]
    exact zero_smul ℂ _
  · rw [hr.2, hc0]
    exact zero_smul ℂ _

end
end DedekindZetaZeroFree.KPRankOneOppositeZero

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.Cubic.SignedWeylConjugation
section







open scoped NumberField
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.ActualFiniteBorel.Geometry
noncomputable section
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))
local notation "K" => q.adicCompletion F
local notation "v" => Sum.inr q
private lemma w_d (y : Kˣ) : KubotaRankTwo.w K * KubotaRankTwo.d K y 1 =
    KPScalarSplitCentral.scalarMatrix F v y *
      (KubotaRankTwo.d K y⁻¹ 1 * KubotaRankTwo.w K) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [KubotaRankTwo.w, KubotaRankTwo.d, Matrix.GeneralLinearGroup.mkOfDetNeZero,
      KPScalarSplitCentral.scalarMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, Matrix.diagonal_apply]
private lemma X_wd (y : Kˣ) :
    KubotaRankTwo.X K (KubotaRankTwo.w K * KubotaRankTwo.d K y 1) = y := by
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, KubotaRankTwo.w, KubotaRankTwo.d,
    Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two, y.ne_zero]
private lemma X_dw (y : Kˣ) :
    KubotaRankTwo.X K (KubotaRankTwo.d K y 1 * KubotaRankTwo.w K) = 1 := by
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, KubotaRankTwo.w, KubotaRankTwo.d,
    Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two]
private lemma B1 (y : Kˣ) : KPHilbert.B3 F ζ hζ v 1 y = 1 :=
  KubotaDefectSymbolAlgebra.one_left _ _ _ (KPHilbert.B3_laws F ζ hζ v).1 y
private lemma B2 (y : Kˣ) : KPHilbert.B3 F ζ hζ v y 1 = 1 :=
  KubotaDefectSymbolAlgebra.one_right _ _ _ (KPHilbert.B3_laws F ζ hζ v).2.1 y
private lemma sigma_wd (y : Kˣ) :
    KPLocalCover.sigmaTwo F ζ hζ v (KubotaRankTwo.w K) (KubotaRankTwo.d K y 1) = 1 := by
  simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, X_wd,
    B1, B2, (KPHilbert.B3_laws F ζ hζ v).2.2.2.2.2]
private lemma sigma_dw (y : Kˣ) :
    KPLocalCover.sigmaTwo F ζ hζ v (KubotaRankTwo.d K y 1) (KubotaRankTwo.w K) = 1 := by
  simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, X_dw,
    B1, B2]
private lemma sigma_scalar_dw (y : Kˣ) :
    KPLocalCover.sigmaTwo F ζ hζ v (KPScalarSplitCentral.scalarMatrix F v y)
      (KubotaRankTwo.d K y⁻¹ 1 * KubotaRankTwo.w K) = 1 := by
  have hx : KubotaRankTwo.X K (KPScalarSplitCentral.scalarMatrix F v y) = y := by
    apply Units.ext
    simp [KubotaRankTwo.X, KubotaRankTwo.x, KPScalarSplitCentral.scalarMatrix,
      Matrix.scalar, Matrix.diagonal_apply]
  have hb : KPHilbert.B3 F ζ hζ v (y ^ 2) y⁻¹ = 1 := by
    rw [KubotaDefectSymbolAlgebra.inv_right _ _ _ (KPHilbert.B3_laws F ζ hζ v).2.1]
    simp only [pow_two, (KPHilbert.B3_laws F ζ hζ v).1,
      (KPHilbert.B3_laws F ζ hζ v).2.2.2.2.2, one_mul, inv_one]
  simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, X_dw,
    ← w_d F q y, X_wd, hx, B1, B2, hb]
private lemma raw_w_A (y : Kˣ) :
    KPStandardLocalRootLifts.signedW F ζ hζ v * KPStandardLocalRootLifts.A F ζ hζ v y =
      KPScalarSplitCentral.scalarHom F ζ hζ v y *
        (KPStandardLocalRootLifts.A F ζ hζ v y⁻¹ * KPStandardLocalRootLifts.signedW F ζ hζ v) := by
  rw [KPStandardLocalRootLifts.signedW, KPStandardLocalRootLifts.A,
    KPStandardLocalRootLifts.A, KPLocalCover.sectionMap_mul, sigma_wd,
    map_one, one_mul, KPLocalCover.sectionMap_mul, sigma_dw, map_one, one_mul]
  change _ = KPLocalCover.sectionMap F ζ hζ v
    (KPScalarSplitCentral.scalarMatrix F v y) * _
  rw [KPLocalCover.sectionMap_mul, sigma_scalar_dw, map_one, one_mul, w_d F q y]

theorem signedW_conjugates_A (y : Kˣ) :
    (KPPGLLocalCover.signedW F ζ hζ v)⁻¹ * KPPGLLocalCover.A F ζ hζ v y *
      KPPGLLocalCover.signedW F ζ hζ v = KPPGLLocalCover.A F ζ hζ v y⁻¹ := by
  have he := congrArg (KPPGLLocalCover.coverQuotient F ζ hζ v) (raw_w_A F ζ hζ q y)
  have hs : KPPGLLocalCover.coverQuotient F ζ hζ v
      (KPScalarSplitCentral.scalarHom F ζ hζ v y) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨y, rfl⟩
  simp only [map_mul, hs, one_mul] at he
  change KPPGLLocalCover.signedW F ζ hζ v * KPPGLLocalCover.A F ζ hζ v y =
    KPPGLLocalCover.A F ζ hζ v y⁻¹ * KPPGLLocalCover.signedW F ζ hζ v at he
  have hw : (KPPGLLocalCover.signedW F ζ hζ v)⁻¹ = KPPGLLocalCover.signedW F ζ hζ v := by
    apply inv_eq_of_mul_eq_one_left
    exact (pow_two _).symm.trans (KPPGLLocalCover.signedW_sq F ζ hζ v)
  rw [hw, he, mul_assoc]
  simpa [← pow_two, KPPGLLocalCover.signedW_sq] using
    congrArg (fun w => KPPGLLocalCover.A F ζ hζ v y⁻¹ * w)
      (KPPGLLocalCover.signedW_sq F ζ hζ v)

theorem signedW_conjugates_normalWord (e : rootsOfUnity 3 F) (y : Kˣ) :
    (KPPGLLocalCover.signedW F ζ hζ v)⁻¹ * ActualFiniteTorus.normalWord F ζ hζ q e y *
      KPPGLLocalCover.signedW F ζ hζ v = ActualFiniteTorus.normalWord F ζ hζ q e y⁻¹ := by
  have hc := Subgroup.mem_center_iff.mp
    (KPPGLLocalCover.centralInjection_range_le_center F ζ hζ v ⟨e, rfl⟩)
    ((KPPGLLocalCover.signedW F ζ hζ v)⁻¹)
  unfold ActualFiniteTorus.normalWord
  rw [← mul_assoc, hc, mul_assoc, mul_assoc, ← mul_assoc
    ((KPPGLLocalCover.signedW F ζ hζ v)⁻¹), signedW_conjugates_A]

theorem signedW_preserves_torus (t : ActualFiniteTorus.H F ζ hζ q) :
    (KPPGLLocalCover.signedW F ζ hζ v)⁻¹ * t.val * KPPGLLocalCover.signedW F ζ hζ v ∈
      ActualFiniteTorus.H F ζ hζ q := by
  rw [(ActualFiniteTorus.actual_torus_normal_form F ζ hζ q).2.2.1 t,
    signedW_conjugates_normalWord]
  exact (ActualFiniteTorus.actual_torus_normal_form F ζ hζ q).1 _ _

end
end DedekindZetaZeroFree.ActualFiniteBorel.Geometry

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.Cubic.WeylAction
section






open scoped NumberField
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.ActualFiniteBorel.Geometry
noncomputable section
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))
local notation "H" => ActualFiniteTorus.H F ζ hζ q
local notation "W" => KPPGLLocalCover.signedW F ζ hζ (Sum.inr q)

 theorem W_inv : W⁻¹ = W := by
  apply inv_eq_of_mul_eq_one_left
  exact (pow_two _).symm.trans (KPPGLLocalCover.signedW_sq F ζ hζ (Sum.inr q))

def weyl : H ≃ₜ* H where
  toFun t := ⟨W⁻¹ * t.val * W, signedW_preserves_torus F ζ hζ q t⟩
  invFun t := ⟨W⁻¹ * t.val * W, signedW_preserves_torus F ζ hζ q t⟩
  left_inv t := by
    apply Subtype.ext
    change W⁻¹ * (W⁻¹ * t.val * W) * W = t.val
    rw [W_inv]
    simp only [← mul_assoc, ← pow_two, KPPGLLocalCover.signedW_sq, one_mul]
    rw [mul_assoc, ← pow_two, KPPGLLocalCover.signedW_sq, mul_one]
  right_inv t := by
    apply Subtype.ext
    change W⁻¹ * (W⁻¹ * t.val * W) * W = t.val
    rw [W_inv]
    simp only [← mul_assoc, ← pow_two, KPPGLLocalCover.signedW_sq, one_mul]
    rw [mul_assoc, ← pow_two, KPPGLLocalCover.signedW_sq, mul_one]
  map_mul' x y := by
    apply Subtype.ext
    change W⁻¹ * (x.val * y.val) * W = (W⁻¹ * x.val * W) * (W⁻¹ * y.val * W)
    group
  continuous_toFun := (continuous_const.mul continuous_subtype_val |>.mul continuous_const).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtype_val |>.mul continuous_const).subtype_mk _

def weylCenter : ActualFiniteTorus.C F ζ hζ q ≃* ActualFiniteTorus.C F ζ hζ q :=
  Subgroup.centerCongr (weyl F ζ hζ q).toMulEquiv

theorem weyl_central (e : rootsOfUnity 3 F) :
    weyl F ζ hζ q (ActualFiniteTorus.central F ζ hζ q e) =
      ActualFiniteTorus.central F ζ hζ q e := by
  apply Subtype.ext
  change W⁻¹ * (KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e) * W = _
  have hc := Subgroup.mem_center_iff.mp
    (KPPGLLocalCover.centralInjection_range_le_center F ζ hζ (Sum.inr q) ⟨e, rfl⟩) W
  rw [mul_assoc, ← hc, ← mul_assoc, inv_mul_cancel, one_mul]
  rfl

theorem weyl_cube (y : (q.adicCompletion F)ˣ) :
    weylCenter F ζ hζ q (ActualFiniteTorus.cubeLift F ζ hζ q y) =
      ActualFiniteTorus.cubeLift F ζ hζ q y⁻¹ := by
  apply Subtype.ext
  apply Subtype.ext
  change W⁻¹ * ActualFiniteTorus.normalWord F ζ hζ q 1 (y ^ 3) * W =
    ActualFiniteTorus.normalWord F ζ hζ q 1 (y⁻¹ ^ 3)
  simpa using signedW_conjugates_normalWord F ζ hζ q 1 (y ^ 3)

end
end DedekindZetaZeroFree.ActualFiniteBorel.Geometry

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.CenterInducedDiagonalComparison
section






namespace DedekindZetaZeroFree.KPRankOneCenterInducedDiagonalComparison

open scoped NumberField Valued TensorProduct commutatorElement
open NumberField IsDedekindDomain MeasureTheory
open KPLocalStoneVonNeumann KPLocalPrincipalSeries KPRankOneShellContinuation
open KPRankOneOpenCellKernel

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
variable [ValuativeRel (LocalField F q)] [IsNonarchimedeanLocalField (LocalField F q)]
variable {H D : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CommGroup D] [Finite D] [DecidableEq D]
variable (T : LocalHeisenbergData H D)
variable (A : LocalBorelData (K := LocalField F q) (G := Cover F ζ hζ q) T)
variable (P : Polarization T)

abbrev CenterModule := FinitePolarization.inducedSpace T.C T.ω.toMonoidHom

def centerTorus (ε : Sign) : Representation ℂ H (CenterModule T) :=
  match ε with
  | .plus => inducedRepresentation T.C T.ω.toMonoidHom
  | .minus => (inducedRepresentation T.C T.ω.toMonoidHom).comp
      A.weyl.toMulEquiv.toMonoidHom

omit [DecidableEq D] in
 theorem scalar_one (z : ℂ) : inducingScalar A z 1 = 1 := by
  simp [inducingScalar, deltaHalf, normPower, localAbs_one]

omit [DecidableEq D] in
 theorem scalar_mul (z : ℂ) (b c : A.B) :
    inducingScalar A z (b * c) = inducingScalar A z b * inducingScalar A z c := by
  have hn (x y : (LocalField F q)ˣ) (s : ℂ) :
      normPower (LocalField F q) (x * y) s =
        normPower (LocalField F q) x s * normPower (LocalField F q) y s := by
    rw [normPower, localAbs_mul, Real.log_mul
      (ne_of_gt (localAbs_pos _ x)) (ne_of_gt (localAbs_pos _ y)), Complex.ofReal_add,
      mul_add, Complex.exp_add]
    rfl
  simp only [inducingScalar, deltaHalf, map_mul, hn]
  ring

omit [DecidableEq D] in

def centerInducingAction (ε : Sign) (z : ℂ) :
    Representation ℂ A.B (CenterModule T) where
  toFun b := inducingScalar A z b • (centerTorus F ζ hζ q T A ε) (A.retract b)
  map_one' := by simp [scalar_one, map_one]
  map_mul' := by
    intro b c
    simp only [scalar_mul, map_mul]
    ext v
    simp [Module.End.mul_apply, smul_smul, mul_comm]

omit [DecidableEq D] in

def centerSectionSpace (ε : Sign) (z : ℂ) :
    Submodule ℂ (Cover F ζ hζ q → CenterModule T) where
  carrier := {f | (∀ (b : A.B) (g : Cover F ζ hζ q),
    f ((b : Cover F ζ hζ q) * g) = centerInducingAction F ζ hζ q T A ε z b (f g)) ∧
    SmoothVector vectorRightTranslation f}
  zero_mem' := by
    constructor
    · intros; simp
    · exact ⟨⊤, by intros; simp⟩
  add_mem' := by
    intro f g hf hg
    constructor
    · intro b x
      change f _ + g _ = centerInducingAction F ζ hζ q T A ε z b (f x + g x)
      rw [hf.1 b x, hg.1 b x, map_add]
    · obtain ⟨J, hJ⟩ := hf.2
      obtain ⟨L, hL⟩ := hg.2
      refine ⟨J ⊓ L, ?_⟩
      intro j hj
      simp [hJ j hj.1, hL j hj.2]
  smul_mem' := by
    intro c f hf
    constructor
    · intro b x
      change c • f _ = centerInducingAction F ζ hζ q T A ε z b (c • f x)
      rw [hf.1 b x, map_smul]
    · obtain ⟨J, hJ⟩ := hf.2
      exact ⟨J, fun j hj => by simp [hJ j hj]⟩

omit [DecidableEq D] in

def centerPrincipalSeries (ε : Sign) (z : ℂ) :
    Representation ℂ (Cover F ζ hζ q) (centerSectionSpace F ζ hζ q T A ε z) :=
  vectorRightTranslation.subrepresentation (centerSectionSpace F ζ hζ q T A ε z)
    (by
      intro g f hf
      constructor
      · intro b x
        change f (((b : Cover F ζ hζ q) * x) * g) =
          centerInducingAction F ζ hζ q T A ε z b (f (x * g))
        rw [mul_assoc, hf.1 b (x * g)]
      · have hs : f ∈ smoothSubmodule vectorRightTranslation :=
          (mem_smoothSubmodule _ f).mpr hf.2
        exact (mem_smoothSubmodule _ _).mp (smoothSubmodule_stable _ g hs))

omit [DecidableEq D] in

def centerCompactPicture (I : IwasawaData A) (ε : Sign) :
    Submodule ℂ (I.compact.toOpenSubgroup → CenterModule T) where
  carrier := {φ | (∀ (b : A.B) (k k' : I.compact.toOpenSubgroup),
    (k' : Cover F ζ hζ q) = (b : Cover F ζ hζ q) * (k : Cover F ζ hζ q) →
    φ k' = centerInducingAction F ζ hζ q T A ε 0 b (φ k)) ∧
    SmoothVector (vectorRightTranslation (G := I.compact.toOpenSubgroup)) φ}
  zero_mem' := by
    constructor
    · intros; simp
    · exact ⟨⊤, by intros; simp⟩
  add_mem' := by
    intro f g hf hg
    constructor
    · intro b k k' he
      change f k' + g k' = centerInducingAction F ζ hζ q T A ε 0 b (f k + g k)
      rw [hf.1 b k k' he, hg.1 b k k' he, map_add]
    · obtain ⟨J, hJ⟩ := hf.2
      obtain ⟨L, hL⟩ := hg.2
      refine ⟨J ⊓ L, ?_⟩
      intro j hj
      simp [hJ j hj.1, hL j hj.2]
  smul_mem' := by
    intro c f hf
    constructor
    · intro b k k' he
      change c • f k' = centerInducingAction F ζ hζ q T A ε 0 b (c • f k)
      rw [hf.1 b k k' he, map_smul]
    · obtain ⟨J, hJ⟩ := hf.2
      exact ⟨J, fun j hj => by simp [hJ j hj]⟩

omit [DecidableEq D] in

def centerCompactTrivialization (I : IwasawaData A) (ε : Sign) (z : ℂ) :
    centerCompactPicture F ζ hζ q T A I ε ≃ₗ[ℂ]
      centerSectionSpace F ζ hζ q T A ε z where
  toFun φ := ⟨fun g => centerInducingAction F ζ hζ q T A ε z (I.borelPart g)
    (φ.val (I.compactPart g)), by
      have hagree (b : A.B) (hb : (b : Cover F ζ hζ q) ∈ I.compact.toOpenSubgroup) :
          centerInducingAction F ζ hζ q T A ε z b =
            centerInducingAction F ζ hζ q T A ε 0 b := by
        ext v
        simp [centerInducingAction, inducingScalar, deltaHalf, normPower,
          I.intersection_norm b hb]
      exact (KPLocalPrincipalSeriesRaw.fixed_iwasawa_laws A.B I.compact.toOpenSubgroup
        (centerInducingAction F ζ hζ q T A ε 0) (centerInducingAction F ζ hζ q T A ε z)
        I.borelPart I.compactPart I.decomposition I.borelPart_compact
        I.compactPart_compact hagree).2.2.2.1 φ.val φ.property⟩
  invFun f := ⟨fun k => f.val (k : Cover F ζ hζ q), by
      have hagree (b : A.B) (hb : (b : Cover F ζ hζ q) ∈ I.compact.toOpenSubgroup) :
          centerInducingAction F ζ hζ q T A ε z b =
            centerInducingAction F ζ hζ q T A ε 0 b := by
        ext v
        simp [centerInducingAction, inducingScalar, deltaHalf, normPower,
          I.intersection_norm b hb]
      exact (KPLocalPrincipalSeriesRaw.fixed_iwasawa_laws A.B I.compact.toOpenSubgroup
        (centerInducingAction F ζ hζ q T A ε 0) (centerInducingAction F ζ hζ q T A ε z)
        I.borelPart I.compactPart I.decomposition I.borelPart_compact
        I.compactPart_compact hagree).2.2.2.2.1 f.val f.property⟩
  map_add' := by intros; apply Subtype.ext; funext g; simp
  map_smul' := by intros; apply Subtype.ext; funext g; simp
  left_inv := by
    intro φ
    apply Subtype.ext
    funext k
    simp [I.borelPart_compact, I.compactPart_compact]
  right_inv := by
    intro f
    apply Subtype.ext
    funext g
    exact (f.property.1 (I.borelPart g) (I.compactPart g)).symm.trans
      (congrArg f.val (I.decomposition g).symm)

omit [DecidableEq D] in

def centerCompactLevel (I : IwasawaData A) (ε : Sign)
    (J : CompactOpenLevel (Cover F ζ hζ q)) :
    Submodule ℂ (centerCompactPicture F ζ hζ q T A I ε) where
  carrier := {φ | ∀ (j : J.toOpenSubgroup) (k k' : I.compact.toOpenSubgroup),
    (k' : Cover F ζ hζ q) = (k : Cover F ζ hζ q) * (j : Cover F ζ hζ q) →
    φ.val k' = φ.val k}
  zero_mem' := by
    change ∀ j k k', _ → _
    intros; rfl
  add_mem' := by
    intro f g hf hg j k k' he
    change f.val k' + g.val k' = f.val k + g.val k
    rw [hf j k k' he, hg j k k' he]
  smul_mem' := by
    intro c f hf j k k' he
    change c • f.val k' = c • f.val k
    rw [hf j k k' he]

omit [DecidableEq D] in
abbrev CenterLevelLaurentOperator (I : IwasawaData A)
    (J : CompactOpenLevel (Cover F ζ hζ q)) (ε : Sign) :=
  ℤ →₀ (centerCompactLevel F ζ hζ q T A I (sourceSign ε) J →ₗ[ℂ]
    centerCompactLevel F ζ hζ q T A I (targetSign ε) J)

omit [DecidableEq D] in
def centerEvaluate (I : IwasawaData A) (J : CompactOpenLevel (Cover F ζ hζ q))
    (ε : Sign) (p : CenterLevelLaurentOperator F ζ hζ q T A I J ε) (u : ℂˣ) :
    centerCompactLevel F ζ hζ q T A I (sourceSign ε) J →ₗ[ℂ]
      centerCompactLevel F ζ hζ q T A I (targetSign ε) J :=
  p.sum (fun n M => ((u : ℂ) ^ n) • M)

variable [MeasurableSpace (LocalField F q)] [BorelSpace (LocalField F q)]

omit [DecidableEq D] in

def centerIntegralCoordinate (μ : Measure (LocalField F q)) (ε : Sign) (z : ℂ)
    (f : centerSectionSpace F ζ hζ q T A (sourceSign ε) (sourceParameter ε z))
    (g : Cover F ζ hζ q) (h : H) : ℂ :=
  ∫ x : LocalField F q,
    (f.val (kernelW (LocalField F q) A ε * nLift F ζ hζ q x * g)).val h ∂μ

omit [DecidableEq D] in

def IsCenterLevelNumerator (I : IwasawaData A)
    (J : CompactOpenLevel (Cover F ζ hζ q)) (μ : Measure (LocalField F q))
    (ε : Sign) (p : CenterLevelLaurentOperator F ζ hζ q T A I J ε) : Prop :=
  ∀ z : ℂ, convergenceHalfPlane ε z →
    ∀ (φ : centerCompactLevel F ζ hζ q T A I (sourceSign ε) J)
      (k : I.compact.toOpenSubgroup) (h : H),
    ((centerEvaluate F ζ hζ q T A I J ε p (evaluationUnit (LocalField F q) ε z) φ :
      centerCompactPicture F ζ hζ q T A I (targetSign ε)).val k).val h =
    denominator (LocalField F q) ε z *
      centerIntegralCoordinate F ζ hζ q T A μ ε z
        (centerCompactTrivialization F ζ hζ q T A I (sourceSign ε) (sourceParameter ε z)
          (φ : centerCompactPicture F ζ hζ q T A I (sourceSign ε))) (k : Cover F ζ hζ q) h

omit [DecidableEq D] in
def centerContinuedLevel (I : IwasawaData A)
    (J : CompactOpenLevel (Cover F ζ hζ q)) (ε : Sign)
    (p : CenterLevelLaurentOperator F ζ hζ q T A I J ε) (z : ℂ) :
    centerCompactLevel F ζ hζ q T A I (sourceSign ε) J →ₗ[ℂ]
      centerCompactLevel F ζ hζ q T A I (targetSign ε) J :=
  (denominator (LocalField F q) ε z)⁻¹ •
    centerEvaluate F ζ hζ q T A I J ε p (evaluationUnit (LocalField F q) ε z)

omit [DecidableEq D] in

structure TauStandardFamily (I : IwasawaData A) (μ : Measure (LocalField F q)) where
  op : ∀ (ε : Sign) (z : ℂ),
    sectionSpace A P (sourceSign ε) (sourceParameter ε z) →ₗ[ℂ]
      sectionSpace A P (targetSign ε) (targetParameter ε z)
  intertwining : ∀ ε z, denominator (LocalField F q) ε z ≠ 0 →
    ∀ (g : Cover F ζ hζ q) f,
      op ε z (principalSeries A P (sourceSign ε) (sourceParameter ε z) g f) =
        principalSeries A P (targetSign ε) (targetParameter ε z) g (op ε z f)
  numerators : ∀ (J : CompactOpenLevel (Cover F ζ hζ q)),
    (J.toOpenSubgroup : Subgroup (Cover F ζ hζ q)) ≤ I.compact.toOpenSubgroup →
    ∀ ε, ∃! p : LevelLaurentOperator (LocalField F q) A P I J ε,
      IsLevelNumerator (LocalField F q) A P I J μ ε p
  integral_eq : ∀ ε z, convergenceHalfPlane ε z →
    ∀ (f : sectionSpace A P (sourceSign ε) (sourceParameter ε z))
      (g : Cover F ζ hζ q) (h : H),
      Integrable (fun x : LocalField F q =>
        (f.val (kernelW (LocalField F q) A ε * nLift F ζ hζ q x * g)).val h) μ ∧
      ((op ε z f).val g).val h = ∫ x : LocalField F q,
        (f.val (kernelW (LocalField F q) A ε * nLift F ζ hζ q x * g)).val h ∂μ
  shell_eq : ∀ (J : CompactOpenLevel (Cover F ζ hζ q)) ε
    (p : LevelLaurentOperator (LocalField F q) A P I J ε),
    IsLevelNumerator (LocalField F q) A P I J μ ε p →
    ∀ z, denominator (LocalField F q) ε z ≠ 0 →
    ∀ φ : compactLevel A P I (sourceSign ε) J,
      op ε z (compactTrivialization A P I (sourceSign ε) (sourceParameter ε z)
        (φ : compactPicture A P I (sourceSign ε))) =
      compactTrivialization A P I (targetSign ε) (targetParameter ε z)
        (continuedLevel (LocalField F q) A P I J ε p z φ : compactPicture A P I (targetSign ε))

omit [DecidableEq D] in

structure CenterStandardFamily (I : IwasawaData A) (μ : Measure (LocalField F q)) where
  op : ∀ (ε : Sign) (z : ℂ),
    centerSectionSpace F ζ hζ q T A (sourceSign ε) (sourceParameter ε z) →ₗ[ℂ]
      centerSectionSpace F ζ hζ q T A (targetSign ε) (targetParameter ε z)
  intertwining : ∀ ε z, denominator (LocalField F q) ε z ≠ 0 →
    ∀ (g : Cover F ζ hζ q) f,
      op ε z (centerPrincipalSeries F ζ hζ q T A (sourceSign ε) (sourceParameter ε z) g f) =
        centerPrincipalSeries F ζ hζ q T A (targetSign ε) (targetParameter ε z) g (op ε z f)
  numerators : ∀ (J : CompactOpenLevel (Cover F ζ hζ q)),
    (J.toOpenSubgroup : Subgroup (Cover F ζ hζ q)) ≤ I.compact.toOpenSubgroup →
    ∀ ε, ∃! p : CenterLevelLaurentOperator F ζ hζ q T A I J ε,
      IsCenterLevelNumerator F ζ hζ q T A I J μ ε p
  integral_eq : ∀ ε z, convergenceHalfPlane ε z →
    ∀ (f : centerSectionSpace F ζ hζ q T A (sourceSign ε) (sourceParameter ε z))
      (g : Cover F ζ hζ q) (h : H),
      Integrable (fun x : LocalField F q =>
        (f.val (kernelW (LocalField F q) A ε * nLift F ζ hζ q x * g)).val h) μ ∧
      ((op ε z f).val g).val h = centerIntegralCoordinate F ζ hζ q T A μ ε z f g h
  shell_eq : ∀ (J : CompactOpenLevel (Cover F ζ hζ q)) ε
    (p : CenterLevelLaurentOperator F ζ hζ q T A I J ε),
    IsCenterLevelNumerator F ζ hζ q T A I J μ ε p →
    ∀ z, denominator (LocalField F q) ε z ≠ 0 →
    ∀ φ : centerCompactLevel F ζ hζ q T A I (sourceSign ε) J,
      op ε z (centerCompactTrivialization F ζ hζ q T A I (sourceSign ε) (sourceParameter ε z)
        (φ : centerCompactPicture F ζ hζ q T A I (sourceSign ε))) =
      centerCompactTrivialization F ζ hζ q T A I (targetSign ε) (targetParameter ε z)
        (centerContinuedLevel F ζ hζ q T A I J ε p z φ :
          centerCompactPicture F ζ hζ q T A I (targetSign ε))

abbrev Multiplicity := Module.Dual ℂ (InducedModule P)

def centerMatrixCoefficient (v : InducedModule P) (ℓ : Multiplicity T P) : CenterModule T :=
  ⟨fun h => ℓ (tau P h v), by
    intro c h
    change ℓ (tau P ((c : H) * h) v) = (T.ω c : ℂ) * ℓ (tau P h v)
    rw [map_mul]
    change ℓ (tau P (c : H) (tau P h v)) = _
    rw [tau_hasCentralCharacter T P c, map_smul]
    rfl⟩

def centerCoefficientMap : InducedModule P ⊗[ℂ] Multiplicity T P →ₗ[ℂ] CenterModule T :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (centerMatrixCoefficient T P)
    (by intro v w ℓ; apply Subtype.ext; funext h; simp [centerMatrixCoefficient])
    (by intro c v ℓ; apply Subtype.ext; funext h; simp [centerMatrixCoefficient])
    (by intro v ℓ m; apply Subtype.ext; funext h; rfl)
    (by intro c v ℓ; apply Subtype.ext; funext h; rfl))

@[simp] theorem centerCoefficientMap_tmul (v : InducedModule P) (ℓ : Multiplicity T P) (h : H) :
    (centerCoefficientMap T P (v ⊗ₜ[ℂ] ℓ)).val h = ℓ (tau P h v) := rfl

theorem centerCoefficientMap_natural (ε : Sign) (h : H)
    (v : InducedModule P ⊗[ℂ] Multiplicity T P) :
    centerTorus F ζ hζ q T A ε h (centerCoefficientMap T P v) =
      centerCoefficientMap T P (TensorProduct.map
        (match ε with | .plus => tau P h | .minus => weylConjugate P A.weyl h)
        (LinearMap.id : Multiplicity T P →ₗ[ℂ] Multiplicity T P) v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul v ℓ =>
    apply Subtype.ext
    funext x
    cases ε <;>
      change ℓ (tau P (x * _) v) = ℓ (tau P x (tau P _ v)) <;>
      rw [map_mul] <;> rfl
  | add v w hv hw => simp only [map_add, hv, hw]

omit [DecidableEq D] in
def tauEvaluation (ε : Sign) (z : ℂ) (g : Cover F ζ hζ q) :
    sectionSpace A P ε z →ₗ[ℂ] InducedModule P where
  toFun f := f.val g
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem tauSection_has_compact_level (I : IwasawaData A) (ε : Sign) (z : ℂ)
    (f : sectionSpace A P ε z) :
    ∃ (J : CompactOpenLevel (Cover F ζ hζ q)),
      (J.toOpenSubgroup : Subgroup (Cover F ζ hζ q)) ≤ I.compact.toOpenSubgroup ∧
      ∃ φ : compactLevel A P I ε J,
        compactTrivialization A P I ε z (φ : compactPicture A P I ε) = f := by
  obtain ⟨U, hU⟩ := f.property.2
  let J : CompactOpenLevel (Cover F ζ hζ q) :=
    ⟨I.compact.toOpenSubgroup ⊓ U, I.compact.isCompact.inter_right U.isClosed⟩
  have hJ : (J.toOpenSubgroup : Subgroup (Cover F ζ hζ q)) ≤
      I.compact.toOpenSubgroup := fun _ h => h.1
  let φ := (compactTrivialization A P I ε z).symm f
  have hφ : φ ∈ compactLevel A P I ε J := by
    apply (compact_level_identification A P I ε J hJ z φ).mpr
    intro j
    change principalSeries A P ε z (j : Cover F ζ hζ q)
      (compactTrivialization A P I ε z φ) = compactTrivialization A P I ε z φ
    simp only [φ, LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    exact hU (j : Cover F ζ hζ q) j.property.2
  exact ⟨J, hJ, ⟨φ, hφ⟩, (compactTrivialization A P I ε z).apply_symm_apply f⟩

theorem centerSection_has_compact_level (I : IwasawaData A) (ε : Sign) (z : ℂ)
    (f : centerSectionSpace F ζ hζ q T A ε z) :
    ∃ (J : CompactOpenLevel (Cover F ζ hζ q)),
      (J.toOpenSubgroup : Subgroup (Cover F ζ hζ q)) ≤ I.compact.toOpenSubgroup ∧
      ∃ φ : centerCompactLevel F ζ hζ q T A I ε J,
        centerCompactTrivialization F ζ hζ q T A I ε z
          (φ : centerCompactPicture F ζ hζ q T A I ε) = f := by
  obtain ⟨U, hU⟩ := f.property.2
  let J : CompactOpenLevel (Cover F ζ hζ q) :=
    ⟨I.compact.toOpenSubgroup ⊓ U, I.compact.isCompact.inter_right U.isClosed⟩
  let φ := (centerCompactTrivialization F ζ hζ q T A I ε z).symm f
  have hφ : φ ∈ centerCompactLevel F ζ hζ q T A I ε J := by
    intro j k k' he
    change f.val (k' : Cover F ζ hζ q) = f.val (k : Cover F ζ hζ q)
    rw [he]
    exact congrFun (hU (j : Cover F ζ hζ q) j.property.2) (k : Cover F ζ hζ q)
  exact ⟨J, fun _ h => h.1, ⟨φ, hφ⟩,
    (centerCompactTrivialization F ζ hζ q T A I ε z).apply_symm_apply f⟩

private theorem isotropic_square {D : Type*} [CommGroup D] [Finite D]
    (b : D →* (D →* rootsOfUnity 3 ℂ))
    (halt : ∀ d : D, b d d = 1) (hperfect : Function.Bijective b)
    (L : Subgroup D) (hL : FinitePolarization.IsMaximalIsotropic b L) :
    Nat.card D = L.index ^ 2 := by
  classical
  have hexp : ∀ x : D, x ^ 3 = 1 := by
    intro x
    apply hperfect.1
    apply MonoidHom.ext
    intro y
    change b (x ^ 3) y = b 1 y
    simp only [map_pow, map_one, MonoidHom.pow_apply, MonoidHom.one_apply]
    apply Subtype.ext
    exact (mem_rootsOfUnity 3 _).mp (b x y).property
  let p : D →* (D →* ℂˣ) := (MonoidHom.compHom (rootsOfUnity 3 ℂ).subtype).comp b
  have hp : Function.Bijective p := by
    constructor
    · intro x y h
      apply hperfect.1
      apply MonoidHom.ext
      intro z
      apply Subtype.ext
      exact congrArg (fun f : D →* ℂˣ => f z) h
    · intro f
      let f' : D →* rootsOfUnity 3 ℂ := f.codRestrict _ (fun x => by
        rw [mem_rootsOfUnity, ← map_pow, hexp, map_one])
      obtain ⟨x, hx⟩ := hperfect.2 f'
      refine ⟨x, ?_⟩
      apply MonoidHom.ext
      intro z
      exact congrArg (fun g : D →* rootsOfUnity 3 ℂ => (g z : ℂˣ)) hx
  have horth := FinitePolarization.orthogonal_eq_of_isMaximalIsotropic b halt hL
  let k := (MonoidHom.domRestrictHom L ℂˣ).ker
  have hmem : ∀ x : D, p x ∈ k ↔ x ∈ L := by
    intro x
    change (MonoidHom.domRestrictHom L ℂˣ) (p x) = 1 ↔ x ∈ L
    have hr : x ∈ L ↔ ∀ l : L, b (l : D) x = 1 := by
      rw [← FinitePolarization.mem_orthogonal, horth]
    rw [hr]
    constructor
    · intro hx l
      have h := congrArg (fun f : L →* ℂˣ => f l) hx
      have h' : b x l = 1 := Subtype.ext h
      rw [FinitePolarization.pairing_swap_inv b halt, h', inv_one]
    · intro hx
      apply MonoidHom.ext
      intro l
      change (b x l : ℂˣ) = 1
      rw [FinitePolarization.pairing_swap_inv b halt, hx, inv_one]
      rfl
  let f : L → k := fun x => ⟨p x, (hmem x).mpr x.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      exact hp.1 (congrArg Subtype.val h)
    · intro y
      obtain ⟨x, hx⟩ := hp.2 y
      have hxL : x ∈ L := (hmem x).mp (hx ▸ y.property)
      exact ⟨⟨x, hxL⟩, Subtype.ext hx⟩
  have hc : Nat.card L = L.index := by
    rw [Nat.card_congr (Equiv.ofBijective f hf)]
    exact (CommGroup.card_domRestrictHom_ker ℂ L).trans L.index_eq_card.symm
  rw [← L.card_mul_index, hc, pow_two]

 def displacement (rep : D → H) (hrep : ∀ d, T.π (rep d) = d) (x : H) : T.C :=
  ⟨x * (rep (T.π x))⁻¹, by
    rw [← T.quotient_kernel]
    change T.π (x * (rep (T.π x))⁻¹) = 1
    simp [hrep]⟩

omit [DecidableEq D] in

def centerCoordinates (rep : D → H) (hrep : ∀ d, T.π (rep d) = d) :
    CenterModule T ≃ₗ[ℂ] (D → ℂ) where
  toFun v d := v.val (rep d)
  invFun v := ⟨fun x => (T.ω (displacement T rep hrep x) : ℂ) * v (T.π x), by
    intro c x
    have hc : T.π (c : H) = 1 := by
      have : (c : H) ∈ T.π.ker := by rw [T.quotient_kernel]; exact c.property
      exact this
    have hcx : T.π ((c : H) * x) = T.π x := by simp [hc]
    have he : displacement T rep hrep ((c : H) * x) = c * displacement T rep hrep x := by
      apply Subtype.ext
      simp only [displacement, hcx, Subgroup.coe_mul]
      exact mul_assoc _ _ _
    simp only [he, hcx, map_mul, Units.val_mul]
    exact mul_assoc _ _ _⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  left_inv := by
    intro v
    apply Subtype.ext
    funext x
    have hx : (displacement T rep hrep x : H) * rep (T.π x) = x := by
      dsimp [displacement]; simp
    exact (v.property (displacement T rep hrep x) (rep (T.π x))).symm.trans (by rw [hx])
  right_inv := by
    intro v
    funext d
    have he : displacement T rep hrep (rep d) = 1 := by
      apply Subtype.ext
      simp [displacement, hrep]
    change (T.ω (displacement T rep hrep (rep d)) : ℂ) * v (T.π (rep d)) = v d
    rw [he, map_one, hrep]
    simp

theorem center_quotient_dimension :
    Module.finrank ℂ (CenterModule T) = Nat.card D ∧
    Nat.card D = Module.finrank ℂ (InducedModule P) ^ 2 := by
  classical
  let rep := Function.surjInv T.quotient_surjective
  have hrep : ∀ d, T.π (rep d) = d := Function.surjInv_eq T.quotient_surjective
  constructor
  · rw [(centerCoordinates T rep hrep).finrank_eq]
    letI := Fintype.ofFinite D
    simp [Module.finrank_pi, Nat.card_eq_fintype_card]
  · rw [tau_finrank_eq_index T P, P.L.index_comap_of_surjective T.quotient_surjective]
    exact isotropic_square T.pairing T.alternating T.perfect P.L P.maximal

theorem centerCoefficientMap_conjugate (a : H)
    (t : InducedModule P ⊗[ℂ] Multiplicity T P) :
    ∃ u : InducedModule P ⊗[ℂ] Multiplicity T P, ∀ h : H,
      (centerCoefficientMap T P u).val h =
        ((T.pairing (T.π a) (T.π h) : ℂˣ) : ℂ) * (centerCoefficientMap T P t).val h := by
  let u := TensorProduct.map (tau P a⁻¹) (tau P a).dualMap t
  refine ⟨u, ?_⟩
  intro h
  have hu : (centerCoefficientMap T P u).val h =
      (centerCoefficientMap T P t).val (a * h * a⁻¹) := by
    induction t using TensorProduct.induction_on with
    | zero => simp [u]
    | tmul v ℓ =>
      change ℓ (tau P a (tau P h (tau P a⁻¹ v))) = ℓ (tau P (a * h * a⁻¹) v)
      rw [map_mul, map_mul]; rfl
    | add t s ht hs =>
      change (centerCoefficientMap T P (TensorProduct.map _ _ (t + s))).val h = _
      simpa only [map_add, Submodule.coe_add, Pi.add_apply] using congrArg₂ (· + ·) ht hs
  rw [hu]
  have he : a * h * a⁻¹ = ⁅a, h⁆ * h := by
    simp [commutatorElement_def, mul_assoc]
  rw [he, (centerCoefficientMap T P t).property ⟨⁅a, h⁆, T.commutator_mem a h⟩ h]
  change (T.ω ⟨⁅a, h⁆, T.commutator_mem a h⟩ : ℂ) * _ = _
  rw [T.commutator_pairing a h]

theorem centerCoefficientMap_surjective : Function.Surjective (centerCoefficientMap T P) := by
  classical
  letI := Fintype.ofFinite D
  letI := tau_moduleFinite T P
  letI : (tau P).IsIrreducible := tau_irreducible T P
  letI : Nontrivial (tau P).asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ H) (tau P).asModule
  letI : Nontrivial (InducedModule P) :=
    (tau P).asModuleEquiv.toEquiv.symm.nontrivial
  let rep := Function.surjInv T.quotient_surjective
  have hrep : ∀ d, T.π (rep d) = d := Function.surjInv_eq T.quotient_surjective
  let e := centerCoordinates T rep hrep
  let S := (e.toLinearMap.comp (centerCoefficientMap T P)).range
  have hsep : ∀ i j : D, i ≠ j → ∃ m : D → ℂ,
      m i ≠ m j ∧ ∀ f ∈ S, (fun d => m d * f d) ∈ S := by
    intro i j hij
    have hfun : ∃ a : D, T.pairing a i ≠ T.pairing a j := by
      by_contra! he
      apply hij
      apply T.perfect.1
      apply MonoidHom.ext
      intro a
      rw [FinitePolarization.pairing_swap_inv T.pairing T.alternating a i,
        FinitePolarization.pairing_swap_inv T.pairing T.alternating a j, he a]
    obtain ⟨d, hd⟩ := hfun
    obtain ⟨a, ha⟩ := T.quotient_surjective d
    refine ⟨fun i => ((T.pairing d i : ℂˣ) : ℂ), ?_, ?_⟩
    · exact fun h => hd (Subtype.ext (Units.ext h))
    · intro f hf
      obtain ⟨t, rfl⟩ := LinearMap.mem_range.mp hf
      obtain ⟨u, hu⟩ := centerCoefficientMap_conjugate T P a t
      apply LinearMap.mem_range.mpr
      refine ⟨u, ?_⟩
      funext i
      exact (hu (rep i)).trans (by rw [ha, hrep]; rfl)
  have hsingle : ∀ i : D, Pi.single i (1 : ℂ) ∈ S := by
    intro i
    obtain ⟨v, hv⟩ := exists_ne (0 : InducedModule P)
    have hv' : tau P (rep i) v ≠ 0 := by
      intro h
      apply hv
      have hh := congrArg (tau P (rep i)⁻¹) h
      simpa [← Module.End.mul_apply, ← map_mul] using hh
    obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ hv'
    let f := e (centerCoefficientMap T P (v ⊗ₜ[ℂ] ℓ))
    have hf : f ∈ S := LinearMap.mem_range.mpr ⟨v ⊗ₜ[ℂ] ℓ, rfl⟩
    have hfi : f i = 1 := hℓ
    simpa only [hfi] using diagonal_isolation S hsep f hf i
  have hS : S = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro f
    have heq : f = ∑ i : D, Pi.single i (f i) := by
      funext i
      simp [Fintype.sum_pi_single]
    rw [heq]
    apply S.sum_mem
    intro i _
    rw [show Pi.single i (f i) = f i • Pi.single i (1 : ℂ) by
      rw [← Pi.single_smul]; simp]
    exact S.smul_mem _ (hsingle i)
  intro v
  have hv : e v ∈ S := by rw [hS]; trivial
  obtain ⟨t, ht⟩ := LinearMap.mem_range.mp hv
  exact ⟨t, e.injective ht⟩

set_option backward.isDefEq.respectTransparency false in

theorem centerCoefficientMap_bijective : Function.Bijective (centerCoefficientMap T P) := by
  classical
  letI := Fintype.ofFinite D
  let rep := Function.surjInv T.quotient_surjective
  have hrep : ∀ d, T.π (rep d) = d := Function.surjInv_eq T.quotient_surjective
  letI := Module.Finite.of_injective (centerCoordinates T rep hrep).toLinearMap
    (centerCoordinates T rep hrep).injective
  letI := tau_moduleFinite T P
  have hd : Module.finrank ℂ (InducedModule P ⊗[ℂ] Multiplicity T P) =
      Module.finrank ℂ (CenterModule T) := by
    rw [Module.finrank_tensorProduct, Subspace.dual_finrank_eq,
      (center_quotient_dimension T P).1, (center_quotient_dimension T P).2, pow_two]
  have hi : Function.Injective (centerCoefficientMap T P) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (K := ℂ) (V := InducedModule P ⊗[ℂ] Multiplicity T P)
      (V₂ := CenterModule T) (f := centerCoefficientMap T P) hd).mpr
    exact centerCoefficientMap_surjective T P
  exact ⟨hi, centerCoefficientMap_surjective T P⟩

def centerCoefficientEquiv : CenterModule T ≃ₗ[ℂ]
    (InducedModule P ⊗[ℂ] Multiplicity T P) :=
  (LinearEquiv.ofBijective (centerCoefficientMap T P) (centerCoefficientMap_bijective T P)).symm

theorem centerCoefficientEquiv_natural (ε : Sign) (h : H) (v : CenterModule T) :
    centerCoefficientEquiv T P (centerTorus F ζ hζ q T A ε h v) =
      TensorProduct.map
        (match ε with | .plus => tau P h | .minus => weylConjugate P A.weyl h)
        (LinearMap.id : Multiplicity T P →ₗ[ℂ] Multiplicity T P)
        (centerCoefficientEquiv T P v) := by
  apply (centerCoefficientMap_bijective T P).1
  rw [← centerCoefficientMap_natural]
  simp [centerCoefficientEquiv, LinearEquiv.ofBijective_apply]

set_option maxHeartbeats 800000 in

def centerTensorSection (ε : Sign) (z : ℂ) (f : sectionSpace A P ε z)
    (ℓ : Multiplicity T P) : centerSectionSpace F ζ hζ q T A ε z :=
  ⟨fun g => centerCoefficientMap T P (f.val g ⊗ₜ[ℂ] ℓ), by
    constructor
    · intro b g
      change centerCoefficientMap T P (f.val ((b : Cover F ζ hζ q) * g) ⊗ₜ[ℂ] ℓ) = _
      rw [f.property.1]
      have hn := centerCoefficientMap_natural F ζ hζ q T A P ε (A.retract b)
        (f.val g ⊗ₜ[ℂ] ℓ)
      rw [TensorProduct.map_tmul, LinearMap.id_apply] at hn
      cases ε <;>
        change centerCoefficientMap T P ((inducingScalar A z b • _) ⊗ₜ[ℂ] ℓ) =
          inducingScalar A z b • _ <;>
        rw [← TensorProduct.smul_tmul' (R := ℂ) (M := InducedModule P), map_smul]
      all_goals exact congrArg (inducingScalar A z b • ·) hn.symm
    · obtain ⟨U, hU⟩ := f.property.2
      refine ⟨U, ?_⟩
      intro u hu
      funext g
      change centerCoefficientMap T P (f.val (g * u) ⊗ₜ[ℂ] ℓ) =
        centerCoefficientMap T P (f.val g ⊗ₜ[ℂ] ℓ)
      rw [show f.val (g * u) = f.val g from congrFun (hU u hu) g]⟩

def centerSectionTensorMap (ε : Sign) (z : ℂ) :
    sectionSpace A P ε z ⊗[ℂ] Multiplicity T P →ₗ[ℂ]
      centerSectionSpace F ζ hζ q T A ε z :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (centerTensorSection F ζ hζ q T A P ε z)
    (by intro f g ℓ; apply Subtype.ext; funext x
        change centerCoefficientMap T P ((f.val x + g.val x) ⊗ₜ[ℂ] ℓ) = _
        rw [TensorProduct.add_tmul, map_add]; rfl)
    (by intro c f ℓ; apply Subtype.ext; funext x
        change centerCoefficientMap T P ((c • f.val x) ⊗ₜ[ℂ] ℓ) = _
        rw [← TensorProduct.smul_tmul', map_smul]; rfl)
    (by intro f ℓ m; apply Subtype.ext; funext x
        change centerCoefficientMap T P (f.val x ⊗ₜ[ℂ] (ℓ + m)) = _
        rw [TensorProduct.tmul_add, map_add]; rfl)
    (by intro c f ℓ; apply Subtype.ext; funext x
        change centerCoefficientMap T P (f.val x ⊗ₜ[ℂ] (c • ℓ)) = _
        rw [TensorProduct.tmul_smul, map_smul]; rfl))

@[simp] theorem centerSectionTensorMap_tmul (ε : Sign) (z : ℂ)
    (f : sectionSpace A P ε z) (ℓ : Multiplicity T P) (g : Cover F ζ hζ q) :
    (centerSectionTensorMap F ζ hζ q T A P ε z (f ⊗ₜ[ℂ] ℓ)).val g =
      centerCoefficientMap T P (f.val g ⊗ₜ[ℂ] ℓ) := rfl

theorem centerSectionTensorMap_value (ε : Sign) (z : ℂ)
    (t : sectionSpace A P ε z ⊗[ℂ] Multiplicity T P) (g : Cover F ζ hζ q) :
    (centerSectionTensorMap F ζ hζ q T A P ε z t).val g =
      centerCoefficientMap T P (TensorProduct.map (tauEvaluation F ζ hζ q T A P ε z g)
        (LinearMap.id : Multiplicity T P →ₗ[ℂ] Multiplicity T P) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f ℓ => rfl
  | add t u ht hu =>
    change ((centerSectionTensorMap F ζ hζ q T A P ε z) (t + u)).val g = _
    simpa only [map_add, Submodule.coe_add, Pi.add_apply] using congrArg₂ (· + ·) ht hu

theorem centerSectionTensorMap_natural (ε : Sign) (z : ℂ)
    (g : Cover F ζ hζ q) (t : sectionSpace A P ε z ⊗[ℂ] Multiplicity T P) :
    centerPrincipalSeries F ζ hζ q T A ε z g
        (centerSectionTensorMap F ζ hζ q T A P ε z t) =
      centerSectionTensorMap F ζ hζ q T A P ε z
        (TensorProduct.map (principalSeries A P ε z g)
          (LinearMap.id : Multiplicity T P →ₗ[ℂ] Multiplicity T P) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f ℓ => rfl
  | add t u ht hu => simp only [map_add, ht, hu]

 theorem tensorCoordinate_natural {V W M ι : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup M] [Module ℂ M] [DecidableEq ι]
    (b : Module.Basis ι ℂ M) (L : V →ₗ[ℂ] W) (t : V ⊗[ℂ] M) (i : ι) :
    TensorProduct.equivFinsuppOfBasisRight b
      (TensorProduct.map L (LinearMap.id : M →ₗ[ℂ] M) t) i =
      L (TensorProduct.equivFinsuppOfBasisRight b t i) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v m => simp [TensorProduct.equivFinsuppOfBasisRight_apply_tmul]
  | add t u ht hu => simp [ht, hu]

theorem centerSectionTensorMap_injective (ε : Sign) (z : ℂ) :
    Function.Injective (centerSectionTensorMap F ζ hζ q T A P ε z) := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ (Multiplicity T P)
  intro t u htu
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  apply Finsupp.ext
  intro i
  apply Subtype.ext
  funext g
  have he := congrArg (fun f : centerSectionSpace F ζ hζ q T A ε z => f.val g) htu
  rw [centerSectionTensorMap_value, centerSectionTensorMap_value] at he
  have hv := (centerCoefficientMap_bijective T P).1 he
  have hh := congrArg (fun t : InducedModule P ⊗[ℂ] Multiplicity T P =>
    TensorProduct.equivFinsuppOfBasisRight b t i) hv
  rw [tensorCoordinate_natural (V := sectionSpace A P ε z) (W := InducedModule P) b (tauEvaluation F ζ hζ q T A P ε z g) t i,
    tensorCoordinate_natural (V := sectionSpace A P ε z) (W := InducedModule P) b (tauEvaluation F ζ hζ q T A P ε z g) u i] at hh
  exact hh

 def centerMultiplicityCoordinate (ε : Sign) (z : ℂ) {ι : Type*}
    [DecidableEq ι] (b : Module.Basis ι ℂ (Multiplicity T P)) (i : ι)
    (f : centerSectionSpace F ζ hζ q T A ε z) : sectionSpace A P ε z :=
  ⟨fun g => TensorProduct.equivFinsuppOfBasisRight b (centerCoefficientEquiv T P (f.val g)) i, by
    constructor
    · intro a g
      change TensorProduct.equivFinsuppOfBasisRight b
        (centerCoefficientEquiv T P (f.val ((a : Cover F ζ hζ q) * g))) i = _
      rw [f.property.1]
      change TensorProduct.equivFinsuppOfBasisRight b
        (centerCoefficientEquiv T P (inducingScalar A z a •
          centerTorus F ζ hζ q T A ε (A.retract a) (f.val g))) i = _
      rw [map_smul, centerCoefficientEquiv_natural]
      simp only [map_smul, Finsupp.smul_apply]
      rw [tensorCoordinate_natural (V := InducedModule P) (W := InducedModule P)]
      cases ε <;> rfl
    · obtain ⟨U, hU⟩ := f.property.2
      refine ⟨U, ?_⟩
      intro u hu
      funext g
      change TensorProduct.equivFinsuppOfBasisRight b (centerCoefficientEquiv T P (f.val (g * u))) i = _
      rw [show f.val (g * u) = f.val g from congrFun (hU u hu) g]⟩

theorem centerSectionTensorMap_surjective (ε : Sign) (z : ℂ) :
    Function.Surjective (centerSectionTensorMap F ζ hζ q T A P ε z) := by
  classical
  letI := tau_moduleFinite T P
  let b := Module.Basis.ofVectorSpace ℂ (Multiplicity T P)
  letI := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex ℂ (Multiplicity T P))
  intro f
  let t := ∑ i, centerMultiplicityCoordinate F ζ hζ q T A P ε z b i f ⊗ₜ[ℂ] b i
  refine ⟨t, ?_⟩
  apply Subtype.ext
  funext g
  rw [centerSectionTensorMap_value]
  have ht : TensorProduct.map (tauEvaluation F ζ hζ q T A P ε z g)
      (LinearMap.id : Multiplicity T P →ₗ[ℂ] Multiplicity T P) t =
      centerCoefficientEquiv T P (f.val g) := by
    change TensorProduct.map _ _ (∑ i, _) = _
    rw [map_sum]
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]
    change (∑ i, TensorProduct.equivFinsuppOfBasisRight b
      (centerCoefficientEquiv T P (f.val g)) i ⊗ₜ[ℂ] b i) = _
    let e := TensorProduct.equivFinsuppOfBasisRight (M := InducedModule P) b
    have he := e.symm_apply_apply (centerCoefficientEquiv T P (f.val g))
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply] at he
    simpa [Finsupp.sum_fintype] using he
  rw [ht]
  exact (LinearEquiv.ofBijective (centerCoefficientMap T P)
    (centerCoefficientMap_bijective T P)).apply_symm_apply (f.val g)

def centerFiberEquiv (ε : Sign) (z : ℂ) :
    centerSectionSpace F ζ hζ q T A ε z ≃ₗ[ℂ]
      (sectionSpace A P ε z ⊗[ℂ] Multiplicity T P) :=
  (LinearEquiv.ofBijective (centerSectionTensorMap F ζ hζ q T A P ε z)
    ⟨centerSectionTensorMap_injective F ζ hζ q T A P ε z,
      centerSectionTensorMap_surjective F ζ hζ q T A P ε z⟩).symm

theorem centerFiberEquiv_value (ε : Sign) (z : ℂ)
    (f : centerSectionSpace F ζ hζ q T A ε z) (g : Cover F ζ hζ q) :
    centerCoefficientEquiv T P (f.val g) =
      TensorProduct.map (tauEvaluation F ζ hζ q T A P ε z g)
        (LinearMap.id : Multiplicity T P →ₗ[ℂ] Multiplicity T P)
        (centerFiberEquiv F ζ hζ q T A P ε z f) := by
  apply (centerCoefficientMap_bijective T P).1
  rw [← centerSectionTensorMap_value]
  change centerCoefficientMap T P (centerCoefficientEquiv T P (f.val g)) =
    (centerSectionTensorMap F ζ hζ q T A P ε z (centerFiberEquiv F ζ hζ q T A P ε z f)).val g
  have hc : centerCoefficientMap T P (centerCoefficientEquiv T P (f.val g)) = f.val g :=
    (LinearEquiv.ofBijective (centerCoefficientMap T P) (centerCoefficientMap_bijective T P)).apply_symm_apply _
  rw [hc]
  exact congrArg (fun s : centerSectionSpace F ζ hζ q T A ε z => s.val g)
    ((LinearEquiv.ofBijective (centerSectionTensorMap F ζ hζ q T A P ε z)
      ⟨centerSectionTensorMap_injective F ζ hζ q T A P ε z,
        centerSectionTensorMap_surjective F ζ hζ q T A P ε z⟩).apply_symm_apply f).symm

theorem centerFiberEquiv_natural (ε : Sign) (z : ℂ) (g : Cover F ζ hζ q)
    (f : centerSectionSpace F ζ hζ q T A ε z) :
    centerFiberEquiv F ζ hζ q T A P ε z (centerPrincipalSeries F ζ hζ q T A ε z g f) =
      TensorProduct.map (principalSeries A P ε z g)
        (LinearMap.id : Multiplicity T P →ₗ[ℂ] Multiplicity T P)
        (centerFiberEquiv F ζ hζ q T A P ε z f) := by
  apply centerSectionTensorMap_injective F ζ hζ q T A P ε z
  rw [← centerSectionTensorMap_natural]
  let e := LinearEquiv.ofBijective (centerSectionTensorMap F ζ hζ q T A P ε z)
    ⟨centerSectionTensorMap_injective F ζ hζ q T A P ε z,
      centerSectionTensorMap_surjective F ζ hζ q T A P ε z⟩
  change e (e.symm (centerPrincipalSeries F ζ hζ q T A ε z g f)) =
    centerPrincipalSeries F ζ hζ q T A ε z g (e (e.symm f))
  rw [e.apply_symm_apply, e.apply_symm_apply]

theorem tauDual_finite_coordinates [Fintype D] (ℓ : Multiplicity T P) :
    ∃ (rep : D → H) (c : D → ℂ), ∀ v : InducedModule P,
      ℓ v = ∑ d : D, c d * v.val (rep d) := by
  classical
  let rep := Function.surjInv T.quotient_surjective
  have hrep : ∀ d, T.π (rep d) = d := Function.surjInv_eq T.quotient_surjective
  let ev : InducedModule P →ₗ[ℂ] (D → ℂ) :=
    { toFun := fun v d => v.val (rep d)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hev : Function.Injective ev := by
    intro v w hvw
    apply Subtype.ext
    funext h
    let a : P.L.comap T.π := ⟨h * (rep (T.π h))⁻¹, by
      change T.π (h * (rep (T.π h))⁻¹) ∈ P.L
      simp [hrep]⟩
    have ha : (a : H) * rep (T.π h) = h := by dsimp [a]; simp
    rw [← ha, v.property a, w.property a]
    exact congrArg ((P.ωL a : ℂ) * ·) (congrFun hvw (T.π h))
  let e := LinearEquiv.ofInjective ev hev
  obtain ⟨L, hL⟩ := (ℓ.comp e.symm.toLinearMap).exists_extend
  refine ⟨rep, fun d => L (Pi.single d 1), ?_⟩
  intro v
  have hv : (ev v : D → ℂ) = ∑ d : D, ev v d • Pi.single d (1 : ℂ) := by
    funext d
    simp [← Pi.single_smul, Fintype.sum_pi_single]
  have he : L (ev v) = ℓ v := by
    have hh := LinearMap.congr_fun hL (e v)
    simpa [e] using hh
  rw [← he, hv, map_sum]
  simp only [map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro d _
  exact mul_comm _ _

theorem tauStandard_integral_dual (I : IwasawaData A) (μ : Measure (LocalField F q))
    (Jτ : TauStandardFamily F ζ hζ q T A P I μ) (ε : Sign) (z : ℂ)
    (hz : convergenceHalfPlane ε z)
    (f : sectionSpace A P (sourceSign ε) (sourceParameter ε z))
    (g : Cover F ζ hζ q) (ℓ : Multiplicity T P) :
    Integrable (fun x : LocalField F q =>
      ℓ (f.val (kernelW (LocalField F q) A ε * nLift F ζ hζ q x * g))) μ ∧
    ℓ ((Jτ.op ε z f).val g) = ∫ x : LocalField F q,
      ℓ (f.val (kernelW (LocalField F q) A ε * nLift F ζ hζ q x * g)) ∂μ := by
  classical
  letI := Fintype.ofFinite D
  obtain ⟨rep, c, hc⟩ := tauDual_finite_coordinates T P ℓ
  have hi (d : D) : Integrable (fun x : LocalField F q => c d *
      (f.val (kernelW (LocalField F q) A ε * nLift F ζ hζ q x * g)).val (rep d)) μ :=
    (Jτ.integral_eq ε z hz f g (rep d)).1.const_mul (c d)
  constructor
  · simp_rw [hc]
    exact integrable_finsetSum _ (fun d _ => hi d)
  · rw [hc]
    simp_rw [hc]
    rw [integral_finsetSum _ (fun d _ => hi d)]
    apply Finset.sum_congr rfl
    intro d _
    rw [integral_const_mul, (Jτ.integral_eq ε z hz f g (rep d)).2]

def centerTransportedOperator (I : IwasawaData A) (μ : Measure (LocalField F q))
    (Jτ : TauStandardFamily F ζ hζ q T A P I μ) (ε : Sign) (z : ℂ) :
    centerSectionSpace F ζ hζ q T A (sourceSign ε) (sourceParameter ε z) →ₗ[ℂ]
      centerSectionSpace F ζ hζ q T A (targetSign ε) (targetParameter ε z) :=
  (centerSectionTensorMap F ζ hζ q T A P (targetSign ε) (targetParameter ε z)).comp
    ((TensorProduct.map (Jτ.op ε z)
      (LinearMap.id : Multiplicity T P →ₗ[ℂ] Multiplicity T P)).comp
        (centerFiberEquiv F ζ hζ q T A P (sourceSign ε) (sourceParameter ε z)).toLinearMap)

theorem centerTransportedOperator_integral (I : IwasawaData A) (μ : Measure (LocalField F q))
    (Jτ : TauStandardFamily F ζ hζ q T A P I μ) (ε : Sign) (z : ℂ)
    (hz : convergenceHalfPlane ε z)
    (f : centerSectionSpace F ζ hζ q T A (sourceSign ε) (sourceParameter ε z))
    (g : Cover F ζ hζ q) (h : H) :
    Integrable (fun x : LocalField F q =>
      (f.val (kernelW (LocalField F q) A ε * nLift F ζ hζ q x * g)).val h) μ ∧
    ((centerTransportedOperator F ζ hζ q T A P I μ Jτ ε z f).val g).val h =
      centerIntegralCoordinate F ζ hζ q T A μ ε z f g h := by
  obtain ⟨t, rfl⟩ := centerSectionTensorMap_surjective F ζ hζ q T A P
    (sourceSign ε) (sourceParameter ε z) f
  have he : centerFiberEquiv F ζ hζ q T A P (sourceSign ε) (sourceParameter ε z)
      (centerSectionTensorMap F ζ hζ q T A P (sourceSign ε) (sourceParameter ε z) t) = t :=
    (LinearEquiv.ofBijective (centerSectionTensorMap F ζ hζ q T A P (sourceSign ε) (sourceParameter ε z))
      ⟨centerSectionTensorMap_injective F ζ hζ q T A P _ _,
        centerSectionTensorMap_surjective F ζ hζ q T A P _ _⟩).symm_apply_apply t
  simp only [centerTransportedOperator, LinearMap.comp_apply, LinearEquiv.coe_coe, he]
  clear he
  induction t using TensorProduct.induction_on with
  | zero => simp [centerIntegralCoordinate]
  | tmul f ℓ =>
    let L : Multiplicity T P := ℓ.comp (tau P h)
    simpa only [TensorProduct.map_tmul, LinearMap.id_apply, centerSectionTensorMap_tmul,
      centerCoefficientMap_tmul, centerIntegralCoordinate, L, LinearMap.comp_apply]
      using tauStandard_integral_dual F ζ hζ q T A P I μ Jτ ε z hz f g L
  | add t u ht hu =>
    constructor
    · simpa only [map_add, Submodule.coe_add, Pi.add_apply, Pi.add_apply] using
        (show Integrable (fun x : LocalField F q =>
          ((centerSectionTensorMap F ζ hζ q T A P (sourceSign ε) (sourceParameter ε z) t).val
            (kernelW (LocalField F q) A ε * nLift F ζ hζ q x * g)).val h +
          ((centerSectionTensorMap F ζ hζ q T A P (sourceSign ε) (sourceParameter ε z) u).val
            (kernelW (LocalField F q) A ε * nLift F ζ hζ q x * g)).val h) μ from ht.1.add hu.1)
    · simp only [map_add, Submodule.coe_add, Pi.add_apply]
      rw [ht.2, hu.2]
      unfold centerIntegralCoordinate
      simp only [map_add, Submodule.coe_add, Pi.add_apply]
      exact (integral_add ht.1 hu.1).symm

theorem centerTransportedOperator_intertwining (I : IwasawaData A) (μ : Measure (LocalField F q))
    (Jτ : TauStandardFamily F ζ hζ q T A P I μ) (ε : Sign) (z : ℂ)
    (hz : denominator (LocalField F q) ε z ≠ 0) (g : Cover F ζ hζ q)
    (f : centerSectionSpace F ζ hζ q T A (sourceSign ε) (sourceParameter ε z)) :
    centerTransportedOperator F ζ hζ q T A P I μ Jτ ε z
      (centerPrincipalSeries F ζ hζ q T A (sourceSign ε) (sourceParameter ε z) g f) =
    centerPrincipalSeries F ζ hζ q T A (targetSign ε) (targetParameter ε z) g
      (centerTransportedOperator F ζ hζ q T A P I μ Jτ ε z f) := by
  simp only [centerTransportedOperator, LinearMap.comp_apply, LinearEquiv.coe_coe,
    centerFiberEquiv_natural]
  rw [centerSectionTensorMap_natural]
  congr 1
  generalize centerFiberEquiv F ζ hζ q T A P (sourceSign ε) (sourceParameter ε z) f = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v m =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]
    rw [Jτ.intertwining ε z hz g v]
  | add t u ht hu => simp only [map_add, ht, hu]

open ValuativeRel

private theorem center_laurent_zero (p : LaurentPolynomial ℂ)
    (U : Set ℂˣ) (hU : U.Infinite)
    (hp : ∀ u ∈ U, LaurentPolynomial.eval₂ (RingHom.id ℂ) u p = 0) : p = 0 := by
  obtain ⟨n, f, hf⟩ := LaurentPolynomial.exists_T_pow p
  have hroots : {x : ℂ | f.eval x = (0 : Polynomial ℂ).eval x}.Infinite := by
    apply (hU.image (f := fun u : ℂˣ => (u : ℂ)) Units.val_injective.injOn).mono
    rintro x ⟨u, hu, rfl⟩
    have he := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) u) hf
    simp only [map_mul, LaurentPolynomial.eval₂_toLaurent, Polynomial.eval₂_id,
      hp u hu, zero_mul, Polynomial.eval_zero] at he ⊢
    exact he
  have hz := Polynomial.eq_of_infinite_eval_eq f 0 hroots
  rw [hz, map_zero] at hf
  exact (IsUnit.mul_left_inj (LaurentPolynomial.isUnit_T (R := ℂ) (n : ℤ))).mp (by simpa using hf.symm)

 def center_scalarLaurent {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (p : ℤ →₀ V) (l : V →ₗ[ℂ] ℂ) : LaurentPolynomial ℂ :=
  p.sum (fun n v => LaurentPolynomial.C (l v) * LaurentPolynomial.T n)

private theorem center_scalarLaurent_coeff {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (p : ℤ →₀ V) (l : V →ₗ[ℂ] ℂ) (n : ℤ) :
    (center_scalarLaurent p l).coeff n = l (p n) := by
  classical
  simp only [center_scalarLaurent, ← LaurentPolynomial.single_eq_C_mul_T,
    Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single]
  rw [Finset.sum_eq_single n]
  · simp
  · intro b hb hbn
    simp [hbn]
  · intro hn
    simp [Finsupp.notMem_support_iff.mp hn]

private theorem center_scalarLaurent_eval {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (p : ℤ →₀ V) (l : V →ₗ[ℂ] ℂ) (u : ℂˣ) :
    LaurentPolynomial.eval₂ (RingHom.id ℂ) u (center_scalarLaurent p l) =
      l (p.sum (fun n v => (u : ℂ) ^ n • v)) := by
  classical
  simp only [center_scalarLaurent, Finsupp.sum, map_sum,
    LaurentPolynomial.eval₂_C_mul_T, RingHom.id_apply, Units.val_zpow_eq_zpow_val,
    map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro n hn
  exact mul_comm _ _
private theorem center_evaluation_norm (ε : Sign) (x : ℝ) :
    ‖(evaluationUnit (LocalField F q) ε (x : ℂ) : ℂ)‖ =
      Real.exp ((if ε = .plus then -x else x) * Real.log (residueCardinality (LocalField F q) : ℝ)) := by
  cases ε with
  | plus =>
    change ‖KPRankOneRootParameter.r (LocalField F q) (x : ℂ)‖ = _
    simp only [KPRankOneRootParameter.r, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero,
      evaluationUnit, if_true]
  | minus =>
    change ‖(KPRankOneRootParameter.r (LocalField F q) (x : ℂ))⁻¹‖ = _
    simp only [KPRankOneRootParameter.r, norm_inv, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero,
      ← Real.exp_neg, neg_mul, neg_neg, reduceCtorEq, if_false]

private theorem center_evaluation_infinite (ε : Sign) :
    {u : ℂˣ | ∃ s : ℂ, convergenceHalfPlane ε s ∧ evaluationUnit (LocalField F q) ε s = u}.Infinite := by
  let a : ℕ → ℝ := fun n => if ε = .plus then (n : ℝ) else -(n : ℝ) - 1
  have ha : Function.Injective a := by
    intro m n h
    dsimp [a] at h
    cases ε <;> simp only [if_true, if_false, reduceCtorEq] at h
    · exact_mod_cast h
    · have : (m : ℝ) = (n : ℝ) := by linarith
      exact_mod_cast this
  have hl : Real.log (residueCardinality (LocalField F q) : ℝ) ≠ 0 := by
    apply ne_of_gt
    apply Real.log_pos
    exact_mod_cast Finite.one_lt_card (α := IsLocalRing.ResidueField (valuation (LocalField F q)).integer)
  have hinj : Function.Injective (fun n => evaluationUnit (LocalField F q) ε (a n : ℂ)) := by
    intro m n h
    apply ha
    have he := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) h
    rw [center_evaluation_norm, center_evaluation_norm] at he
    have he := Real.exp_injective he
    have he' := (mul_left_inj' hl).mp he
    cases ε <;> simpa using he'
  apply (Set.infinite_range_of_injective hinj).mono
  rintro u ⟨n, rfl⟩
  refine ⟨(a n : ℂ), ?_, rfl⟩
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  cases ε <;> simp only [a, convergenceHalfPlane, if_true, if_false,
    reduceCtorEq, Complex.ofReal_re] <;> linarith

theorem center_level_numerator_unique (I : IwasawaData A)
    (J : CompactOpenLevel (Cover F ζ hζ q)) (μ : Measure (LocalField F q)) (ε : Sign)
    (p p' : CenterLevelLaurentOperator F ζ hζ q T A I J ε)
    (hp : IsCenterLevelNumerator F ζ hζ q T A I J μ ε p)
    (hp' : IsCenterLevelNumerator F ζ hζ q T A I J μ ε p') : p = p' := by
  apply Finsupp.ext
  intro n
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  apply Subtype.ext
  funext k
  apply Subtype.ext
  funext h
  let l : (centerCompactLevel F ζ hζ q T A I (sourceSign ε) J →ₗ[ℂ]
      centerCompactLevel F ζ hζ q T A I (targetSign ε) J) →ₗ[ℂ] ℂ :=
    { toFun := fun M => ((M φ : centerCompactPicture F ζ hζ q T A I (targetSign ε)).val k).val h
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hz : center_scalarLaurent p l - center_scalarLaurent p' l = 0 := by
    apply center_laurent_zero _ _ (center_evaluation_infinite F q ε)
    rintro u ⟨z, hz, rfl⟩
    rw [map_sub, center_scalarLaurent_eval, center_scalarLaurent_eval, sub_eq_zero]
    change ((centerEvaluate F ζ hζ q T A I J ε p (evaluationUnit (LocalField F q) ε z) φ :
      centerCompactPicture F ζ hζ q T A I (targetSign ε)).val k).val h =
        ((centerEvaluate F ζ hζ q T A I J ε p' (evaluationUnit (LocalField F q) ε z) φ :
          centerCompactPicture F ζ hζ q T A I (targetSign ε)).val k).val h
    rw [hp z hz φ k h, hp' z hz φ k h]
  have he := congrArg (fun p : LaurentPolynomial ℂ => p.coeff n) (sub_eq_zero.mp hz)
  rw [center_scalarLaurent_coeff, center_scalarLaurent_coeff] at he
  exact he

theorem center_level_numerator_compatible (I : IwasawaData A)
    (J J' : CompactOpenLevel (Cover F ζ hζ q)) (μ : Measure (LocalField F q)) (ε : Sign)
    (p : CenterLevelLaurentOperator F ζ hζ q T A I J ε)
    (p' : CenterLevelLaurentOperator F ζ hζ q T A I J' ε)
    (hp : IsCenterLevelNumerator F ζ hζ q T A I J μ ε p)
    (hp' : IsCenterLevelNumerator F ζ hζ q T A I J' μ ε p')
    (φ : centerCompactLevel F ζ hζ q T A I (sourceSign ε) J)
    (φ' : centerCompactLevel F ζ hζ q T A I (sourceSign ε) J')
    (hφ : (φ : centerCompactPicture F ζ hζ q T A I (sourceSign ε)) =
      (φ' : centerCompactPicture F ζ hζ q T A I (sourceSign ε))) (n : ℤ) :
    ((p n) φ : centerCompactPicture F ζ hζ q T A I (targetSign ε)) =
      ((p' n) φ' : centerCompactPicture F ζ hζ q T A I (targetSign ε)) := by
  apply Subtype.ext
  funext k
  apply Subtype.ext
  funext h
  let l : (centerCompactLevel F ζ hζ q T A I (sourceSign ε) J →ₗ[ℂ]
      centerCompactLevel F ζ hζ q T A I (targetSign ε) J) →ₗ[ℂ] ℂ :=
    { toFun := fun M => ((M φ : centerCompactPicture F ζ hζ q T A I (targetSign ε)).val k).val h
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let l' : (centerCompactLevel F ζ hζ q T A I (sourceSign ε) J' →ₗ[ℂ]
      centerCompactLevel F ζ hζ q T A I (targetSign ε) J') →ₗ[ℂ] ℂ :=
    { toFun := fun M => ((M φ' : centerCompactPicture F ζ hζ q T A I (targetSign ε)).val k).val h
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hz : center_scalarLaurent p l - center_scalarLaurent p' l' = 0 := by
    apply center_laurent_zero _ _ (center_evaluation_infinite F q ε)
    rintro u ⟨z, hz, rfl⟩
    rw [map_sub, center_scalarLaurent_eval, center_scalarLaurent_eval, sub_eq_zero]
    change ((centerEvaluate F ζ hζ q T A I J ε p (evaluationUnit (LocalField F q) ε z) φ :
      centerCompactPicture F ζ hζ q T A I (targetSign ε)).val k).val h =
        ((centerEvaluate F ζ hζ q T A I J' ε p' (evaluationUnit (LocalField F q) ε z) φ' :
          centerCompactPicture F ζ hζ q T A I (targetSign ε)).val k).val h
    rw [hp z hz φ k h, hp' z hz φ' k h, hφ]
  have he := congrArg (fun p : LaurentPolynomial ℂ => p.coeff n) (sub_eq_zero.mp hz)
  rw [center_scalarLaurent_coeff, center_scalarLaurent_coeff] at he
  exact he

set_option maxHeartbeats 800000 in

theorem centerContinuedLevel_compatible (I : IwasawaData A)
    (J J' : CompactOpenLevel (Cover F ζ hζ q)) (μ : Measure (LocalField F q)) (ε : Sign)
    (p : CenterLevelLaurentOperator F ζ hζ q T A I J ε)
    (p' : CenterLevelLaurentOperator F ζ hζ q T A I J' ε)
    (hp : IsCenterLevelNumerator F ζ hζ q T A I J μ ε p)
    (hp' : IsCenterLevelNumerator F ζ hζ q T A I J' μ ε p')
    (φ : centerCompactLevel F ζ hζ q T A I (sourceSign ε) J)
    (φ' : centerCompactLevel F ζ hζ q T A I (sourceSign ε) J')
    (hφ : (φ : centerCompactPicture F ζ hζ q T A I (sourceSign ε)) =
      (φ' : centerCompactPicture F ζ hζ q T A I (sourceSign ε))) (z : ℂ) :
    (centerContinuedLevel F ζ hζ q T A I J ε p z φ :
      centerCompactPicture F ζ hζ q T A I (targetSign ε)) =
    (centerContinuedLevel F ζ hζ q T A I J' ε p' z φ' :
      centerCompactPicture F ζ hζ q T A I (targetSign ε)) := by
  apply Subtype.ext
  funext k
  apply Subtype.ext
  funext h
  have he : center_scalarLaurent p
      ({ toFun := fun M => ((M φ : centerCompactPicture F ζ hζ q T A I (targetSign ε)).val k).val h
         map_add' := by intros; rfl
         map_smul' := by intros; rfl } : _ →ₗ[ℂ] ℂ) =
      center_scalarLaurent p'
      ({ toFun := fun M => ((M φ' : centerCompactPicture F ζ hζ q T A I (targetSign ε)).val k).val h
         map_add' := by intros; rfl
         map_smul' := by intros; rfl } : _ →ₗ[ℂ] ℂ) := by
    apply LaurentPolynomial.ext
    intro n
    rw [center_scalarLaurent_coeff, center_scalarLaurent_coeff]
    exact congrArg (fun ψ : centerCompactPicture F ζ hζ q T A I (targetSign ε) => (ψ.val k).val h)
      (center_level_numerator_compatible F ζ hζ q T A I J J' μ ε p p' hp hp' φ φ' hφ n)
  have hv := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ)
    (evaluationUnit (LocalField F q) ε z)) he
  rw [center_scalarLaurent_eval, center_scalarLaurent_eval] at hv
  change (denominator (LocalField F q) ε z)⁻¹ * _ =
    (denominator (LocalField F q) ε z)⁻¹ * _
  exact congrArg ((denominator (LocalField F q) ε z)⁻¹ * ·) hv

section CompactCoefficientLevels
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 80000

def centerCompactTensorMap (I : IwasawaData A) (ε : Sign) :
    compactPicture A P I ε ⊗[ℂ] Multiplicity T P →ₗ[ℂ]
      centerCompactPicture F ζ hζ q T A I ε :=
  (centerCompactTrivialization F ζ hζ q T A I ε 0).symm.toLinearMap.comp
    ((centerSectionTensorMap F ζ hζ q T A P ε 0).comp
      (TensorProduct.map (compactTrivialization A P I ε 0).toLinearMap
        (LinearMap.id : Multiplicity T P →ₗ[ℂ] Multiplicity T P)))

theorem centerCompactTensorMap_value (I : IwasawaData A) (ε : Sign)
    (t : compactPicture A P I ε ⊗[ℂ] Multiplicity T P)
    (k : I.compact.toOpenSubgroup) :
    (centerCompactTensorMap F ζ hζ q T A P I ε t).val k =
      centerCoefficientMap T P (TensorProduct.map
        ({ toFun := fun φ : compactPicture A P I ε => φ.val k
           map_add' := by intros; rfl
           map_smul' := by intros; rfl } : compactPicture A P I ε →ₗ[ℂ] InducedModule P)
        (LinearMap.id : Multiplicity T P →ₗ[ℂ] Multiplicity T P) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul φ ℓ =>
    change centerCoefficientMap T P
      (((compactTrivialization A P I ε 0 φ).val (k : Cover F ζ hζ q)) ⊗ₜ[ℂ] ℓ) = _
    have he := congrArg (fun ψ : compactPicture A P I ε => ψ.val k)
      ((compactTrivialization A P I ε 0).symm_apply_apply φ)
    exact congrArg (fun v => centerCoefficientMap T P (v ⊗ₜ[ℂ] ℓ)) he
  | add t u ht hu => simpa only [map_add, Submodule.coe_add, Pi.add_apply] using congrArg₂ (· + ·) ht hu

theorem centerCompactTensorMap_extend (I : IwasawaData A) (ε : Sign) (z : ℂ)
    (t : compactPicture A P I ε ⊗[ℂ] Multiplicity T P) :
    centerCompactTrivialization F ζ hζ q T A I ε z
      (centerCompactTensorMap F ζ hζ q T A P I ε t) =
    centerSectionTensorMap F ζ hζ q T A P ε z
      (TensorProduct.map (compactTrivialization A P I ε z).toLinearMap
        (LinearMap.id : Multiplicity T P →ₗ[ℂ] Multiplicity T P) t) := by
  apply (centerCompactTrivialization F ζ hζ q T A I ε z).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  funext k
  rw [centerCompactTensorMap_value]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul φ ℓ =>
    change centerCoefficientMap T P (φ.val k ⊗ₜ[ℂ] ℓ) =
      centerCoefficientMap T P (((compactTrivialization A P I ε z φ).val
        (k : Cover F ζ hζ q)) ⊗ₜ[ℂ] ℓ)
    have he := congrArg (fun ψ : compactPicture A P I ε => ψ.val k)
      ((compactTrivialization A P I ε z).symm_apply_apply φ)
    exact congrArg (fun v => centerCoefficientMap T P (v ⊗ₜ[ℂ] ℓ)) he.symm
  | add t u ht hu => simpa only [map_add, Submodule.coe_add, Pi.add_apply] using congrArg₂ (· + ·) ht hu

theorem centerCompactTensorMap_bijective (I : IwasawaData A) (ε : Sign) :
    Function.Bijective (centerCompactTensorMap F ζ hζ q T A P I ε) := by
  let e := TensorProduct.congr (compactTrivialization A P I ε 0)
    (LinearEquiv.refl ℂ (Multiplicity T P))
  have he : Function.Bijective
      (TensorProduct.map (compactTrivialization A P I ε 0).toLinearMap
        (LinearMap.id : Multiplicity T P →ₗ[ℂ] Multiplicity T P)) := e.bijective
  exact (centerCompactTrivialization F ζ hζ q T A I ε 0).symm.bijective.comp
    ((show Function.Bijective (centerSectionTensorMap F ζ hζ q T A P ε 0) from
      ⟨centerSectionTensorMap_injective F ζ hζ q T A P ε 0,
       centerSectionTensorMap_surjective F ζ hζ q T A P ε 0⟩).comp he)

def centerLevelTensorMap (I : IwasawaData A) (ε : Sign)
    (J : CompactOpenLevel (Cover F ζ hζ q)) :
    compactLevel A P I ε J ⊗[ℂ] Multiplicity T P →ₗ[ℂ]
      centerCompactLevel F ζ hζ q T A I ε J :=
  LinearMap.codRestrict (centerCompactLevel F ζ hζ q T A I ε J)
    ((centerCompactTensorMap F ζ hζ q T A P I ε).comp
      (TensorProduct.map (compactLevel A P I ε J).subtype
        (LinearMap.id : Multiplicity T P →ₗ[ℂ] Multiplicity T P))) (by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact (centerCompactLevel F ζ hζ q T A I ε J).zero_mem
    | tmul φ ℓ =>
      intro j k k' he
      simp only [LinearMap.comp_apply]
      rw [centerCompactTensorMap_value, centerCompactTensorMap_value]
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, Submodule.subtype_apply]
      exact congrArg (fun v => centerCoefficientMap T P (v ⊗ₜ[ℂ] ℓ)) (φ.property j k k' he)
    | add t u ht hu =>
      simp only [map_add]
      exact (centerCompactLevel F ζ hζ q T A I ε J).add_mem ht hu)

private theorem centerLevelTensorMap_injective (I : IwasawaData A) (ε : Sign)
    (J : CompactOpenLevel (Cover F ζ hζ q)) :
    Function.Injective (centerLevelTensorMap F ζ hζ q T A P I ε J) := by
  intro t u he
  have hh := congrArg (fun φ : centerCompactLevel F ζ hζ q T A I ε J => φ.val) he
  have hv := (centerCompactTensorMap_bijective F ζ hζ q T A P I ε).1 hh
  classical
  let b := Module.Basis.ofVectorSpace ℂ (Multiplicity T P)
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  apply Finsupp.ext
  intro i
  apply Subtype.ext
  have hc (t : compactLevel A P I ε J ⊗[ℂ] Multiplicity T P) :
      TensorProduct.equivFinsuppOfBasisRight b
        (TensorProduct.map (compactLevel A P I ε J).subtype
          (LinearMap.id : Multiplicity T P →ₗ[ℂ] Multiplicity T P) t) i =
      (TensorProduct.equivFinsuppOfBasisRight b t i).val := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul φ ℓ => simp [TensorProduct.equivFinsuppOfBasisRight_apply_tmul]
    | add t u ht hu => simp [ht, hu]
  exact (hc t).symm.trans ((congrArg (fun x => TensorProduct.equivFinsuppOfBasisRight b x i) hv).trans (hc u))

 def centerCompactMultiplicityCoordinate (I : IwasawaData A) (ε : Sign)
    {ι : Type*} [DecidableEq ι] (b : Module.Basis ι ℂ (Multiplicity T P)) (i : ι)
    (φ : centerCompactPicture F ζ hζ q T A I ε) : compactPicture A P I ε :=
  (compactTrivialization A P I ε 0).symm
    (TensorProduct.equivFinsuppOfBasisRight b
      (centerFiberEquiv F ζ hζ q T A P ε 0
        (centerCompactTrivialization F ζ hζ q T A I ε 0 φ)) i)

private theorem compactCoordinate_value (I : IwasawaData A) (ε : Sign)
    {ι : Type*} [DecidableEq ι] (b : Module.Basis ι ℂ (Multiplicity T P)) (i : ι)
    (φ : centerCompactPicture F ζ hζ q T A I ε) (k : I.compact.toOpenSubgroup) :
    (centerCompactMultiplicityCoordinate F ζ hζ q T A P I ε b i φ).val k =
      TensorProduct.equivFinsuppOfBasisRight b (centerCoefficientEquiv T P (φ.val k)) i := by
  have hc : (centerCompactTrivialization F ζ hζ q T A I ε 0 φ).val (k : Cover F ζ hζ q) = φ.val k :=
    congrArg (fun ψ : centerCompactPicture F ζ hζ q T A I ε => ψ.val k)
      ((centerCompactTrivialization F ζ hζ q T A I ε 0).symm_apply_apply φ)
  rw [← hc, centerFiberEquiv_value]
  unfold centerCompactMultiplicityCoordinate
  generalize centerFiberEquiv F ζ hζ q T A P ε 0
    (centerCompactTrivialization F ζ hζ q T A I ε 0 φ) = t
  change ((TensorProduct.equivFinsuppOfBasisRight b t i).val (k : Cover F ζ hζ q)) = _
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f ℓ => simp [TensorProduct.equivFinsuppOfBasisRight_apply_tmul, tauEvaluation]
  | add t u ht hu => simp [ht, hu]

theorem centerLevelTensorMap_bijective (I : IwasawaData A) (ε : Sign)
    (J : CompactOpenLevel (Cover F ζ hζ q)) :
    Function.Bijective (centerLevelTensorMap F ζ hζ q T A P I ε J) := by
  refine ⟨centerLevelTensorMap_injective F ζ hζ q T A P I ε J, ?_⟩
  classical
  letI := tau_moduleFinite T P
  let b := Module.Basis.ofVectorSpace ℂ (Multiplicity T P)
  letI := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex ℂ (Multiplicity T P))
  intro φ
  have hcoord (i : Module.Basis.ofVectorSpaceIndex ℂ (Multiplicity T P)) :
      centerCompactMultiplicityCoordinate F ζ hζ q T A P I ε b i φ.val ∈ compactLevel A P I ε J := by
    intro j k k' he
    rw [compactCoordinate_value, compactCoordinate_value, φ.property j k k' he]
  let t := ∑ i, (⟨centerCompactMultiplicityCoordinate F ζ hζ q T A P I ε b i φ.val,
    hcoord i⟩ : compactLevel A P I ε J) ⊗ₜ[ℂ] b i
  refine ⟨t, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext k
  change (centerCompactTensorMap F ζ hζ q T A P I ε
    (TensorProduct.map (compactLevel A P I ε J).subtype
      (LinearMap.id : Multiplicity T P →ₗ[ℂ] Multiplicity T P) t)).val k = φ.val.val k
  rw [centerCompactTensorMap_value]
  have ht : TensorProduct.map
      ({ toFun := fun ψ : compactPicture A P I ε => ψ.val k
         map_add' := by intros; rfl
         map_smul' := by intros; rfl } : compactPicture A P I ε →ₗ[ℂ] InducedModule P)
      (LinearMap.id : Multiplicity T P →ₗ[ℂ] Multiplicity T P)
      (TensorProduct.map (compactLevel A P I ε J).subtype
        (LinearMap.id : Multiplicity T P →ₗ[ℂ] Multiplicity T P) t) =
      centerCoefficientEquiv T P (φ.val.val k) := by
    simp only [t, map_sum, TensorProduct.map_tmul, LinearMap.id_apply, Submodule.subtype_apply]
    change (∑ i, (centerCompactMultiplicityCoordinate F ζ hζ q T A P I ε b i φ.val).val k ⊗ₜ[ℂ] b i) = _
    simp only [compactCoordinate_value]
    let e := TensorProduct.equivFinsuppOfBasisRight (M := InducedModule P) b
    have he := e.symm_apply_apply (centerCoefficientEquiv T P (φ.val.val k))
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply] at he
    simpa [Finsupp.sum_fintype] using he
  rw [ht]
  exact (LinearEquiv.ofBijective (centerCoefficientMap T P)
    (centerCoefficientMap_bijective T P)).apply_symm_apply _

def centerLevelTensorEquiv (I : IwasawaData A) (ε : Sign)
    (J : CompactOpenLevel (Cover F ζ hζ q)) :
    compactLevel A P I ε J ⊗[ℂ] Multiplicity T P ≃ₗ[ℂ]
      centerCompactLevel F ζ hζ q T A I ε J :=
  LinearEquiv.ofBijective (centerLevelTensorMap F ζ hζ q T A P I ε J)
    (centerLevelTensorMap_bijective F ζ hζ q T A P I ε J)

def centerLevelOperatorTransport (I : IwasawaData A)
    (J : CompactOpenLevel (Cover F ζ hζ q)) (ε : Sign) :
    (compactLevel A P I (sourceSign ε) J →ₗ[ℂ] compactLevel A P I (targetSign ε) J) →ₗ[ℂ]
      (centerCompactLevel F ζ hζ q T A I (sourceSign ε) J →ₗ[ℂ]
        centerCompactLevel F ζ hζ q T A I (targetSign ε) J) where
  toFun M := (centerLevelTensorEquiv F ζ hζ q T A P I (targetSign ε) J).toLinearMap.comp
    ((TensorProduct.map M (LinearMap.id : Multiplicity T P →ₗ[ℂ] Multiplicity T P)).comp
      (centerLevelTensorEquiv F ζ hζ q T A P I (sourceSign ε) J).symm.toLinearMap)
  map_add' M N := by
    simp only [TensorProduct.map_add_left, LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c M := by
    simp only [TensorProduct.map_smul_left, LinearMap.smul_comp, LinearMap.comp_smul,
      RingHom.id_apply]

def centerLevelLaurentTransport (I : IwasawaData A)
    (J : CompactOpenLevel (Cover F ζ hζ q)) (ε : Sign)
    (p : LevelLaurentOperator (LocalField F q) A P I J ε) :
    CenterLevelLaurentOperator F ζ hζ q T A I J ε :=
  Finsupp.mapRange.linearMap (centerLevelOperatorTransport F ζ hζ q T A P I J ε) p

theorem centerLevelLaurentTransport_evaluate (I : IwasawaData A)
    (J : CompactOpenLevel (Cover F ζ hζ q)) (ε : Sign)
    (p : LevelLaurentOperator (LocalField F q) A P I J ε) (u : ℂˣ) :
    centerEvaluate F ζ hζ q T A I J ε
      (centerLevelLaurentTransport F ζ hζ q T A P I J ε p) u =
    centerLevelOperatorTransport F ζ hζ q T A P I J ε
      (evaluate (LocalField F q) A P I J ε p u) := by
  unfold centerEvaluate centerLevelLaurentTransport evaluate
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.sum_mapRange_index (by intro; simp)]
  simp only [Finsupp.sum, map_sum, map_smul]

theorem centerLevelLaurentTransport_continued (I : IwasawaData A)
    (J : CompactOpenLevel (Cover F ζ hζ q)) (ε : Sign)
    (p : LevelLaurentOperator (LocalField F q) A P I J ε) (z : ℂ) :
    centerContinuedLevel F ζ hζ q T A I J ε
      (centerLevelLaurentTransport F ζ hζ q T A P I J ε p) z =
    centerLevelOperatorTransport F ζ hζ q T A P I J ε
      (continuedLevel (LocalField F q) A P I J ε p z) := by
  unfold centerContinuedLevel continuedLevel
  rw [centerLevelLaurentTransport_evaluate, map_smul]

theorem centerLevelTensorMap_extend (I : IwasawaData A) (ε : Sign)
    (J : CompactOpenLevel (Cover F ζ hζ q)) (z : ℂ)
    (t : compactLevel A P I ε J ⊗[ℂ] Multiplicity T P) :
    centerCompactTrivialization F ζ hζ q T A I ε z
      (centerLevelTensorMap F ζ hζ q T A P I ε J t).val =
    centerSectionTensorMap F ζ hζ q T A P ε z
      (TensorProduct.map
        ((compactTrivialization A P I ε z).toLinearMap.comp (compactLevel A P I ε J).subtype)
        (LinearMap.id : Multiplicity T P →ₗ[ℂ] Multiplicity T P) t) := by
  change centerCompactTrivialization F ζ hζ q T A I ε z
    (centerCompactTensorMap F ζ hζ q T A P I ε
      (TensorProduct.map (compactLevel A P I ε J).subtype
        (LinearMap.id : Multiplicity T P →ₗ[ℂ] Multiplicity T P) t)) = _
  rw [centerCompactTensorMap_extend]
  congr 1
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul φ ℓ => simp
  | add t u ht hu => simp [ht, hu]

theorem centerLevelLaurentTransport_shell (I : IwasawaData A)
    (J : CompactOpenLevel (Cover F ζ hζ q)) (μ : Measure (LocalField F q))
    (Jτ : TauStandardFamily F ζ hζ q T A P I μ) (ε : Sign)
    (p : LevelLaurentOperator (LocalField F q) A P I J ε)
    (hp : IsLevelNumerator (LocalField F q) A P I J μ ε p)
    (z : ℂ) (hz : denominator (LocalField F q) ε z ≠ 0)
    (φ : centerCompactLevel F ζ hζ q T A I (sourceSign ε) J) :
    centerTransportedOperator F ζ hζ q T A P I μ Jτ ε z
      (centerCompactTrivialization F ζ hζ q T A I (sourceSign ε) (sourceParameter ε z) φ.val) =
    centerCompactTrivialization F ζ hζ q T A I (targetSign ε) (targetParameter ε z)
      (centerContinuedLevel F ζ hζ q T A I J ε
        (centerLevelLaurentTransport F ζ hζ q T A P I J ε p) z φ).val := by
  obtain ⟨t, rfl⟩ := (centerLevelTensorMap_bijective F ζ hζ q T A P I (sourceSign ε) J).2 φ
  rw [centerLevelTensorMap_extend, centerLevelLaurentTransport_continued]
  have he : centerLevelOperatorTransport F ζ hζ q T A P I J ε
      (continuedLevel (LocalField F q) A P I J ε p z)
      (centerLevelTensorMap F ζ hζ q T A P I (sourceSign ε) J t) =
    centerLevelTensorMap F ζ hζ q T A P I (targetSign ε) J
      (TensorProduct.map (continuedLevel (LocalField F q) A P I J ε p z)
        (LinearMap.id : Multiplicity T P →ₗ[ℂ] Multiplicity T P) t) := by
    exact congrArg (centerLevelTensorEquiv F ζ hζ q T A P I (targetSign ε) J)
      (congrArg (TensorProduct.map (continuedLevel (LocalField F q) A P I J ε p z)
        (LinearMap.id : Multiplicity T P →ₗ[ℂ] Multiplicity T P))
        ((centerLevelTensorEquiv F ζ hζ q T A P I (sourceSign ε) J).symm_apply_apply t))
  rw [he, centerLevelTensorMap_extend]
  clear he
  have hf (t : sectionSpace A P (sourceSign ε) (sourceParameter ε z) ⊗[ℂ] Multiplicity T P) :
      centerFiberEquiv F ζ hζ q T A P (sourceSign ε) (sourceParameter ε z)
        (centerSectionTensorMap F ζ hζ q T A P (sourceSign ε) (sourceParameter ε z) t) = t := by
    exact (LinearEquiv.ofBijective (centerSectionTensorMap F ζ hζ q T A P _ _)
      ⟨centerSectionTensorMap_injective F ζ hζ q T A P _ _,
       centerSectionTensorMap_surjective F ζ hζ q T A P _ _⟩).symm_apply_apply t
  simp only [centerTransportedOperator, LinearMap.comp_apply, LinearEquiv.coe_coe, hf]
  congr 1
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul ψ ℓ =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
      Submodule.subtype_apply]
    exact congrArg (fun f => f ⊗ₜ[ℂ] ℓ) (Jτ.shell_eq J ε p hp z hz ψ)
  | add t u ht hu => simp [ht, hu]

theorem centerLevelLaurentTransport_isNumerator (I : IwasawaData A)
    (J : CompactOpenLevel (Cover F ζ hζ q)) (μ : Measure (LocalField F q))
    (Jτ : TauStandardFamily F ζ hζ q T A P I μ) (ε : Sign)
    (p : LevelLaurentOperator (LocalField F q) A P I J ε)
    (hp : IsLevelNumerator (LocalField F q) A P I J μ ε p) :
    IsCenterLevelNumerator F ζ hζ q T A I J μ ε
      (centerLevelLaurentTransport F ζ hζ q T A P I J ε p) := by
  intro z hz φ k h
  have hd := denominator_ne_zero_of_convergence (LocalField F q) ε z hz
  have hs := congrArg (fun f : centerSectionSpace F ζ hζ q T A
      (targetSign ε) (targetParameter ε z) => (f.val (k : Cover F ζ hζ q)).val h)
    (centerLevelLaurentTransport_shell F ζ hζ q T A P I J μ Jτ ε p hp z hd φ)
  have hc : (centerCompactTrivialization F ζ hζ q T A I
      (targetSign ε) (targetParameter ε z)
      (centerContinuedLevel F ζ hζ q T A I J ε
        (centerLevelLaurentTransport F ζ hζ q T A P I J ε p) z φ).val).val
        (k : Cover F ζ hζ q) =
      (centerContinuedLevel F ζ hζ q T A I J ε
        (centerLevelLaurentTransport F ζ hζ q T A P I J ε p) z φ).val.val k := by
    exact congrArg (fun ψ : centerCompactPicture F ζ hζ q T A I (targetSign ε) => ψ.val k)
      ((centerCompactTrivialization F ζ hζ q T A I (targetSign ε)
        (targetParameter ε z)).symm_apply_apply _)
  rw [hc, (centerTransportedOperator_integral F ζ hζ q T A P I μ Jτ ε z hz
    (centerCompactTrivialization F ζ hζ q T A I (sourceSign ε) (sourceParameter ε z) φ.val)
    (k : Cover F ζ hζ q) h).2] at hs
  change _ = denominator (LocalField F q) ε z * _
  rw [hs]
  change _ = denominator (LocalField F q) ε z *
    ((denominator (LocalField F q) ε z)⁻¹ * _)
  rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]

def centerStandardFamilyFromTau (I : IwasawaData A) (μ : Measure (LocalField F q))
    (Jτ : TauStandardFamily F ζ hζ q T A P I μ) :
    CenterStandardFamily F ζ hζ q T A I μ where
  op := centerTransportedOperator F ζ hζ q T A P I μ Jτ
  intertwining := centerTransportedOperator_intertwining F ζ hζ q T A P I μ Jτ
  numerators J hJ ε := by
    obtain ⟨p, hp, _⟩ := Jτ.numerators J hJ ε
    refine ⟨centerLevelLaurentTransport F ζ hζ q T A P I J ε p,
      centerLevelLaurentTransport_isNumerator F ζ hζ q T A P I J μ Jτ ε p hp, ?_⟩
    intro p' hp'
    exact center_level_numerator_unique F ζ hζ q T A I J μ ε p' _ hp'
      (centerLevelLaurentTransport_isNumerator F ζ hζ q T A P I J μ Jτ ε p hp)
  integral_eq := centerTransportedOperator_integral F ζ hζ q T A P I μ Jτ
  shell_eq J ε p hp z hz φ := by
    obtain ⟨J', hJ', φ', hφ'⟩ := centerSection_has_compact_level F ζ hζ q T A I
      (sourceSign ε) (sourceParameter ε z)
      (centerCompactTrivialization F ζ hζ q T A I (sourceSign ε) (sourceParameter ε z) φ.val)
    obtain ⟨pτ, hpτ, _⟩ := Jτ.numerators J' hJ' ε
    have hφ : φ'.val = φ.val := by
      exact (centerCompactTrivialization F ζ hζ q T A I
        (sourceSign ε) (sourceParameter ε z)).injective hφ'
    rw [← hφ', centerLevelLaurentTransport_shell F ζ hζ q T A P I J' μ Jτ ε pτ hpτ z hz φ']
    congr 1
    exact centerContinuedLevel_compatible F ζ hζ q T A I J' J μ ε _ p
      (centerLevelLaurentTransport_isNumerator F ζ hζ q T A P I J' μ Jτ ε pτ hpτ)
      hp φ' φ hφ z

theorem tauContinuedLevel_compatible_any (I : IwasawaData A)
    (J J' : CompactOpenLevel (Cover F ζ hζ q)) (μ : Measure (LocalField F q)) (ε : Sign)
    (p : LevelLaurentOperator (LocalField F q) A P I J ε)
    (p' : LevelLaurentOperator (LocalField F q) A P I J' ε)
    (hp : IsLevelNumerator (LocalField F q) A P I J μ ε p)
    (hp' : IsLevelNumerator (LocalField F q) A P I J' μ ε p')
    (φ : compactLevel A P I (sourceSign ε) J)
    (φ' : compactLevel A P I (sourceSign ε) J')
    (hφ : φ.val = φ'.val) (z : ℂ) :
    (continuedLevel (LocalField F q) A P I J ε p z φ : compactPicture A P I (targetSign ε)) =
    (continuedLevel (LocalField F q) A P I J' ε p' z φ' : compactPicture A P I (targetSign ε)) := by
  apply Subtype.ext
  funext k
  apply Subtype.ext
  funext h
  let l : (compactLevel A P I (sourceSign ε) J →ₗ[ℂ]
      compactLevel A P I (targetSign ε) J) →ₗ[ℂ] ℂ :=
    { toFun := fun M => ((M φ : compactPicture A P I (targetSign ε)).val k).val h
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let l' : (compactLevel A P I (sourceSign ε) J' →ₗ[ℂ]
      compactLevel A P I (targetSign ε) J') →ₗ[ℂ] ℂ :=
    { toFun := fun M => ((M φ' : compactPicture A P I (targetSign ε)).val k).val h
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have he : center_scalarLaurent p l = center_scalarLaurent p' l' := by
    apply sub_eq_zero.mp
    apply center_laurent_zero _ _ (center_evaluation_infinite F q ε)
    rintro u ⟨s, hs, rfl⟩
    rw [map_sub, center_scalarLaurent_eval, center_scalarLaurent_eval, sub_eq_zero]
    change ((evaluate (LocalField F q) A P I J ε p (evaluationUnit (LocalField F q) ε s) φ :
      compactPicture A P I (targetSign ε)).val k).val h =
      ((evaluate (LocalField F q) A P I J' ε p' (evaluationUnit (LocalField F q) ε s) φ' :
        compactPicture A P I (targetSign ε)).val k).val h
    rw [hp s hs φ k h, hp' s hs φ' k h, hφ]
  have hv := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ)
    (evaluationUnit (LocalField F q) ε z)) he
  rw [center_scalarLaurent_eval, center_scalarLaurent_eval] at hv
  change (denominator (LocalField F q) ε z)⁻¹ * _ =
    (denominator (LocalField F q) ε z)⁻¹ * _
  exact congrArg ((denominator (LocalField F q) ε z)⁻¹ * ·) hv

 theorem tau_evaluate_smul (I : IwasawaData A)
    (J : CompactOpenLevel (Cover F ζ hζ q)) (ε : Sign)
    (p : LevelLaurentOperator (LocalField F q) A P I J ε) (c : ℂ) (u : ℂˣ) :
    evaluate (LocalField F q) A P I J ε (c • p) u =
      c • evaluate (LocalField F q) A P I J ε p u := by
  unfold evaluate
  rw [Finsupp.sum_smul_index' (by intro; simp)]
  simp only [Finsupp.sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n _
  exact smul_comm _ _ _

theorem tauLevelNumerator_smul_measure (I : IwasawaData A)
    (J : CompactOpenLevel (Cover F ζ hζ q)) (μ : Measure (LocalField F q)) (ε : Sign)
    (p : LevelLaurentOperator (LocalField F q) A P I J ε)
    (hp : IsLevelNumerator (LocalField F q) A P I J μ ε p) (c : ENNReal) :
    IsLevelNumerator (LocalField F q) A P I J (c • μ) ε ((c.toReal : ℂ) • p) := by
  intro z hz φ k h
  rw [tau_evaluate_smul]
  change (c.toReal : ℂ) * _ = _
  rw [hp z hz φ k h]
  unfold standardIntegralCoordinate
  rw [integral_smul_measure]
  change (c.toReal : ℂ) * (denominator (LocalField F q) ε z * _) =
    denominator (LocalField F q) ε z * ((c.toReal : ℂ) * _)
  ring

def tauStandardFamily_smul_measure (I : IwasawaData A) (μ : Measure (LocalField F q))
    (Jτ : TauStandardFamily F ζ hζ q T A P I μ) (c : ENNReal) (hc : c ≠ ⊤) :
    TauStandardFamily F ζ hζ q T A P I (c • μ) where
  op ε z := (c.toReal : ℂ) • Jτ.op ε z
  intertwining ε z hz g f := by
    simp only [LinearMap.smul_apply, Jτ.intertwining ε z hz, map_smul]
  numerators J hJ ε := by
    obtain ⟨p, hp, _⟩ := Jτ.numerators J hJ ε
    refine ⟨(c.toReal : ℂ) • p, tauLevelNumerator_smul_measure F ζ hζ q T A P I J μ ε p hp c, ?_⟩
    intro p' hp'
    exact level_numerator_unique (LocalField F q) A P I J (c • μ) ε p' _ hp'
      (tauLevelNumerator_smul_measure F ζ hζ q T A P I J μ ε p hp c)
  integral_eq ε z hz f g h := by
    refine ⟨(Jτ.integral_eq ε z hz f g h).1.smul_measure hc, ?_⟩
    rw [integral_smul_measure]
    change (c.toReal : ℂ) * _ = c.toReal • _
    rw [(Jτ.integral_eq ε z hz f g h).2]
    rfl
  shell_eq J ε p hp z hz φ := by
    obtain ⟨J', hJ', ψ, hψ⟩ := tauSection_has_compact_level F ζ hζ q T A P I
      (sourceSign ε) (sourceParameter ε z)
      (compactTrivialization A P I (sourceSign ε) (sourceParameter ε z) φ.val)
    obtain ⟨p', hp', _⟩ := Jτ.numerators J' hJ' ε
    have hv : ψ.val = φ.val := (compactTrivialization A P I
      (sourceSign ε) (sourceParameter ε z)).injective hψ
    rw [LinearMap.smul_apply, ← hψ, Jτ.shell_eq J' ε p' hp' z hz ψ]
    have he := tauContinuedLevel_compatible_any F ζ hζ q T A P I J' J (c • μ) ε
      ((c.toReal : ℂ) • p') p (tauLevelNumerator_smul_measure F ζ hζ q T A P I J' μ ε p' hp' c)
      hp ψ φ hv z
    rw [← he]
    unfold continuedLevel
    rw [tau_evaluate_smul]
    change (c.toReal : ℂ) •
      (compactTrivialization A P I (targetSign ε) (targetParameter ε z))
        ((denominator (LocalField F q) ε z)⁻¹ •
          (evaluate (LocalField F q) A P I J' ε p' (evaluationUnit (LocalField F q) ε z) ψ).val) =
      (compactTrivialization A P I (targetSign ε) (targetParameter ε z))
        ((denominator (LocalField F q) ε z)⁻¹ • (c.toReal : ℂ) •
          (evaluate (LocalField F q) A P I J' ε p' (evaluationUnit (LocalField F q) ε z) ψ).val)
    rw [map_smul, map_smul, map_smul]
    exact smul_comm _ _ _

end CompactCoefficientLevels

theorem center_profile_section_raw (B : Binding F ζ hζ q A P) (z : ℂ)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (v : CenterModule T) :
    ∃ f : centerSectionSpace F ζ hζ q T A .plus z,
      (∀ x, f.val (openCoordinate F ζ hζ q x) = φ x • v) ∧
      (∀ g : Cover F ζ hζ q,
        (¬ ∃ (b : A.B) (x : LocalField F q),
          g = (b : Cover F ζ hζ q) * openCoordinate F ζ hζ q x) → f.val g = 0) := by
  have ht (t : InducedModule P ⊗[ℂ] Multiplicity T P) :
      ∃ f : centerSectionSpace F ζ hζ q T A .plus z,
        (∀ x, f.val (openCoordinate F ζ hζ q x) = φ x • centerCoefficientMap T P t) ∧
        (∀ g : Cover F ζ hζ q,
          (¬ ∃ (b : A.B) (x : LocalField F q),
            g = (b : Cover F ζ hζ q) * openCoordinate F ζ hζ q x) → f.val g = 0) := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp, by simp⟩
    | tmul v ℓ =>
      obtain ⟨f, hf, _⟩ := (open_cell_correspondence F ζ hζ q A P B .plus z).2
        (fun x => φ x • v) (hφ.comp (fun c : ℂ => c • v))
        (hcφ.comp_left (g := fun c : ℂ => c • v) (by simp))
      refine ⟨centerTensorSection F ζ hζ q T A P .plus z f ℓ, ?_, ?_⟩
      · intro x
        change centerCoefficientMap T P (f.val (openCoordinate F ζ hζ q x) ⊗ₜ[ℂ] ℓ) = _
        rw [hf.2 x, ← TensorProduct.smul_tmul', map_smul]
      · intro g hg
        change centerCoefficientMap T P (f.val g ⊗ₜ[ℂ] ℓ) = _
        rw [hf.1.2 g hg, TensorProduct.zero_tmul, map_zero]
    | add t u ht hu =>
      obtain ⟨f, hf, hf0⟩ := ht
      obtain ⟨g, hg, hg0⟩ := hu
      refine ⟨f + g, ?_, ?_⟩
      · intro x
        change f.val _ + g.val _ = _
        rw [hf, hg, map_add, smul_add]
      · intro x hx
        change f.val x + g.val x = 0
        rw [hf0 x hx, hg0 x hx, add_zero]
  obtain ⟨t, rfl⟩ := centerCoefficientMap_surjective T P v
  exact ht t

theorem centerSection_open_cell_ext (ε : Sign) (z : ℂ)
    (f f' : centerSectionSpace F ζ hζ q T A ε z)
    (hval : ∀ x, f.val (openCoordinate F ζ hζ q x) =
      f'.val (openCoordinate F ζ hζ q x))
    (hf : ∀ g : Cover F ζ hζ q,
      (¬ ∃ (b : A.B) (x : LocalField F q),
        g = (b : Cover F ζ hζ q) * openCoordinate F ζ hζ q x) → f.val g = 0)
    (hf' : ∀ g : Cover F ζ hζ q,
      (¬ ∃ (b : A.B) (x : LocalField F q),
        g = (b : Cover F ζ hζ q) * openCoordinate F ζ hζ q x) → f'.val g = 0) :
    f = f' := by
  apply Subtype.ext
  funext g
  by_cases hg : ∃ (b : A.B) (x : LocalField F q),
      g = (b : Cover F ζ hζ q) * openCoordinate F ζ hζ q x
  · obtain ⟨b, x, rfl⟩ := hg
    rw [f.property.1, f'.property.1, hval]
  · rw [hf g hg, hf' g hg]

theorem center_pure_coordinate_section (B : Binding F ζ hζ q A P)
    (rep : D → H) (hrep : ∀ d, T.π (rep d) = d) (d : D) (z : ℂ)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ) :
    ∃! f : centerSectionSpace F ζ hζ q T A .plus z,
      (∀ x, centerCoordinates T rep hrep (f.val (openCoordinate F ζ hζ q x)) =
        φ x • Pi.single d 1) ∧
      (∀ g : Cover F ζ hζ q,
        (¬ ∃ (b : A.B) (x : LocalField F q),
          g = (b : Cover F ζ hζ q) * openCoordinate F ζ hζ q x) → f.val g = 0) := by
  let e := centerCoordinates T rep hrep
  obtain ⟨f, hf, hf0⟩ := center_profile_section_raw F ζ hζ q T A P B z φ hφ hcφ
    (e.symm (Pi.single d 1))
  refine ⟨f, ⟨?_, hf0⟩, ?_⟩
  · intro x
    rw [hf x, map_smul, LinearEquiv.apply_symm_apply]
  · intro g hg
    apply centerSection_open_cell_ext F ζ hζ q T A .plus z g f
    · intro x
      apply e.injective
      exact (hg.1 x).trans (by rw [hf x, map_smul, LinearEquiv.apply_symm_apply])
    · exact hg.2
    · exact hf0

end
end DedekindZetaZeroFree.KPRankOneCenterInducedDiagonalComparison

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.ReverseRegulatorShellData
section






namespace DedekindZetaZeroFree.KPRankOneReverseRegulatorShellsRaw

open scoped NumberField Valued ValuativeRel
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalStoneVonNeumann KPLocalPrincipalSeries KPRankOneShellContinuation
open KPRankOneOpenCellKernel KPRankOneCenterInducedDiagonalComparison

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
variable [ValuativeRel (LocalField F q)] [IsNonarchimedeanLocalField (LocalField F q)]

def additiveParameter (r : ℂˣ) : ℂ :=
  -Complex.log (r : ℂ) / (Real.log (residueCardinality (LocalField F q) : ℝ) : ℂ)

def t (r : ℂ) : ℂ := (residueCardinality (LocalField F q) : ℂ)⁻¹ * r ^ 6

def IsRegular (r : ℂˣ) : Prop := 1 - t F q (r : ℂ) ≠ 0

def Q (lam : ℂ) : ℂ :=
  Complex.exp (-lam * (Real.log (residueCardinality (LocalField F q) : ℝ) : ℂ))

def ConvergenceRegion (r : ℂˣ) (lam : ℂ) : Prop :=
  lam.re < 1 ∧
    (residueCardinality (LocalField F q) : ℝ).rpow (-3 * lam.re) < ‖t F q (r : ℂ)‖

variable {H₀ D : Type} [Group H₀] [TopologicalSpace H₀] [IsTopologicalGroup H₀]
  [CommGroup D] [Finite D] [DecidableEq D]
variable (T : LocalHeisenbergData H₀ D)
variable (A : LocalBorelData (K := LocalField F q) (G := Cover F ζ hζ q) T)
variable (P : Polarization T)
variable [MeasurableSpace (LocalField F q)] [BorelSpace (LocalField F q)]

def actualSection (B : Binding F ζ hζ q A P)
    (rep : D → H₀) (hrep : ∀ d, T.π (rep d) = d) (d : D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (r : ℂˣ) : centerSectionSpace F ζ hζ q T A .plus (additiveParameter F q r) :=
  Classical.choose (center_pure_coordinate_section F ζ hζ q T A P B rep hrep d
    (additiveParameter F q r) φ hφ hcφ)

def forwardSection (I : IwasawaData A) (μ : Measure (LocalField F q))
    (J : CenterStandardFamily F ζ hζ q T A I μ) (B : Binding F ζ hζ q A P)
    (rep : D → H₀) (hrep : ∀ d, T.π (rep d) = d) (d : D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (r : ℂˣ) : centerSectionSpace F ζ hζ q T A .minus (-additiveParameter F q r) :=
  J.op .plus (additiveParameter F q r)
    (actualSection F ζ hζ q T A P B rep hrep d φ hφ hcφ r)

run_cmd Lean.Elab.Command.liftTermElabM do
  let name := ``DedekindZetaZeroFree.KPRankOneReverseRegulatorShellsRaw.forwardSection
  let info ← Lean.getConstInfo name
  let _ ← Lean.Meta.mkCongrSimpForConst? name
    (info.levelParams.map Lean.Level.param)
  pure ()

def reverseRoot (B : Binding F ζ hζ q A P) (r : ℂˣ)
    (v : (LocalField F q)ˣ) : CenterModule T →ₗ[ℂ] CenterModule T :=
  normPower (LocalField F q) (v ^ 2) (-additiveParameter F q r) •
    centerTorus F ζ hζ q T A .minus (B.rootTorus v)

def reverseIntegrand (I : IwasawaData A) (μ : Measure (LocalField F q))
    (J : CenterStandardFamily F ζ hζ q T A I μ) (B : Binding F ζ hζ q A P)
    (rep : D → H₀) (hrep : ∀ d, T.π (rep d) = d) (d : D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (r : ℂˣ) (lam : ℂ) (h : H₀) (v : (LocalField F q)ˣ) : ℂ :=
  (B.eta (kappa F ζ hζ q v 0) : ℂ) *
    (reverseRoot F ζ hζ q T A P B r v
      ((forwardSection F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r).val
        (openCoordinate F ζ hζ q (v : LocalField F q)))).val h *
    normPower (LocalField F q) v lam

def H (I : IwasawaData A) (μ : Measure (LocalField F q))
    (J : CenterStandardFamily F ζ hζ q T A I μ) (B : Binding F ζ hζ q A P)
    (rep : D → H₀) (hrep : ∀ d, T.π (rep d) = d) (d : D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (r : ℂˣ) (lam : ℂ) (h : H₀) : ℂ :=
  ∫ v : (LocalField F q)ˣ,
    reverseIntegrand F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r lam h v
      ∂multiplicativeMeasure F q μ

abbrev ShellNumerator := (ℤ × ℤ) →₀ ℂ

def evaluateNumerator (p : ShellNumerator) (r Q : ℂ) : ℂ :=
  p.sum (fun ij c => c * r ^ ij.1 * Q ^ ij.2)

def shellDenominator (r Q : ℂ) : ℂ :=
  (1 - t F q r) * (1 - (t F q r)⁻¹ * Q ^ 3) *
    (1 - (residueCardinality (LocalField F q) : ℂ) ^ (-3 : ℤ) * Q ^ (-3 : ℤ))

def valuationIndex (v : (LocalField F q)ˣ) : ℤ :=
  WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt
    (LocalField F q) (valuation (LocalField F q) (v : LocalField F q)))

def smallRegion (N : ℕ) : Set (LocalField F q)ˣ :=
  {v | valuationIndex F q v < -(N : ℤ)}

def annulusRegion (N : ℕ) : Set (LocalField F q)ˣ :=
  {v | -(N : ℤ) ≤ valuationIndex F q v ∧ valuationIndex F q v ≤ (N : ℤ)}

def infinityRegion (N : ℕ) : Set (LocalField F q)ˣ :=
  {v | (N : ℤ) < valuationIndex F q v}

def smallFactor (r Q : ℂ) : ℂ := 1 - (t F q r)⁻¹ * Q ^ 3

def infinityFactor (Q : ℂ) : ℂ :=
  1 - (residueCardinality (LocalField F q) : ℂ) ^ (-3 : ℤ) * Q ^ (-3 : ℤ)

end
end DedekindZetaZeroFree.KPRankOneReverseRegulatorShellsRaw

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.CanonicalCenterFamiliesAndLevelNumerators
section







section

noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellContinuationProve

set_option maxHeartbeats 800000

open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneShellRepair

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)
  (P : Polarization S.heisenberg)
  (J : CompactOpenLevel (ActualCover F ζ hζ q))
  (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤
    S.iwasawa.compact.toOpenSubgroup)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
  (ε : Sign)

theorem exists_uniformizer :
    ∃ π : (LocalField F q)ˣ,
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
        (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ) := by
  obtain ⟨p, hp⟩ := ValuativeRel.valuation_surjective
    ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)).symm
      (WithZero.exp (-1 : ℤ)))
  have hp' : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) p) = WithZero.exp (-1 : ℤ) := by
    rw [hp]
    exact (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)).apply_symm_apply _
  have hpne : p ≠ 0 := by
    intro h
    have h0 : (0 : WithZero (Multiplicative ℤ)) = WithZero.exp (-1 : ℤ) := by
      simpa [h] using hp'
    exact WithZero.exp_ne_zero h0.symm
  exact ⟨Units.mk0 p hpne, hp'⟩

end DedekindZetaZeroFree.KPRankOneShellContinuationProve

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellContinuation
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellRepair KPRankOneCenterInducedDiagonalComparison

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in

theorem actual_exists_tauStandardFamily_normalized
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1) :
    Nonempty (TauStandardFamily F ζ hζ q S.heisenberg S.borel P S.iwasawa μ) := by
  classical
  obtain ⟨π,hπ⟩ := KPRankOneShellContinuationProve.exists_uniformizer F q
  obtain ⟨C,hC⟩ := actual_exists_global_intertwining_continuation F ζ hζ q S P μ hμ π hπ
  let op := fun ε z => transportToSections (LocalField F q) S.borel P S.iwasawa ε z (C ε z)
  refine ⟨{ op := op
            intertwining := fun ε z hz => (hC ε z hz).2
            numerators := fun J hJ ε => actual_existsUnique_level_numerator F ζ hζ q S P J hJ μ hμ ε
            shell_eq := ?_
            integral_eq := ?_ }⟩
  · intro ε z hz f g h
    have hCG : C ε z = actualContinued F ζ hζ q S P μ hμ π hπ ε z := by
      apply LinearMap.ext
      intro φ
      obtain ⟨J,hJ,hφ⟩ := actual_common_level F ζ hζ q S P (sourceSign ε) φ
      exact ((hC ε z (denominator_ne_zero_of_convergence (LocalField F q) ε z hz)).1
        J hJ _ (actualLevelNumerator_spec F ζ hζ q S P J hJ μ hμ π hπ ε) ⟨φ,hφ⟩).trans
        (actualContinued_eq_level F ζ hζ q S P μ hμ π hπ ε z J hJ ⟨φ,hφ⟩).symm
    refine ⟨?_,?_⟩
    · convert actual_section_integrable F ζ hζ q S P μ hμ π hπ ε z hz f g h using 1
      funext x
      rw [(S.openCell P).upper_eq]
    change ((transportToSections (LocalField F q) S.borel P S.iwasawa ε z (C ε z) f).val g).val h = _
    rw [hCG]
    simpa only [(S.openCell P).upper_eq] using
      actualContinued_section_eq_integral F ζ hζ q S P μ hμ π hπ ε z hz f g h
  · intro J ε p hp z hz φ
    change (compactTrivialization S.borel P S.iwasawa (targetSign ε) (targetParameter ε z))
      (C ε z ((compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε z)).symm
        (compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε z) φ.val))) = _
    rw [LinearEquiv.symm_apply_apply]
    obtain ⟨J',hJ',hφ'⟩ := actual_common_level F ζ hζ q S P (sourceSign ε) φ.val
    let ψ : compactLevel S.borel P S.iwasawa (sourceSign ε) J' := ⟨φ.val,hφ'⟩
    obtain ⟨p',hp',_⟩ := actual_existsUnique_level_numerator F ζ hζ q S P J' hJ' μ hμ ε
    rw [(hC ε z hz).1 J' hJ' p' hp' ψ]
    congr 1
    exact tauContinuedLevel_compatible_any F ζ hζ q S.heisenberg S.borel P S.iwasawa
      J' J μ ε p' p hp' hp ψ φ rfl z

theorem actual_exists_tauStandardFamily
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure] :
    Nonempty (TauStandardFamily F ζ hζ q S.heisenberg S.borel P S.iwasawa μ) := by
  classical
  let c := μ ((valuation (LocalField F q)).integer : Set (LocalField F q))
  have hc0 : c ≠ 0 := by
    have hn : ((valuation (LocalField F q)).integer : Set (LocalField F q)) ∈ nhds (0 : LocalField F q) := by
      rw [IsValuativeTopology.mem_nhds_iff]
      refine ⟨(1 : (ValueGroupWithZero (LocalField F q))ˣ),?_⟩
      intro x hx
      exact le_of_lt (by simpa using hx)
    exact (Measure.measure_pos_of_mem_nhds μ hn).ne'
  have hctop : c ≠ ⊤ :=
    (IsNonarchimedeanLocalField.isCompact_closedBall (LocalField F q) 1).measure_ne_top
  let ν : Measure (LocalField F q) := c⁻¹ • μ
  haveI : ν.IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul μ
    (ENNReal.inv_ne_zero.mpr hctop) (ENNReal.inv_ne_top.mpr hc0)
  have hν : ν ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1 :=
    ENNReal.inv_mul_cancel hc0 hctop
  obtain ⟨Jν⟩ := actual_exists_tauStandardFamily_normalized F ζ hζ q S P ν hν
  have hm : c • ν = μ := by
    dsimp only [ν]
    rw [smul_smul,ENNReal.mul_inv_cancel hc0 hctop,one_smul]
  rw [← hm]
  exact ⟨tauStandardFamily_smul_measure F ζ hζ q S.heisenberg S.borel P S.iwasawa ν Jν c hctop⟩

end DedekindZetaZeroFree.KPRankOneShellContinuation

end

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.ResidueSymbols.Cubic.IdeleUnitValuationPairing
section







open scoped NumberField Classical BigOperators
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.RepresentationTheory.KPGlobalCubicIdelePairingRaw
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev Ideles := KPAdelicCoverRestrictedProduct.Ideles F

abbrev D := Ideles F ⧸ CubicCharacters.cubes (Ideles F)

abbrev LocalD (v : KPHilbert.Place F) :=
  KPLocalTorus.CubeClasses (KPHilbert.Completion F v)ˣ

def localClass (v : KPHilbert.Place F) : (KPHilbert.Completion F v)ˣ →* LocalD F v :=
  QuotientGroup.mk' (CubicCharacters.cubes (KPHilbert.Completion F v)ˣ)

def U (v : KPHilbert.Place F) : Subgroup (LocalD F v) :=
  match v with
  | Sum.inl _ => ⊤
  | Sum.inr q => (KPHilbert.integerUnitInclusion F q).range.map (localClass F (Sum.inr q))

abbrev RestrictedClasses := RestrictedProduct (LocalD F)
  (fun v => (U F v : Set _)) Filter.cofinite

def ideleEval (v : KPHilbert.Place F) : Ideles F →* (KPHilbert.Completion F v)ˣ :=
  Units.map (KPAdelicCoverRestrictedProduct.adeleEval F v)

theorem ideleClass_restricted (x : Ideles F) :
    ∀ᶠ v in Filter.cofinite, localClass F v (ideleEval F v x) ∈ U F v := by
  have hi : ∀ᶠ q : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ∃ u : KPHilbert.LocalIntegerUnits F q,
        KPHilbert.integerUnitInclusion F q u = ideleEval F (Sum.inr q) x := by
    filter_upwards [(x.val.2).property, (x.inv.2).property] with q hq hqi
    letI : ValuativeRel (q.adicCompletion F) := ClassFieldTheory.finitePlaceCompletionValuativeRel F q
    letI : (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ))).Compatible :=
      Valuation.Compatible.ofValuation _
    have mem (a : q.adicCompletion F) (ha : a ∈ q.adicCompletionIntegers F) :
        a ∈ (ValuativeRel.valuation (q.adicCompletion F)).integer := by
      rw [Valuation.mem_integer_iff, ← Valuation.vle_one_iff]
      exact (Valuation.vle_one_iff
        (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ)))).mpr ha
    let z := ideleEval F (Sum.inr q) x
    let u : KPHilbert.LocalIntegerUnits F q :=
      ⟨⟨(z : q.adicCompletion F), mem _ hq⟩,
       ⟨(z⁻¹ : (q.adicCompletion F)ˣ), mem _ hqi⟩,
       by apply Subtype.ext; exact z.val_inv,
       by apply Subtype.ext; exact z.inv_val⟩
    exact ⟨u, rfl⟩
  have hf : {q : HeightOneSpectrum (𝓞 F) | ¬ ∃ u : KPHilbert.LocalIntegerUnits F q,
      KPHilbert.integerUnitInclusion F q u = ideleEval F (Sum.inr q) x}.Finite :=
    Filter.mem_cofinite.mp hi
  filter_upwards [(hf.image (Sum.inr : HeightOneSpectrum (𝓞 F) → KPHilbert.Place F)).compl_mem_cofinite] with v hv
  cases v with
  | inl w => exact Subgroup.mem_top _
  | inr q =>
    have hq : ∃ u : KPHilbert.LocalIntegerUnits F q,
        KPHilbert.integerUnitInclusion F q u = ideleEval F (Sum.inr q) x := by
      by_contra h
      exact hv ⟨q, h, rfl⟩
    obtain ⟨u, hu⟩ := hq
    exact ⟨_, ⟨u, rfl⟩, congrArg (localClass F (Sum.inr q)) hu⟩

def restrictedClassMap : Ideles F →* RestrictedClasses F where
  toFun x := ⟨fun v => localClass F v (ideleEval F v x), ideleClass_restricted F x⟩
  map_one' := by ext v; simp
  map_mul' x y := by
    ext v
    change localClass F v (ideleEval F v (x * y)) =
      localClass F v (ideleEval F v x) * localClass F v (ideleEval F v y)
    simp

theorem restrictedClassMap_kills_cubes :
    CubicCharacters.cubes (Ideles F) ≤ (restrictedClassMap F).ker := by
  rintro x ⟨y, rfl⟩
  change restrictedClassMap F (y ^ 3) = 1
  ext v
  change localClass F v (ideleEval F v (y ^ 3)) = 1
  rw [map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact ⟨ideleEval F v y, rfl⟩

def classComparison : D F →* RestrictedClasses F :=
  QuotientGroup.lift _ (restrictedClassMap F) (restrictedClassMap_kills_cubes F)

theorem localSymbol_congr (v : KPHilbert.Place F)
    (a b a' b' : (KPHilbert.Completion F v)ˣ)
    (ha : QuotientGroup.leftRel (CubicCharacters.cubes (KPHilbert.Completion F v)ˣ) a a')
    (hb : QuotientGroup.leftRel (CubicCharacters.cubes (KPHilbert.Completion F v)ˣ) b b') :
    KPHilbert.B3 F ζ hζ v a b = KPHilbert.B3 F ζ hζ v a' b' := by
  obtain ⟨t, ht⟩ := QuotientGroup.leftRel_apply.mp ha
  obtain ⟨u, hu⟩ := QuotientGroup.leftRel_apply.mp hb
  have ht' : a' = a * t ^ 3 := by
    change t ^ 3 = a⁻¹ * a' at ht
    rw [ht, mul_inv_cancel_left]
  have hu' : b' = b * u ^ 3 := by
    change u ^ 3 = b⁻¹ * b' at hu
    rw [hu, mul_inv_cancel_left]
  rw [ht', hu', (KPHilbert.B3_laws F ζ hζ v).1,
    (KPHilbert.B3_laws F ζ hζ v).2.1]
  rw [(KPHilbert.B3_laws F ζ hζ v).2.2.2.2.1 t (b * u ^ 3) |>.1,
    (KPHilbert.B3_laws F ζ hζ v).2.2.2.2.1 a u |>.2]
  simp

def localPairing (v : KPHilbert.Place F) (a b : LocalD F v) : rootsOfUnity 3 F :=
  Quotient.liftOn₂ a b (KPHilbert.B3 F ζ hζ v) (localSymbol_congr F ζ hζ v)

@[simp] theorem localPairing_representatives (v : KPHilbert.Place F)
    (a b : (KPHilbert.Completion F v)ˣ) :
    localPairing F ζ hζ v (localClass F v a) (localClass F v b) =
      KPHilbert.B3 F ζ hζ v a b := rfl

theorem tame_unit_isotropic (q : HeightOneSpectrum (𝓞 F))
    (hgood : ¬ KPAdelicCoverRestrictedProduct.Bad F q)
    (a b : LocalD F (Sum.inr q)) (ha : a ∈ U F (Sum.inr q))
    (hb : b ∈ U F (Sum.inr q)) :
    localPairing F ζ hζ (Sum.inr q) a b = 1 := by
  obtain ⟨a, ⟨u, rfl⟩, rfl⟩ := ha
  obtain ⟨b, ⟨w, rfl⟩, rfl⟩ := hb
  exact KPTameCompact.B3_units F q ζ hζ
    (fun h => hgood (Or.inr h)) u w

theorem pairing_finiteSupport (x y : RestrictedClasses F) :
    Function.HasFiniteMulSupport (fun v => localPairing F ζ hζ v (x v) (y v)) := by
  have hgood : ∀ᶠ v : KPHilbert.Place F in Filter.cofinite,
      ∀ q, v = Sum.inr q → ¬ KPAdelicCoverRestrictedProduct.Bad F q := by
    have hf := (KPAdelicCoverRestrictedProduct.bad_finite F).image
      (Sum.inr : HeightOneSpectrum (𝓞 F) → KPHilbert.Place F)
    filter_upwards [hf.compl_mem_cofinite] with v hv q hq
    intro hbad
    exact hv ⟨q, hbad, hq.symm⟩
  have heq : ∀ᶠ v in Filter.cofinite, localPairing F ζ hζ v (x v) (y v) = 1 := by
    filter_upwards [x.property, y.property, hgood] with v hx hy hv
    cases v with
    | inl w =>
      induction (x (Sum.inl w)) using QuotientGroup.induction_on with
      | H a =>
        induction (y (Sum.inl w)) using QuotientGroup.induction_on with
        | H b => simp [localPairing, KPHilbert.B3, KPHilbert.B6]
    | inr q => exact tame_unit_isotropic F ζ hζ q (hv q rfl) _ _ hx hy
  exact Filter.mem_cofinite.mp heq

def restrictedBeta (x y : RestrictedClasses F) : rootsOfUnity 3 F :=
  ∏ᶠ v, localPairing F ζ hζ v (x v) (y v)

def beta3 (x y : D F) : rootsOfUnity 3 F :=
  restrictedBeta F ζ hζ (classComparison F x) (classComparison F y)

private theorem localPairing_mul_right (v : KPHilbert.Place F) (x y z : LocalD F v) :
    localPairing F ζ hζ v x (y * z) =
      localPairing F ζ hζ v x y * localPairing F ζ hζ v x z := by
  induction x using QuotientGroup.induction_on with
  | H x =>
    induction y using QuotientGroup.induction_on with
    | H y =>
      induction z using QuotientGroup.induction_on with
      | H z => exact (KPHilbert.B3_laws F ζ hζ v).2.1 x y z

def diagonalMatrix (y : Ideles F) : KPAdelicCoverRestrictedProduct.AdelicGL2 F where
  val := !![(y : KPAdelicCoverRestrictedProduct.Adeles F), 0; 0, 1]
  inv := !![((y⁻¹ : Ideles F) : KPAdelicCoverRestrictedProduct.Adeles F), 0; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

def diagonalHom : Ideles F →* KPAdelicCoverRestrictedProduct.AdelicGL2 F where
  toFun := diagonalMatrix F
  map_one' := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonalMatrix]
  map_mul' x y := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagonalMatrix, Matrix.mul_apply, Fin.sum_univ_two]

def diagonalPGL : Ideles F →* KPAdelicCoverRestrictedProduct.AdelicPGL2 F :=
  (QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)).comp (diagonalHom F)

def torusPullback : Subgroup
    (KPAdelicCoverRestrictedProduct.CubicPGL2Adelic F ζ hζ × Ideles F) :=
  MonoidHom.eqLocus
    ((KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ).comp (MonoidHom.fst _ _))
    ((diagonalPGL F).comp (MonoidHom.snd _ _))

abbrev E := torusPullback F ζ hζ

def torusProjection : E F ζ hζ →* Ideles F :=
  (MonoidHom.snd _ _).comp (torusPullback F ζ hζ).subtype

theorem torusCentral_mem (z : rootsOfUnity 3 F) :
    (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ z, 1) ∈
      torusPullback F ζ hζ := by
  change KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
    (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ z) = diagonalPGL F 1
  rw [map_one]
  have hz := KPAdelicCoverRestrictedProduct.pglCentralInjection_kernel F ζ hζ
  change KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ z ∈
    (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ).ker
  rw [← hz]
  exact ⟨z, rfl⟩

def torusCentralInjection : rootsOfUnity 3 F →* E F ζ hζ where
  toFun z := ⟨(KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ z, 1),
    torusCentral_mem F ζ hζ z⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' x y := by apply Subtype.ext; simp

abbrev ExteriorValuations (S : Finset (KPHilbert.Place F)) :=
  Multiplicative ({v : KPHilbert.Place F // v ∉ S} →₀ ZMod 3)

@[instance_reducible] def exteriorValuationsTopology (S : Finset (KPHilbert.Place F)) :
    TopologicalSpace (ExteriorValuations F S) := ⊥

attribute [local instance] exteriorValuationsTopology

abbrev LocalValuationClasses (v : KPHilbert.Place F) := LocalD F v ⧸ U F v
theorem unitValuation_congr (q : HeightOneSpectrum (𝓞 F))
    (hgood : ¬ KPAdelicCoverRestrictedProduct.Bad F q)
    (u : U F (Sum.inr q)) (a b : LocalD F (Sum.inr q))
    (hab : QuotientGroup.leftRel (U F (Sum.inr q)) a b) :
    localPairing F ζ hζ (Sum.inr q) u.val a =
      localPairing F ζ hζ (Sum.inr q) u.val b := by
  have hmul : a⁻¹ * b ∈ U F (Sum.inr q) := QuotientGroup.leftRel_apply.mp hab
  have hiso := tame_unit_isotropic F ζ hζ q hgood u.val _ u.property hmul
  have heq := localPairing_mul_right F ζ hζ (Sum.inr q) u.val a (a⁻¹ * b)
  simpa [hiso] using heq.symm

def unitValuationPairing (q : HeightOneSpectrum (𝓞 F))
    (hgood : ¬ KPAdelicCoverRestrictedProduct.Bad F q)
    (u : U F (Sum.inr q)) (a : LocalValuationClasses F (Sum.inr q)) : rootsOfUnity 3 F :=
  Quotient.liftOn a (fun b => localPairing F ζ hζ (Sum.inr q) u.val b)
    (unitValuation_congr F ζ hζ q hgood u)

end
end DedekindZetaZeroFree.RepresentationTheory.KPGlobalCubicIdelePairingRaw

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.ResidueSymbols.Cubic.TameLocalNondegeneracy
section








section
open scoped NumberField Classical BigOperators
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.RepresentationTheory.KPGlobalCubicIdelePairingRaw
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
 def charUnitsEquiv (G K : Type*) [CommGroup G] [Field K]
    (hp : ∀ x : G, x ^ 3 = 1) : (G →* rootsOfUnity 3 K) ≃ (G →* Kˣ) where
  toFun f := (rootsOfUnity 3 K).subtype.comp f
  invFun f := f.codRestrict _ (by intro x; change f x ^ 3 = 1; rw [← map_pow, hp, map_one])
  left_inv f := by ext; rfl
  right_inv f := by ext; rfl
private theorem charCard (G K : Type*) [CommGroup G] [Finite G] [Field K]
    (z : K) (hz : IsPrimitiveRoot z 3) (hp : ∀ x : G, x ^ 3 = 1) :
    Nat.card (G →* rootsOfUnity 3 K) = Nat.card G := by
  letI : HasEnoughRootsOfUnity K 3 := ⟨⟨z, hz⟩, inferInstance⟩
  letI : HasEnoughRootsOfUnity K (Monoid.exponent G) :=
    HasEnoughRootsOfUnity.of_dvd K (Monoid.exponent_dvd_of_forall_pow_eq_one hp)
  rw [Nat.card_congr (charUnitsEquiv G K hp)]
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G K
private theorem charSeparate (G K : Type*) [CommGroup G] [Finite G] [Field K]
    (z : K) (hz : IsPrimitiveRoot z 3) (hp : ∀ x : G, x ^ 3 = 1)
    (x y : G) (h : ∀ χ : G →* rootsOfUnity 3 K, χ x = χ y) : x = y := by
  letI : HasEnoughRootsOfUnity K 3 := ⟨⟨z, hz⟩, inferInstance⟩
  letI : HasEnoughRootsOfUnity K (Monoid.exponent G) :=
    HasEnoughRootsOfUnity.of_dvd K (Monoid.exponent_dvd_of_forall_pow_eq_one hp)
  apply (CommGroup.forall_apply_eq_apply_iff G (M := K)).mp
  intro χ
  exact congrArg Subtype.val (h ((charUnitsEquiv G K hp).symm χ))
private theorem isotropicDuality (G K : Type*) [CommGroup G] [Finite G] [Field K]
    (z : K) (hz : IsPrimitiveRoot z 3) (hp : ∀ x : G, x ^ 3 = 1)
    (B : G →* G →* rootsOfUnity 3 K)
    (hnd : ∀ x, (∀ y, B x y = 1) → x = 1)
    (H : Subgroup G) (hi : ∀ x y : H, B x.val y.val = 1)
    (hc : Nat.card H = Nat.card (G ⧸ H)) :
    (∀ χ : (G ⧸ H) →* rootsOfUnity 3 K,
      ∃! x : H, ∀ y, QuotientGroup.lift H (B x.val) (by
        intro a ha; exact hi x ⟨a, ha⟩) y = χ y) ∧
    (∀ χ : H →* rootsOfUnity 3 K,
      ∃! y : G ⧸ H, ∀ x : H, QuotientGroup.lift H (B x.val) (by
        intro a ha; exact hi x ⟨a, ha⟩) y = χ x) := by
  let L : H →* ((G ⧸ H) →* rootsOfUnity 3 K) := {
    toFun x := QuotientGroup.lift H (B x.val) (by intro a ha; exact hi x ⟨a, ha⟩)
    map_one' := by apply MonoidHom.ext; intro a; induction a using QuotientGroup.induction_on; simp
    map_mul' := by
      intro x y; apply MonoidHom.ext; intro a
      induction a using QuotientGroup.induction_on with
      | H a => change B (x.val * y.val) a = B x.val a * B y.val a; simp }
  have hq : ∀ x : G ⧸ H, x ^ 3 = 1 := by
    intro x; induction x using QuotientGroup.induction_on with
    | H x => change (QuotientGroup.mk' H x) ^ 3 = 1; rw [← map_pow, hp, map_one]
  have hu : ∀ x : H, x ^ 3 = 1 := by intro x; apply Subtype.ext; exact hp x.val
  have hinj : Function.Injective L := by
    intro x y he
    have he' : ∀ a : G, B x.val a = B y.val a := by
      intro a; exact DFunLike.congr_fun he (QuotientGroup.mk' H a)
    apply Subtype.ext
    apply mul_inv_eq_one.mp
    apply hnd
    intro a
    simp [he', map_mul, map_inv]
  have hfin : Finite ((G ⧸ H) →* rootsOfUnity 3 K) :=
    Nat.finite_of_card_ne_zero (by rw [charCard _ K z hz hq]; exact Nat.card_pos.ne')
  letI := hfin
  have hL : Function.Bijective L :=
    (Nat.bijective_iff_injective_and_card L).mpr ⟨hinj, by rw [charCard _ K z hz hq]; exact hc⟩
  let R : (G ⧸ H) → (H →* rootsOfUnity 3 K) := fun a => {
    toFun x := L x a
    map_one' := by simp
    map_mul' := by intro x y; simp }
  have hRinj : Function.Injective R := by
    intro a b hab
    apply charSeparate _ K z hz hq a b
    intro χ
    obtain ⟨x, rfl⟩ := hL.2 χ
    exact DFunLike.congr_fun hab x
  have hfinU : Finite (H →* rootsOfUnity 3 K) :=
    Nat.finite_of_card_ne_zero (by rw [charCard _ K z hz hu]; exact Nat.card_pos.ne')
  letI := hfinU
  have hR : Function.Bijective R :=
    (Nat.bijective_iff_injective_and_card R).mpr ⟨hRinj, by rw [charCard _ K z hz hu]; exact hc.symm⟩
  constructor
  · intro χ
    obtain ⟨x, hx⟩ := hL.2 χ
    refine ⟨x, fun a => DFunLike.congr_fun hx a, ?_⟩
    intro y hy
    exact hL.1 (by apply MonoidHom.ext; intro a; exact (hy a).trans (DFunLike.congr_fun hx a).symm)
  · intro χ
    obtain ⟨a, ha⟩ := hR.2 χ
    refine ⟨a, fun x => DFunLike.congr_fun ha x, ?_⟩
    intro b hb
    exact hR.1 (by apply MonoidHom.ext; intro x; exact (hb x).trans (DFunLike.congr_fun ha x).symm)
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
include ζ hζ in
private theorem localData (q : HeightOneSpectrum (𝓞 F))
    (hgood : ¬ KPAdelicCoverRestrictedProduct.Bad F q) :
    Finite (LocalD F (Sum.inr q)) ∧ Nat.card (U F (Sum.inr q)) = 3 ∧
      Nat.card (LocalD F (Sum.inr q)) = 9 := by
  let K := q.adicCompletion F
  letI : ValuativeRel K := ClassFieldTheory.finitePlaceCompletionValuativeRel F q
  letI : IsNonarchimedeanLocalField K := ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F q
  let z : K := algebraMap F K (ζ ^ 4)
  have hz : IsPrimitiveRoot z 3 := (KPHilbert.primitive_three F ζ hζ).map_of_injective (algebraMap F K).injective
  have htame : (3 : (ValuativeRel.valuation K).integer) ∉ IsLocalRing.maximalIdeal _ := by
    change (3 : KPTameCompact.O F q) ∉ KPTameCompact.p F q
    have hv : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3 := fun h => hgood (Or.inr h)
    letI : Nontrivial (KPTameCompact.O F q ⧸ KPTameCompact.p F q) :=
      Ideal.Quotient.nontrivial_iff.mpr (IsLocalRing.maximalIdeal.isMaximal (KPTameCompact.O F q)).ne_top
    letI : (KPTameCompact.p F q).IsMaximal := IsLocalRing.maximalIdeal.isMaximal _
    let f := Ideal.Quotient.mk (KPTameCompact.p F q)
    letI : IsLocalHom f := IsLocalHom.of_surjective f Ideal.Quotient.mk_surjective
    have hu : IsUnit (3 : KPTameCompact.O F q) := by
      apply isUnit_of_map_unit f
      letI : Field (KPTameCompact.O F q ⧸ KPTameCompact.p F q) := Ideal.Quotient.field _
      apply isUnit_iff_ne_zero.mpr
      simpa only [f, map_ofNat, Nat.cast_ofNat] using
        CharP.cast_ne_zero_of_ne_of_prime (KPTameCompact.O F q ⧸ KPTameCompact.p F q) Nat.prime_three hv
    exact fun h => (IsLocalRing.mem_maximalIdeal _).mp h (by simpa only [mem_nonunits_iff] using hu)
  have h9 : Nat.card (LocalD F (Sum.inr q)) = 9 := KPLocalTorus.card_cubeClasses_tame K z hz htame
  have hf : Finite (LocalD F (Sum.inr q)) := KPLocalTorus.finite_cubeClasses K z hz
  have hidx : (KPCubicUnitIndices.cubeUnits K).index = 3 := by
    have hh := KPCubicHaarTransport.field_cube_index K
    change Nat.card (LocalD F (Sum.inr q)) = 3 * (KPCubicUnitIndices.cubeUnits K).index at hh
    rw [h9] at hh
    omega
  let f : KPHilbert.LocalIntegerUnits F q →* LocalD F (Sum.inr q) :=
    (localClass F (Sum.inr q)).comp (KPHilbert.integerUnitInclusion F q)
  have hr : f.range = U F (Sum.inr q) := by
    exact MonoidHom.range_comp _ _
  have hk : f.ker = KPCubicUnitIndices.cubeUnits K := by
    ext u
    change localClass F (Sum.inr q) (KPHilbert.integerUnitInclusion F q u) = 1 ↔ _
    rw [show localClass F (Sum.inr q) = QuotientGroup.mk' (CubicCharacters.cubes Kˣ) from rfl]
    change ((KPHilbert.integerUnitInclusion F q u : Kˣ) : Kˣ ⧸ CubicCharacters.cubes Kˣ) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff]
    exact (LocalFieldTheory.IsNonarchimedeanLocalField.mem_powMonoidHom_range_integerUnits_iff K 3 u).symm
  have h3 : Nat.card (U F (Sum.inr q)) = 3 := by
    rw [← hr, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, hk]
    exact hidx
  exact ⟨hf, h3, h9⟩

theorem tame_arithmetic_unit_valuation_duality (q : HeightOneSpectrum (𝓞 F))
    (hgood : ¬ KPAdelicCoverRestrictedProduct.Bad F q) :
    (∀ χ : LocalValuationClasses F (Sum.inr q) →* rootsOfUnity 3 F,
      ∃! u : U F (Sum.inr q), ∀ a,
        unitValuationPairing F ζ hζ q hgood u a = χ a) ∧
    (∀ χ : U F (Sum.inr q) →* rootsOfUnity 3 F,
      ∃! a : LocalValuationClasses F (Sum.inr q), ∀ u,
        unitValuationPairing F ζ hζ q hgood u a = χ u) := by
  obtain ⟨hf, h3, h9⟩ := localData F ζ hζ q hgood
  letI := hf
  let B : LocalD F (Sum.inr q) →* LocalD F (Sum.inr q) →* rootsOfUnity 3 F :=
    KPHilbert.finiteThreePairing F ζ hζ q
  have heq : ∀ a b, localPairing F ζ hζ (Sum.inr q) a b = B a b := by
    intro a b
    induction a using QuotientGroup.induction_on with
    | H a =>
      induction b using QuotientGroup.induction_on with
      | H b => exact KPHilbert.B3_canonical F ζ hζ q a b
  have hp : ∀ a : LocalD F (Sum.inr q), a ^ 3 = 1 := by
    intro a
    induction a using QuotientGroup.induction_on with
    | H a =>
      change (localClass F (Sum.inr q) a) ^ 3 = 1
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
  have hnd : ∀ a, (∀ b, B a b = 1) → a = 1 := by
    exact NormalizedSymbolTransport.inverseTransport_left_nondegenerate
      (KPHilbert.finiteRootsThree F ζ hζ q) _
      (ClassFieldTheory.finitePlaceAdicHilbertPairingFamily_isLocallyHilbert F 3
        (KPHilbert.rootsThree F ζ hζ) q).2.2.1.1
  have hi : ∀ a b : U F (Sum.inr q), B a.val b.val = 1 := by
    intro a b
    rw [← heq]
    exact tame_unit_isotropic F ζ hζ q hgood _ _ a.property b.property
  have hc : Nat.card (U F (Sum.inr q)) = Nat.card (LocalValuationClasses F (Sum.inr q)) := by
    have hh := (U F (Sum.inr q)).card_eq_card_quotient_mul_card_subgroup
    change Nat.card (LocalD F (Sum.inr q)) =
      Nat.card (LocalValuationClasses F (Sum.inr q)) * Nat.card (U F (Sum.inr q)) at hh
    rw [h3, h9] at hh
    rw [h3]
    omega
  have hh := isotropicDuality _ F (ζ ^ 4) (KPHilbert.primitive_three F ζ hζ) hp B hnd
    (U F (Sum.inr q)) hi hc
  have heq' (u : U F (Sum.inr q)) (a : LocalValuationClasses F (Sum.inr q)) :
      unitValuationPairing F ζ hζ q hgood u a =
      QuotientGroup.lift (U F (Sum.inr q)) (B u.val) (by
        intro x hx; exact hi u ⟨x, hx⟩) a := by
    induction a using QuotientGroup.induction_on with
    | H a => exact heq u.val a
  simpa only [heq'] using hh
end
end DedekindZetaZeroFree.RepresentationTheory.KPGlobalCubicIdelePairingRaw

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CubicClassCoordinateTopology
section






open scoped NumberField Classical RestrictedProduct
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.RepresentationTheory.KPGlobalCubicIdelePairingRaw
noncomputable section
variable (F : Type) [Field F] [NumberField F]
 instance completionTG (v : KPHilbert.Place F) : IsTopologicalGroup (KPHilbert.Completion F v)ˣ := by
  cases v <;> dsimp [KPHilbert.Completion] <;> infer_instance
 def integralUnits (v : KPHilbert.Place F) : Subgroup (KPHilbert.Completion F v)ˣ :=
  match v with
  | Sum.inl _ => ⊤
  | Sum.inr q => (q.adicCompletionIntegers F).units
private theorem integralUnits_open (v : KPHilbert.Place F) : IsOpen (integralUnits F v : Set (KPHilbert.Completion F v)ˣ) := by
  cases v with
  | inl w => exact isOpen_univ
  | inr q => exact isOpen_finiteLocalUnits F q
private theorem integralUnits_eq_range (q : HeightOneSpectrum (𝓞 F)) :
    integralUnits F (Sum.inr q) = (KPHilbert.integerUnitInclusion F q).range := by
  letI : ValuativeRel (q.adicCompletion F) := ClassFieldTheory.finitePlaceCompletionValuativeRel F q
  letI : (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ))).Compatible := Valuation.Compatible.ofValuation _
  have mem (a : q.adicCompletion F) :
      a ∈ q.adicCompletionIntegers F ↔ a ∈ (ValuativeRel.valuation (q.adicCompletion F)).integer := by
    rw [Valuation.mem_integer_iff, ← Valuation.vle_one_iff]
    exact (Valuation.vle_one_iff (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ)))).symm
  ext z
  constructor
  · intro hz
    let u : KPHilbert.LocalIntegerUnits F q :=
      ⟨⟨z.val, (mem _).mp hz.1⟩, ⟨z.inv, (mem _).mp hz.2⟩,
      by apply Subtype.ext; exact z.val_inv,
      by apply Subtype.ext; exact z.inv_val⟩
    exact ⟨u, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨(mem _).mpr u.val.property, (mem _).mpr u.inv.property⟩
 theorem integralUnits_maps (v : KPHilbert.Place F) :
    Set.MapsTo (localClass F v) (integralUnits F v) (U F v) := by
  cases v with
  | inl w => intro z hz; trivial
  | inr q =>
    intro z hz
    exact ⟨z, (integralUnits_eq_range F q) ▸ hz, rfl⟩
 def integralClass (v : KPHilbert.Place F) : integralUnits F v → U F v :=
  Subtype.map (localClass F v) (integralUnits_maps F v)
private theorem integralClass_open (v : KPHilbert.Place F) : IsOpenMap (integralClass F v) :=
  QuotientGroup.isOpenMap_coe.subtype_map (integralUnits_open F v) (integralUnits_maps F v)
private theorem integralClass_cont (v : KPHilbert.Place F) : Continuous (integralClass F v) :=
  (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
private theorem integralClass_surj (v : KPHilbert.Place F) : Function.Surjective (integralClass F v) := by
  intro z
  cases v with
  | inl w =>
    obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective _ z.val
    exact ⟨⟨a, Subgroup.mem_top _⟩, Subtype.ext ha⟩
  | inr q =>
    obtain ⟨a, ha, he⟩ := z.property
    exact ⟨⟨a, (integralUnits_eq_range F q).symm ▸ ha⟩, Subtype.ext he⟩
 theorem U_open (v : KPHilbert.Place F) : IsOpen (U F v : Set (LocalD F v)) := by
  cases v with
  | inl w => exact isOpen_univ
  | inr q =>
    have h : (U F (Sum.inr q) : Set (LocalD F (Sum.inr q))) = localClass F (Sum.inr q) '' (integralUnits F (Sum.inr q)) := by
      rw [integralUnits_eq_range F q]
      rfl
    rw [h]
    exact QuotientGroup.isOpenMap_coe _ (integralUnits_open F (Sum.inr q))
 def chart : ((v : KPHilbert.Place F) → integralUnits F v) → Ideles F :=
  fun a => IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F
    (⟨fun w => (a (Sum.inl w)).val.val, fun w => (a (Sum.inl w)).val.inv,
       by funext w; exact (a (Sum.inl w)).val.val_inv,
       by funext w; exact (a (Sum.inl w)).val.inv_val⟩,
     RestrictedProduct.structureMap _ _ Filter.cofinite (fun q => a (Sum.inr q)))
private theorem chart_openEmbedding : Topology.IsOpenEmbedding (chart F) := by
  let h := Homeomorph.sumPiEquivProdPi (InfinitePlace F) (HeightOneSpectrum (𝓞 F)) (fun v => integralUnits F v)
  let h' := (Homeomorph.piCongrRight fun w : InfinitePlace F =>
    Homeomorph.Set.univ (w.Completionˣ)).prodCongr (Homeomorph.refl ((q : HeightOneSpectrum (𝓞 F)) → integralUnits F (Sum.inr q)))
  let h'' := (@ContinuousMulEquiv.piUnits (InfinitePlace F) (fun w => w.Completion) _ _).symm.toHomeomorph.prodCongr (Homeomorph.refl ((q : HeightOneSpectrum (𝓞 F)) → integralUnits F (Sum.inr q)))
  have hop := ((Homeomorph.refl ((w : InfinitePlace F) → w.Completion)ˣ).isOpenEmbedding.prodMap
    (RestrictedProduct.isOpenEmbedding_structureMap (fun q => isOpen_finiteLocalUnits F q)))
  have hh := (IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).toHomeomorph.isOpenEmbedding.comp
    (hop.comp (h''.isOpenEmbedding.comp (h'.isOpenEmbedding.comp h.isOpenEmbedding)))
  exact hh
private theorem chart_one : chart F 1 = 1 := by
  apply Units.ext
  apply Prod.ext
  · funext w
    rfl
  · apply RestrictedProduct.ext
    intro q
    rfl
 def st : ((v : KPHilbert.Place F) → U F v) → RestrictedClasses F :=
  RestrictedProduct.structureMap _ _ Filter.cofinite
private theorem chart_comp : restrictedClassMap F ∘ chart F = st F ∘ Pi.map (integralClass F) := by
  funext a
  apply RestrictedProduct.ext
  intro v
  cases v <;> rfl
 instance localD_TG (v : KPHilbert.Place F) : IsTopologicalGroup (LocalD F v) := inferInstance
 instance U_open_fact : Fact (∀ v, IsOpen (U F v : Set (LocalD F v))) := ⟨U_open F⟩
private theorem restrictedClassMap_cont : Continuous (restrictedClassMap F) := by
  apply continuous_of_continuousAt_one
  rw [← chart_one F]
  apply (chart_openEmbedding F).continuousAt_iff.mp
  rw [chart_comp F]
  exact ((RestrictedProduct.isEmbedding_structureMap.continuous).comp
    (continuous_pi fun v => (integralClass_cont F v).comp (continuous_apply v))).continuousAt
private theorem restrictedClassMap_open : IsOpenMap (restrictedClassMap F) := by
  rw [IsTopologicalGroup.isOpenMap_iff_nhds_one]
  have hc : IsOpenMap (Pi.map (integralClass F)) :=
    IsOpenMap.piMap (integralClass_open F) (Filter.Eventually.of_forall (integralClass_surj F))
  have hs : Topology.IsOpenEmbedding (st F) :=
    RestrictedProduct.isOpenEmbedding_structureMap (U_open F)
  have hone : st F (Pi.map (integralClass F) 1) = 1 := by ext v; rfl
  rw [← hone]
  have h := (hs.isOpenMap.comp hc).nhds_le 1
  rw [← chart_comp F, ← Filter.map_map,
    (chart_openEmbedding F).map_nhds_eq, chart_one F] at h
  simpa only [Function.comp_apply, chart_one, map_one, hone] using h

theorem class_comparison_continuous_open :
    Continuous (classComparison F) ∧ IsOpenMap (classComparison F) := by
  constructor
  · apply (QuotientGroup.isQuotientMap_mk (CubicCharacters.cubes (Ideles F))).continuous_iff.mpr
    exact restrictedClassMap_cont F
  · apply IsOpenMap.of_comp QuotientGroup.continuous_mk (QuotientGroup.mk_surjective)
    exact restrictedClassMap_open F
end
end DedekindZetaZeroFree.RepresentationTheory.KPGlobalCubicIdelePairingRaw

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CubicUnitValuationDecomposition
section






open scoped NumberField Classical BigOperators

open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.RepresentationTheory.KPGlobalCubicIdelePairingRaw

noncomputable section

variable (F : Type) [Field F] [NumberField F]

attribute [local instance] exteriorValuationsTopology

namespace CubicIdeleDecomposition

variable (S : Finset (KPHilbert.Place F))

abbrev Out := {v : KPHilbert.Place F // v ∉ S}

variable (e : ∀ v : Out F S, LocalD F v.val ≃* (U F v.val × Multiplicative (ZMod 3)))

variable (he : ∀ v x, (e v x).2 = 1 ↔ x ∈ U F v.val)

attribute [local instance] exteriorValuationsTopology

end CubicIdeleDecomposition

end

end DedekindZetaZeroFree.RepresentationTheory.KPGlobalCubicIdelePairingRaw

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.CubicAdelicCommutator
section






open scoped NumberField Classical BigOperators
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.RepresentationTheory.KPGlobalCubicIdelePairingRaw
open KubotaRankTwo
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
private theorem diag_eval (v : KPHilbert.Place F) (a : Ideles F) :
    KPAdelicCoverRestrictedProduct.matrixEval F v (diagonalHom F a) =
      KubotaRankTwo.d (KPHilbert.Completion F v) (ideleEval F v a) 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [KPAdelicCoverRestrictedProduct.matrixEval, diagonalHom, diagonalMatrix,
      Matrix.GeneralLinearGroup.map, ideleEval, KubotaRankTwo.coe_d]

private theorem d_mul (K : Type*) [Field K] (a b : Kˣ) :
    KubotaRankTwo.d K a 1 * KubotaRankTwo.d K b 1 = KubotaRankTwo.d K (a*b) 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem local_sigma (v : KPHilbert.Place F) (a b : (KPHilbert.Completion F v)ˣ) :
    KPLocalCover.sigmaTwo F ζ hζ v
      (KubotaRankTwo.d (KPHilbert.Completion F v) a 1)
      (KubotaRankTwo.d (KPHilbert.Completion F v) b 1) =
      KPHilbert.B3 F ζ hζ v a b ^ 2 := by
  have hone : ∀ c, KPHilbert.B3 F ζ hζ v 1 c = 1 := by
    intro c
    have h := (KPHilbert.B3_laws F ζ hζ v).1 1 1 c
    simpa using h.symm
  simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau,
    d_mul, hone]

private theorem local_twist (v : KPHilbert.Place F)
    (x y : KPLocalCover.CubicGL2Raw F ζ hζ v)
    (a b : (KPHilbert.Completion F v)ˣ)
    (hx : x.g = KubotaRankTwo.d (KPHilbert.Completion F v) a 1)
    (hy : y.g = KubotaRankTwo.d (KPHilbert.Completion F v) b 1) :
    x * y = KPLocalCover.centralInjection F ζ hζ v
      (KPHilbert.B3 F ζ hζ v a b ^ 4) * (y * x) := by
  have ext_raw : ∀ (r s : KPLocalCover.CubicGL2Raw F ζ hζ v),
      r.g = s.g → r.epsilon = s.epsilon → r = s := by
    rintro ⟨_, _⟩ ⟨_, _⟩ hg he
    cases hg; cases he; rfl
  apply ext_raw
  · simp only [KPLocalCover.mul_g, KPLocalCover.centralInjection_g, one_mul, hx, hy, d_mul]
    rw [mul_comm a b]
  · simp only [KPLocalCover.mul_epsilon, KPLocalCover.centralInjection_epsilon,
      KPLocalCover.centralInjection_g, KPLocalCover.sigmaTwo_one_left, mul_one,
      hx, hy, local_sigma]
    rw [(KPHilbert.B3_laws F ζ hζ v).2.2.1 b a]
    simp [pow_succ, mul_assoc, mul_left_comm, mul_comm]

private theorem amalgamate_tuple (ε : KPAdelicCoverRestrictedProduct.CentralTuples F) :
    KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ
      (KPAdelicCoverRestrictedProduct.centralTupleMap F ζ hζ ε) =
    KPAdelicCoverRestrictedProduct.centralInjection F ζ hζ
      (KPAdelicCoverRestrictedProduct.centralProduct F ε) := by
  let v := KPAdelicCoverRestrictedProduct.distinguishedPlace F
  let δ : KPAdelicCoverRestrictedProduct.CentralTuples F :=
    RestrictedProduct.mulSingle (fun _ => (⊥ : Subgroup (rootsOfUnity 3 F))) v
      (KPAdelicCoverRestrictedProduct.centralProduct F ε)
  have hδ : KPAdelicCoverRestrictedProduct.centralProduct F δ =
      KPAdelicCoverRestrictedProduct.centralProduct F ε := by
    change (∏ᶠ w, δ w) = _
    rw [finprod_eq_single _ v]
    · exact RestrictedProduct.mulSingle_eq_same _ _ _
    · intro w hw
      exact RestrictedProduct.mulSingle_eq_of_ne _ _ hw
  have ht : KPAdelicCoverRestrictedProduct.centralTupleMap F ζ hζ δ =
      KPAdelicCoverRestrictedProduct.localToRestricted F ζ hζ v
        (KPLocalCover.centralInjection F ζ hζ v
          (KPAdelicCoverRestrictedProduct.centralProduct F ε)) := by
    apply RestrictedProduct.ext
    intro w
    by_cases hw : w = v
    · subst w
      change KPLocalCover.centralInjection F ζ hζ v (δ v) = _
      rw [RestrictedProduct.mulSingle_eq_same]
      exact (RestrictedProduct.mulSingle_eq_same _ _ _).symm
    · change KPLocalCover.centralInjection F ζ hζ w (δ w) = _
      rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw]
      rw [map_one]
      exact (RestrictedProduct.mulSingle_eq_of_ne _ _ hw).symm
  change _ = KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ
    (KPAdelicCoverRestrictedProduct.localToRestricted F ζ hζ v _)
  rw [← ht]
  apply div_eq_one.mp
  rw [← map_div, ← map_div]
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨ε / δ, ?_, rfl⟩
  change KPAdelicCoverRestrictedProduct.centralProduct F (ε / δ) = 1
  simp [hδ]

private theorem restricted_twist (a b : Ideles F)
    (r s : KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ)
    (hr : KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ r = diagonalHom F a)
    (hs : KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ s = diagonalHom F b) :
    KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ r *
      KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ s =
    KPAdelicCoverRestrictedProduct.centralInjection F ζ hζ
      (beta3 F ζ hζ (QuotientGroup.mk' _ a) (QuotientGroup.mk' _ b) ^ 4) *
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ s *
        KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ r) := by
  let f := fun v => KPHilbert.B3 F ζ hζ v (ideleEval F v a) (ideleEval F v b)
  have hf : Function.HasFiniteMulSupport f :=
    pairing_finiteSupport F ζ hζ (restrictedClassMap F a) (restrictedClassMap F b)
  let ε : KPAdelicCoverRestrictedProduct.CentralTuples F :=
    ⟨fun v => f v ^ 4, by
      have h := (hf.compl_mem_cofinite)
      filter_upwards [h] with v hv
      change f v ^ 4 = 1
      have hv' : f v = 1 := by simpa [Function.mulSupport] using hv
      simp [hv']⟩
  have he : KPAdelicCoverRestrictedProduct.centralProduct F ε =
      beta3 F ζ hζ (QuotientGroup.mk' _ a) (QuotientGroup.mk' _ b) ^ 4 := by
    change (∏ᶠ v, f v ^ 4) = (∏ᶠ v, f v) ^ 4
    exact (finprod_pow hf 4).symm
  have ht : r * s = KPAdelicCoverRestrictedProduct.centralTupleMap F ζ hζ ε * (s * r) := by
    apply RestrictedProduct.ext
    intro v
    apply local_twist F ζ hζ v (r v) (s v) (ideleEval F v a) (ideleEval F v b)
    · rw [← KPLocalCover.projection_apply,
        ← KPAdelicCoverRestrictedProduct.restrictedProjection_eval, hr, diag_eval]
    · rw [← KPLocalCover.projection_apply,
        ← KPAdelicCoverRestrictedProduct.restrictedProjection_eval, hs, diag_eval]
  rw [← map_mul, ht, map_mul, amalgamate_tuple, he, map_mul]

private theorem central_twist {G : Type*} [Group G] (c d z u v : G)
    (hc : c ∈ Subgroup.center G) (hd : d ∈ Subgroup.center G)
    (hz : z ∈ Subgroup.center G) (h : u * v = z * (v * u)) :
    (c * u) * (d * v) = z * ((d * v) * (c * u)) := by
  have ccomm := Subgroup.mem_center_iff.mp hc
  have dcomm := Subgroup.mem_center_iff.mp hd
  have zcomm := Subgroup.mem_center_iff.mp hz
  calc
    (c * u) * (d * v) = (c * d) * (u * v) := by
      calc
        _ = c * (u * d) * v := by simp only [mul_assoc]
        _ = c * (d * u) * v := by rw [dcomm u]
        _ = _ := by simp only [mul_assoc]
    _ = (c * d) * (z * (v * u)) := by rw [h]
    _ = z * ((d * c) * (v * u)) := by
      rw [← mul_assoc, zcomm (c*d), ccomm d, mul_assoc]
    _ = z * ((d * v) * (c * u)) := by
      calc
        _ = z * (d * (c * v) * u) := by simp only [mul_assoc]
        _ = z * (d * (v * c) * u) := by rw [ccomm v]
        _ = _ := by simp only [mul_assoc]

private theorem pgl_twist (a b : Ideles F)
    (x y : KPAdelicCoverRestrictedProduct.CubicPGL2Adelic F ζ hζ)
    (hx : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ x = diagonalPGL F a)
    (hy : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ y = diagonalPGL F b) :
    x * y = KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ
      (beta3 F ζ hζ (QuotientGroup.mk' _ a) (QuotientGroup.mk' _ b) ^ 4) * (y*x) := by
  obtain ⟨r, hr⟩ := KPAdelicCoverRestrictedProduct.restrictedProjection_surjective F ζ hζ (diagonalHom F a)
  obtain ⟨s, hs⟩ := KPAdelicCoverRestrictedProduct.restrictedProjection_surjective F ζ hζ (diagonalHom F b)
  let u := KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ r)
  let v := KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ s)
  have hu : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ u = diagonalPGL F a := by
    change QuotientGroup.mk' _ (KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ r) = _
    rw [hr]; rfl
  have hv : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ v = diagonalPGL F b := by
    change QuotientGroup.mk' _ (KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ s) = _
    rw [hs]; rfl
  have hcu : x / u ∈ (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ).ker := by
    change KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ (x/u) = 1
    rw [map_div, hx, hu, div_self']
  have hdv : y / v ∈ (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ).ker := by
    change KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ (y/v) = 1
    rw [map_div, hy, hv, div_self']
  have hc := KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ
    ((KPAdelicCoverRestrictedProduct.pglCentralInjection_kernel F ζ hζ).symm ▸ hcu)
  have hd := KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ
    ((KPAdelicCoverRestrictedProduct.pglCentralInjection_kernel F ζ hζ).symm ▸ hdv)
  have hz := KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ
    ⟨beta3 F ζ hζ (QuotientGroup.mk' _ a) (QuotientGroup.mk' _ b) ^ 4, rfl⟩
  have h := congrArg (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ)
    (restricted_twist F ζ hζ a b r s hr hs)
  simp only [map_mul] at h
  have ht := central_twist (x/u) (y/v) _ u v hc hd hz h
  simpa only [div_mul_cancel] using ht

theorem cover_torus_commutator (x y : E F ζ hζ) :
    x * y * x⁻¹ * y⁻¹ = torusCentralInjection F ζ hζ
      (beta3 F ζ hζ
        (QuotientGroup.mk' _ (torusProjection F ζ hζ x))
        (QuotientGroup.mk' _ (torusProjection F ζ hζ y)) ^ 4) := by
  apply Subtype.ext
  apply Prod.ext
  · have h := pgl_twist F ζ hζ x.val.2 y.val.2 x.val.1 y.val.1 x.property y.property
    change x.val.1 * y.val.1 * x.val.1⁻¹ * y.val.1⁻¹ = _
    rw [h]
    simp only [mul_assoc, mul_inv_cancel, mul_one]
    rfl
  · change x.val.2 * y.val.2 * x.val.2⁻¹ * y.val.2⁻¹ = 1
    simp [mul_assoc, mul_left_comm, mul_comm]
end
end DedekindZetaZeroFree.RepresentationTheory.KPGlobalCubicIdelePairingRaw

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.CompletionIdealPowerPullback
section






open scoped NumberField
open IsDedekindDomain HeightOneSpectrum WithZero

namespace DedekindZetaZeroFree.AbelianQuotient

private theorem irreducibleValuedAdicCompletion_eq
    (K : Type) [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (ϖ : v.adicCompletionIntegers K)
    (h : Irreducible ϖ) :
    Valued.v (ϖ : v.adicCompletion K) = exp (-1 : ℤ) := by
  have hv := adicCompletionIntegers.integers (K := K) (v := v)
  have hlt : Valued.v (ϖ : v.adicCompletion K) < 1 := hv.valuation_irreducible_lt_one h
  have hpos : 0 < Valued.v (ϖ : v.adicCompletion K) := hv.valuation_irreducible_pos h
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  have hy_val'' : v.valuation K (algebraMap (𝓞 K) K π) = exp (-1 : ℤ) := by
    rw [valuation_of_algebraMap, hπ]
  have hy_val' : Valued.v
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K) π : v.adicCompletion K) = exp (-1 : ℤ) := by
    rw [algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation']
    exact hy_val''
  have hy_mem : algebraMap (𝓞 K) (v.adicCompletionIntegers K) π ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hunit
    have h1 := hv.isUnit_iff_valuation_eq_one.mp hunit
    rw [show algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
          (algebraMap (𝓞 K) (v.adicCompletionIntegers K) π)
          = (algebraMap (𝓞 K) (v.adicCompletionIntegers K) π : v.adicCompletion K)
          from rfl] at h1
    rw [hy_val'] at h1
    have h2 : (-1 : ℤ) = 0 := exp_inj.mp (h1.trans exp_zero.symm)
    norm_num at h2
  have hmax := hv.maximalIdeal_eq_setOfPred_le_v_algebraMap h
  have hle1 : exp (-1 : ℤ) ≤ Valued.v (ϖ : v.adicCompletion K) := by
    have : algebraMap (𝓞 K) (v.adicCompletionIntegers K) π ∈
        {y : v.adicCompletionIntegers K |
          Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) y) ≤
            Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) ϖ)} := by
      rw [← hmax]
      exact hy_mem
    simpa [hy_val''] using this
  have hle2 : Valued.v (ϖ : v.adicCompletion K) ≤ exp (-1 : ℤ) := by
    have hne : Valued.v (ϖ : v.adicCompletion K) ≠ 0 := ne_of_gt hpos
    have hloglt : log (Valued.v (ϖ : v.adicCompletion K)) < 0 := by
      rw [← exp_lt_one_iff, exp_log hne]
      exact hlt
    have hlogle : log (Valued.v (ϖ : v.adicCompletion K)) ≤ -1 := by omega
    calc Valued.v (ϖ : v.adicCompletion K)
        = exp (log (Valued.v (ϖ : v.adicCompletion K))) := (exp_log hne).symm
      _ ≤ exp (-1 : ℤ) := by rw [exp_le_exp]; exact hlogle
  exact le_antisymm hle2 hle1

theorem completionIdealPowerPullback
    (K : Type) [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (r : 𝓞 K) (n : ℕ) :
    algebraMap (𝓞 K) (v.adicCompletionIntegers K) r ∈
        (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) ^ n ↔
      r ∈ v.asIdeal ^ n := by
  have hv := adicCompletionIntegers.integers (K := K) (v := v)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  have hval : Valued.v (ϖ : v.adicCompletion K) = exp (-1 : ℤ) :=
    irreducibleValuedAdicCompletion_eq K v ϖ hϖ
  have hexp : exp (-1 : ℤ) ^ n = exp (-(n : ℤ)) := by
    rw [← exp_nsmul]
    congr 1
    simp
  have hL : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
        (algebraMap (𝓞 K) (v.adicCompletionIntegers K) r)) = v.intValuation r := by
    rw [show algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
          (algebraMap (𝓞 K) (v.adicCompletionIntegers K) r)
          = (algebraMap (𝓞 K) (v.adicCompletionIntegers K) r : v.adicCompletion K) from rfl,
      algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation',
      valuation_of_algebraMap]
  have hR : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) ϖ) =
      exp (-1 : ℤ) := by
    rw [show algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) ϖ
          = (ϖ : v.adicCompletion K) from rfl]
    exact hval
  rw [← SetLike.mem_coe, hv.maximalIdeal_pow_eq_setOfPred_le_v_algebraMap_pow hϖ n]
  simp only [Set.mem_setOf_eq, hL, hR, hexp]
  exact intValuation_le_pow_iff_mem v r n

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.IntegralRayCongruence
section








open scoped NumberField

namespace DedekindZetaZeroFree.AbelianQuotient

theorem localIntegralRayCongruence
    (K : Type) [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (n : ℕ) (hn : 1 ≤ n) (a : 𝓞 K) (ha : (a : K) ≠ 0) :
    ClassFieldTheory.finitePlaceUnitEmbedding v (Units.mk0 (a : K) ha) ∈
        ClassFieldTheory.rayLocalHigherUnitGroup v n ↔
      a - 1 ∈ v.asIdeal ^ n := by
  rw [ClassFieldTheory.mem_rayLocalHigherUnitGroup_iff_exists_one_add v n hn]
  have himage :
      ((ClassFieldTheory.finitePlaceUnitEmbedding v (Units.mk0 (a : K) ha)) :
        v.adicCompletion K) =
      ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) a) : v.adicCompletion K) := by
    rfl
  constructor
  · rintro ⟨t, ht, heq⟩
    have heq' : algebraMap (𝓞 K) (v.adicCompletionIntegers K) a = 1 + t := by
      apply Subtype.ext
      exact himage.symm.trans heq
    have hsub : algebraMap (𝓞 K) (v.adicCompletionIntegers K) (a - 1) = t := by
      rw [map_sub, map_one, heq']
      ring
    apply (completionIdealPowerPullback K v (a - 1) n).mp
    rw [hsub]
    exact ht
  · intro ha'
    refine ⟨algebraMap (𝓞 K) (v.adicCompletionIntegers K) (a - 1),
      (completionIdealPowerPullback K v (a - 1) n).mpr ha', ?_⟩
    rw [himage]
    congr 1
    rw [map_sub, map_one]
    ring

theorem valuation_le_one_of_localRayCongruence
    (K : Type) [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (n : ℕ) (x : Kˣ)
    (hx : ClassFieldTheory.finitePlaceUnitEmbedding v x ∈
      ClassFieldTheory.rayLocalHigherUnitGroup v n) :
    v.valuation K (x : K) ≤ 1 := by
  obtain ⟨y, hxy, _⟩ :=
    (ClassFieldTheory.mem_rayLocalHigherUnitGroup_iff v n
      (ClassFieldTheory.finitePlaceUnitEmbedding v x)).mp hx
  have hval := congrArg Units.val hxy
  change ((y : v.adicCompletionIntegers K) : v.adicCompletion K) =
    algebraMap K (v.adicCompletion K) (x : K) at hval
  have hmem : algebraMap K (v.adicCompletion K) (x : K) ∈
      v.adicCompletionIntegers K := by
    rw [← hval]
    exact (y : v.adicCompletionIntegers K).property
  have hle := (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers
    (𝓞 K) K v).mp hmem
  change Valued.v ((x : K) : v.adicCompletion K) ≤ 1 at hle
  rwa [IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hle

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.TraceDualIdeal
section






/-
Copyright (c) 2026 The FLT Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project
-/

/-
Mechanical port of `LeanPool/Odlyzko/Theta/TraceDualIdeal.lean` from
https://github.com/LeanPool/lean-pool at commit
`68aa6ee63d20ad76bcc15f595adfc72949991f06` (Lean 4.35.0-rc3), adapted to rc2.
The original copyright and Apache-2.0 license are retained above; the full
license is included in the repository root `LICENSE`.
Only the namespace, imports and module-visibility syntax have been changed.
-/

noncomputable section

open scoped nonZeroDivisors

open NumberField

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

noncomputable def traceDualIdealUnit
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0
    (FractionalIdeal.dual ℤ ℚ
      (I : FractionalIdeal (𝓞 K)⁰ K))
    (FractionalIdeal.dual_ne_zero ℤ ℚ (Units.ne_zero I))

@[simp]
theorem coe_traceDualIdealUnit
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (traceDualIdealUnit K I : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ
        (I : FractionalIdeal (𝓞 K)⁰ K) :=
  rfl

@[simp]
theorem traceDualIdealUnit_traceDualIdealUnit
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    traceDualIdealUnit K (traceDualIdealUnit K I) = I := by
  ext
  simp

theorem coe_traceDualIdealUnit_eq_dual_one_mul_inv
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (traceDualIdealUnit K I : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ
          (1 : FractionalIdeal (𝓞 K)⁰ K) *
        (I : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
  rw [coe_traceDualIdealUnit,
    FractionalIdeal.dual_eq_mul_inv]

theorem absNorm_traceDualIdealUnit
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    FractionalIdeal.absNorm
        (traceDualIdealUnit K I :
          FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.absNorm
          (FractionalIdeal.dual ℤ ℚ
            (1 : FractionalIdeal (𝓞 K)⁰ K)) *
        (FractionalIdeal.absNorm
          (I : FractionalIdeal (𝓞 K)⁰ K))⁻¹ := by
  rw [coe_traceDualIdealUnit_eq_dual_one_mul_inv,
    map_mul, map_inv₀]

theorem absNorm_traceDual_one :
    FractionalIdeal.absNorm
        (FractionalIdeal.dual ℤ ℚ
          (1 : FractionalIdeal (𝓞 K)⁰ K)) =
      ((|(discr K : ℤ)| : ℚ))⁻¹ := by
  have hdifferent :=
    congrArg FractionalIdeal.absNorm
      (coeIdeal_differentIdeal ℤ ℚ K (𝓞 K))
  rw [map_inv₀, FractionalIdeal.coeIdeal_absNorm,
    NumberField.absNorm_differentIdeal K] at hdifferent
  simp_all

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.TraceDualsAndFractionalQuotients
section






/-
https://github.com/LeanPool/lean-pool
Revision: 68aa6ee63d20ad76bcc15f595adfc72949991f06.
-/

noncomputable section

open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.Hecke

variable {F : Type} [Field F] [NumberField F]

def traceDualFractionalIdeal
    (I : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) :
    FractionalIdeal (NumberField.RingOfIntegers F)⁰ F :=
  FractionalIdeal.dual ℤ ℚ I

def codifferentFractionalIdeal (F : Type) [Field F] [NumberField F] :
    FractionalIdeal (NumberField.RingOfIntegers F)⁰ F :=
  traceDualFractionalIdeal (1 : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)

@[reducible] def fractionalIdealQuotient
    (I J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) :=
  I.coeToSubmodule ⧸ J.coeToSubmodule.comap I.coeToSubmodule.subtype

def fractionalIdealQuotientMk
    (I J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) :
    I.coeToSubmodule →ₗ[NumberField.RingOfIntegers F] fractionalIdealQuotient I J :=
  (J.coeToSubmodule.comap I.coeToSubmodule.subtype).mkQ

@[simp] theorem fractionalIdealQuotientMk_zero
    (I J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) :
    fractionalIdealQuotientMk I J 0 = 0 := by
  simp [fractionalIdealQuotientMk]

@[simp] theorem fractionalIdealQuotientMk_add
    (I J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (x y : I.coeToSubmodule) :
    fractionalIdealQuotientMk I J (x + y) =
      fractionalIdealQuotientMk I J x + fractionalIdealQuotientMk I J y := by
  simp [fractionalIdealQuotientMk]

@[simp] theorem fractionalIdealQuotientMk_smul
    (I J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
    (a : NumberField.RingOfIntegers F) (x : I.coeToSubmodule) :
    fractionalIdealQuotientMk I J (a • x) = a • fractionalIdealQuotientMk I J x := by
  simp [fractionalIdealQuotientMk]

theorem fractionalIdealQuotientMk_surjective
    (I J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) :
    Function.Surjective (fractionalIdealQuotientMk I J) := by
  intro y
  exact Submodule.mkQ_surjective _ y

@[simp] theorem fractionalIdealQuotientMk_eq_zero_iff
    (I J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (x : I.coeToSubmodule) :
    fractionalIdealQuotientMk I J x = 0 ↔ (x : F) ∈ J := by
  rw [fractionalIdealQuotientMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap]
  rfl

end DedekindZetaZeroFree.Hecke

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Lattices.TraceIdealDuality
section







/-
Copyright (c) 2026 The FLT Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project
-/

/-
Mechanical port of `LeanPool/Odlyzko/Theta/TraceDualLattice.lean` from
https://github.com/LeanPool/lean-pool at exact commit
`68aa6ee63d20ad76bcc15f595adfc72949991f06` (Lean 4.35.0-rc3), adapted to rc2.
The original copyright and Apache-2.0 license are retained above; the full
license is included in the repository root `LICENSE`.
Changes: local imports, namespace, removal of module-visibility syntax.
-/

noncomputable section

section

open Complex NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

open Classical in

noncomputable def euclideanIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Submodule ℤ (mixedEmbedding.euclidean.mixedSpace K) :=
  ZLattice.comap ℝ (mixedEmbedding.idealLattice K I)
    (mixedEmbedding.euclidean.toMixed K).toLinearMap

open Classical in
instance (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    DiscreteTopology (euclideanIdealLattice K I) := by
  unfold euclideanIdealLattice
  infer_instance

open Classical in
instance (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    IsZLattice ℝ (euclideanIdealLattice K I) := by
  unfold euclideanIdealLattice
  infer_instance

open Classical in
theorem covolume_euclideanIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ZLattice.covolume (euclideanIdealLattice K I) =
      FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) *
        (2⁻¹) ^ nrComplexPlaces K * √|discr K| := by
  rw [euclideanIdealLattice,
    ZLattice.covolume_comap (mixedEmbedding.idealLattice K I)
      MeasureTheory.volume MeasureTheory.volume
      (mixedEmbedding.euclidean.volumePreserving_toMixed K),
    mixedEmbedding.covolume_idealLattice]

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Complex NumberField NumberField.InfinitePlace
open scoped ComplexConjugate

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

open Classical in

noncomputable def mixedTracePairing
    (x y : mixedEmbedding.mixedSpace K) : ℝ :=
  (∑ w : {w : InfinitePlace K // IsReal w}, x.1 w * y.1 w) +
    ∑ w : {w : InfinitePlace K // IsComplex w},
      2 * (x.2 w * y.2 w).re

open Classical in
private theorem sum_embeddings_eq_sum_places (z : K) :
    (∑ φ : K →+* ℂ, φ z) =
      (∑ w : {w : InfinitePlace K // IsReal w},
          ((embedding_of_isReal w.2 z : ℝ) : ℂ)) +
        ∑ w : {w : InfinitePlace K // IsComplex w},
          (w.1.embedding z + conj (w.1.embedding z)) := by
  have hfiber (w : InfinitePlace K) :
      ∑ φ ∈ (Finset.univ.filter fun φ : K →+* ℂ ↦
        InfinitePlace.mk φ = w), φ z =
        if hw : IsReal w then
          w.embedding z
        else
          w.embedding z + conj (w.embedding z) := by
    have hmk (φ : K →+* ℂ) :
        InfinitePlace.mk φ = w ↔
          φ = w.embedding ∨
            ComplexEmbedding.conjugate φ = w.embedding := by
      constructor
      · intro h
        apply mk_eq_iff.mp
        simp_all
      · intro h
        exact (mk_eq_iff.mpr h).trans (mk_embedding w)
    by_cases hw : IsReal w
    · have hconj :
          ComplexEmbedding.conjugate w.embedding = w.embedding :=
        ComplexEmbedding.isReal_iff.mp (isReal_iff.mp hw)
      have hfilter :
          Finset.univ.filter (fun φ : K →+* ℂ ↦
            InfinitePlace.mk φ = w) =
            {w.embedding} := by
        ext φ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        rw [hmk]
        constructor
        · rintro (h | h)
          · simp_all
          · have hc := congrArg ComplexEmbedding.conjugate h
            simpa [hconj] using hc
        · simp_all
      simp_all
    · have hne :
          ComplexEmbedding.conjugate w.embedding ≠ w.embedding := by
        rwa [Ne, ← ComplexEmbedding.isReal_iff, ← isReal_iff]
      have hfilter :
          Finset.univ.filter (fun φ : K →+* ℂ ↦
            InfinitePlace.mk φ = w) =
            {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
        ext φ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        rw [hmk]
        constructor
        · rintro (rfl | h)
          · simp
          · right
            have hc := congrArg ComplexEmbedding.conjugate h
            simpa using hc
        · rintro (rfl | rfl) <;> simp
      simp [hfilter, hne.symm, hw,
        ComplexEmbedding.conjugate_coe_eq]
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk
    (fun φ : K →+* ℂ ↦ φ z)]
  simp_rw [hfiber]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (p := fun w : InfinitePlace K ↦ IsReal w)]
  apply congrArg₂
  · apply Finset.sum_congr rfl
    simp_all
  · rw [Fintype.sum_equiv
      (Equiv.subtypeEquivRight
        (fun w : InfinitePlace K ↦ not_isReal_iff_isComplex))]
    simp_all

open Classical in
theorem mixedTracePairing_mixedEmbedding (x y : K) :
    mixedTracePairing K (mixedEmbedding K x) (mixedEmbedding K y) =
      Algebra.trace ℚ K (x * y) := by
  have hemb :
      (∑ σ : K →ₐ[ℚ] ℂ, σ (x * y)) =
        ∑ φ : K →+* ℂ, φ (x * y) := by
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ)]
    simp
  have htrace :
      ((Algebra.trace ℚ K (x * y) : ℚ) : ℂ) =
        (∑ w : {w : InfinitePlace K // IsReal w},
            ((embedding_of_isReal w.2 (x * y) : ℝ) : ℂ)) +
          ∑ w : {w : InfinitePlace K // IsComplex w},
            (w.1.embedding (x * y) +
              conj (w.1.embedding (x * y))) := by
    rw [← sum_embeddings_eq_sum_places K (x * y), ← hemb]
    exact trace_eq_sum_embeddings
      (K := ℚ) (L := K) (E := ℂ) (x := x * y)
  have hre :
      Algebra.trace ℚ K (x * y) =
        (∑ w : {w : InfinitePlace K // IsReal w},
            embedding_of_isReal w.2 (x * y)) +
          ∑ w : {w : InfinitePlace K // IsComplex w},
            (w.1.embedding (x * y) +
              conj (w.1.embedding (x * y))).re := by
    simpa only [Complex.add_re, Complex.re_sum, Complex.ofReal_re,
      Complex.ratCast_re] using congrArg Complex.re htrace
  have hreal (w : {w : InfinitePlace K // IsReal w}) :
      embedding_of_isReal w.2 (x * y) =
        embedding_of_isReal w.2 x * embedding_of_isReal w.2 y := by simp
  have hcomplex (w : {w : InfinitePlace K // IsComplex w}) :
      (w.1.embedding (x * y) + conj (w.1.embedding (x * y))).re =
        2 * (w.1.embedding x * w.1.embedding y).re := by
    rw [map_mul]
    simp only [Complex.add_re, Complex.conj_re]
    ring
  simp_rw [hreal, hcomplex] at hre
  simpa only [mixedTracePairing, mixedEmbedding.mixedEmbedding_apply_isReal,
    mixedEmbedding.mixedEmbedding_apply_isComplex] using hre.symm

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Complex NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

open Classical in

noncomputable def divideBySqrtTwo : ℂ ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ)
      (Units.mk0 (Real.sqrt 2)⁻¹
        (inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 (by norm_num)))))

open Classical in
@[simp]
theorem divideBySqrtTwo_symm_apply (z : ℂ) :
    divideBySqrtTwo.symm z = Real.sqrt 2 • z := by
  apply divideBySqrtTwo.injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change z = ((Real.sqrt 2)⁻¹ : ℝ) • (Real.sqrt 2 • z)
  simp

open Classical in

noncomputable def unscaleComplexCoordinates :
    ({w : InfinitePlace K // IsComplex w} → ℂ) ≃L[ℝ]
      ({w : InfinitePlace K // IsComplex w} → ℂ) :=
  ContinuousLinearEquiv.piCongrRight fun _ ↦ divideBySqrtTwo

open Classical in

noncomputable def traceToMixed :
    mixedEmbedding.euclidean.mixedSpace K ≃L[ℝ]
      mixedEmbedding.mixedSpace K :=
  (mixedEmbedding.euclidean.toMixed K).trans
    ((ContinuousLinearEquiv.refl ℝ
      ({w : InfinitePlace K // IsReal w} → ℝ)).prodCongr
        (unscaleComplexCoordinates K))

open Classical in

noncomputable def traceEmbedding (x : K) :
    mixedEmbedding.euclidean.mixedSpace K :=
  (traceToMixed K).symm (mixedEmbedding K x)

open Classical in

noncomputable def traceIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Submodule ℤ (mixedEmbedding.euclidean.mixedSpace K) :=
  ZLattice.comap ℝ (mixedEmbedding.idealLattice K I)
    (traceToMixed K).toLinearMap

open Classical in
instance (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    DiscreteTopology (traceIdealLattice K I) := by
  unfold traceIdealLattice
  infer_instance

open Classical in
instance (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    IsZLattice ℝ (traceIdealLattice K I) := by
  unfold traceIdealLattice
  infer_instance

open Classical in
theorem traceEmbedding_mem_traceIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {x : K} :
    traceEmbedding K x ∈ traceIdealLattice K I ↔
      x ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
  change
    traceToMixed K (traceEmbedding K x) ∈
        mixedEmbedding.idealLattice K I ↔ _
  rw [traceEmbedding, ContinuousLinearEquiv.apply_symm_apply,
    mixedEmbedding.mem_idealLattice]
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact (mixedEmbedding_injective K hxy).symm ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

open Classical in
theorem exists_traceEmbedding_eq_of_mem_traceIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {v : mixedEmbedding.euclidean.mixedSpace K}
    (hv : v ∈ traceIdealLattice K I) :
    ∃ x ∈ (I : FractionalIdeal (𝓞 K)⁰ K),
      traceEmbedding K x = v := by
  change traceToMixed K v ∈ mixedEmbedding.idealLattice K I at hv
  rw [mixedEmbedding.mem_idealLattice] at hv
  obtain ⟨x, hx, hvx⟩ := hv
  refine ⟨x, hx, ?_⟩
  apply (traceToMixed K).injective
  rw [traceEmbedding, ContinuousLinearEquiv.apply_symm_apply]
  simp_all

open Classical in

noncomputable def traceConjugation :
    mixedEmbedding.euclidean.mixedSpace K ≃ₗᵢ[ℝ]
      mixedEmbedding.euclidean.mixedSpace K :=
  LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.refl ℝ
      (EuclideanSpace ℝ {w : InfinitePlace K // IsReal w}))
    (LinearIsometryEquiv.piLpCongrRight 2 fun _ ↦ Complex.conjLIE)

open Classical in
@[simp]
theorem traceConjugation_involutive
    (x : mixedEmbedding.euclidean.mixedSpace K) :
    traceConjugation K (traceConjugation K x) = x := by

  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · apply WithLp.ofLp_injective
    funext w
    simp [traceConjugation]

open Classical in
theorem inner_traceEmbedding_traceConjugation (x y : K) :
    inner ℝ (traceEmbedding K x)
        (traceConjugation K (traceEmbedding K y)) =
      Algebra.trace ℚ K (x * y) := by
  rw [← mixedTracePairing_mixedEmbedding K x y]
  suffices
    (∑ w : {w : InfinitePlace K // IsReal w},
        embedding_of_isReal w.2 y * embedding_of_isReal w.2 x) +
      ((∑ w : {w : InfinitePlace K // IsComplex w},
          Real.sqrt 2 * (w.1.embedding y).re *
            (Real.sqrt 2 * (w.1.embedding x).re)) -
        ∑ w : {w : InfinitePlace K // IsComplex w},
          Real.sqrt 2 * (w.1.embedding y).im *
            (Real.sqrt 2 * (w.1.embedding x).im)) =
      (∑ w : {w : InfinitePlace K // IsReal w},
          embedding_of_isReal w.2 x * embedding_of_isReal w.2 y) +
        ∑ w : {w : InfinitePlace K // IsComplex w},
          2 * ((w.1.embedding x).re * (w.1.embedding y).re -
            (w.1.embedding x).im * (w.1.embedding y).im) by

    simpa [traceEmbedding, traceToMixed, unscaleComplexCoordinates,
      mixedEmbedding.euclidean.toMixed, traceConjugation, mixedTracePairing,
      WithLp.prod_inner_apply, PiLp.inner_apply,
      LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.prodCongr_symm, ContinuousLinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.piCongrRight_symm_apply,
      mixedEmbedding.mixedEmbedding_apply_isReal,
      mixedEmbedding.mixedEmbedding_apply_isComplex]
  have hmul (a b : ℝ) :
      Real.sqrt 2 * a * (Real.sqrt 2 * b) = 2 * (a * b) := by grind
  simp_rw [hmul, mul_sub, Finset.sum_sub_distrib]
  grind

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Complex Module NumberField NumberField.InfinitePlace Submodule
open scoped nonZeroDivisors RealInnerProductSpace

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

open Classical in

noncomputable def traceIdealRealBasis
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Basis (Free.ChooseBasisIndex ℤ I) ℝ
      (mixedEmbedding.euclidean.mixedSpace K) :=
  (mixedEmbedding.fractionalIdealLatticeBasis K I).map
    (traceToMixed K).symm.toLinearEquiv

open Classical in
@[simp]
theorem traceIdealRealBasis_apply
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (i : Free.ChooseBasisIndex ℤ I) :
    traceIdealRealBasis K I i =
      traceEmbedding K (basisOfFractionalIdeal K I i) := by
  rw [traceIdealRealBasis, Basis.map_apply,
    mixedEmbedding.fractionalIdealLatticeBasis_apply]
  rfl

open Classical in
theorem span_traceIdealRealBasis
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    span ℤ (Set.range (traceIdealRealBasis K I)) =
      traceIdealLattice K I := by
  rw [traceIdealLattice]
  let eZ :
      mixedEmbedding.euclidean.mixedSpace K ≃ₗ[ℤ]
        mixedEmbedding.mixedSpace K :=
    (traceToMixed K).toLinearEquiv.restrictScalars ℤ
  have hrange :
      Set.range (traceIdealRealBasis K I) =
        eZ.symm '' Set.range
          (mixedEmbedding.fractionalIdealLatticeBasis K I) := by
    ext x
    simp [eZ, traceIdealRealBasis]
  calc
    span ℤ (Set.range (traceIdealRealBasis K I)) =
        (span ℤ
          (Set.range (mixedEmbedding.fractionalIdealLatticeBasis K I))).map
            eZ.symm.toLinearMap := by simp_all
    _ = (mixedEmbedding.idealLattice K I).map
          eZ.symm.toLinearMap := by
      rw [mixedEmbedding.span_idealLatticeBasis]
    _ = ZLattice.comap ℝ (mixedEmbedding.idealLattice K I)
          (traceToMixed K).toLinearMap := by
      change (mixedEmbedding.idealLattice K I).map eZ.symm.toLinearMap =
        (mixedEmbedding.idealLattice K I).comap eZ.toLinearMap
      exact Submodule.map_equiv_eq_comap_symm eZ.symm _

open Classical in
theorem innerDualBasis_traceIdealRealBasis_apply
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (i : Free.ChooseBasisIndex ℤ I) :
    LinearMap.BilinForm.dualBasis
        (innerₗ (mixedEmbedding.euclidean.mixedSpace K))
        innerBilin_nondegenerate (traceIdealRealBasis K I) i =
      traceConjugation K
        (traceEmbedding K
          ((basisOfFractionalIdeal K I).traceDual i)) := by
  have h :
      LinearMap.BilinForm.dualBasis
          (innerₗ (mixedEmbedding.euclidean.mixedSpace K))
          innerBilin_nondegenerate (traceIdealRealBasis K I) =
        fun i ↦ traceConjugation K
          (traceEmbedding K
            ((basisOfFractionalIdeal K I).traceDual i)) := by
    rw [LinearMap.BilinForm.dualBasis_eq_iff]
    intro a b
    rw [traceIdealRealBasis_apply]
    change inner ℝ
      (traceConjugation K
        (traceEmbedding K
          ((basisOfFractionalIdeal K I).traceDual a)))
      (traceEmbedding K (basisOfFractionalIdeal K I b)) = _
    rw [real_inner_comm,
      inner_traceEmbedding_traceConjugation K]
    rw [Module.Basis.trace_mul_traceDual]
    split_ifs <;> norm_num
  exact congrFun h i

open Classical in
theorem span_traceDual_basisOfFractionalIdeal
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    span ℤ (Set.range
        (basisOfFractionalIdeal K I).traceDual) =
      ((traceDualIdealUnit K I :
          FractionalIdeal (𝓞 K)⁰ K) :
        Submodule (𝓞 K) K).restrictScalars ℤ := by
  rw [coe_traceDualIdealUnit,
    FractionalIdeal.coe_dual (A := ℤ) (K := ℚ)
      (Units.ne_zero I)]
  symm
  apply Submodule.traceDual_span_of_basis ℤ
  ext x
  exact (mem_span_basisOfFractionalIdeal K).symm

open Classical in

noncomputable def traceEmbeddingIntLinearMap :
    K →ₗ[ℤ] mixedEmbedding.euclidean.mixedSpace K :=
  ((traceToMixed K).symm.toLinearEquiv.toLinearMap.restrictScalars ℤ).comp
    (mixedEmbedding K).toIntAlgHom.toLinearMap

open Classical in
@[simp]
theorem traceEmbeddingIntLinearMap_apply (x : K) :
    traceEmbeddingIntLinearMap K x = traceEmbedding K x :=
  rfl

open Classical in

noncomputable def conjugateTraceIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Submodule ℤ (mixedEmbedding.euclidean.mixedSpace K) :=
  (traceIdealLattice K I).map
    ((traceConjugation K).toLinearEquiv.restrictScalars ℤ).toLinearMap

open Classical in
theorem map_traceEmbeddingIntLinearMap_fractionalIdeal
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ((I : Submodule (𝓞 K) K).restrictScalars ℤ).map
        (traceEmbeddingIntLinearMap K) =
      traceIdealLattice K I := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (traceEmbedding_mem_traceIdealLattice K I).2 hx
  · intro hv
    obtain ⟨x, hx, hxv⟩ :=
      exists_traceEmbedding_eq_of_mem_traceIdealLattice K I hv
    exact ⟨x, hx, by simpa using hxv⟩

open Classical in
theorem span_conjugate_traceDual_basisOfFractionalIdeal
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    span ℤ (Set.range fun i : Free.ChooseBasisIndex ℤ I ↦
        traceConjugation K
          (traceEmbedding K
            ((basisOfFractionalIdeal K I).traceDual i))) =
      conjugateTraceIdealLattice K (traceDualIdealUnit K I) := by
  let cZ :
      mixedEmbedding.euclidean.mixedSpace K ≃ₗ[ℤ]
      mixedEmbedding.euclidean.mixedSpace K :=
    (traceConjugation K).toLinearEquiv.restrictScalars ℤ
  have hrange :
      Set.range (fun i : Free.ChooseBasisIndex ℤ I ↦
        traceConjugation K
          (traceEmbedding K
            ((basisOfFractionalIdeal K I).traceDual i))) =
        (cZ.toLinearMap.comp (traceEmbeddingIntLinearMap K)) ''
          Set.range (basisOfFractionalIdeal K I).traceDual := by
    ext x
    simp [cZ]
  calc
    span ℤ (Set.range fun i : Free.ChooseBasisIndex ℤ I ↦
        traceConjugation K
          (traceEmbedding K
            ((basisOfFractionalIdeal K I).traceDual i))) =
        (span ℤ (Set.range
          (basisOfFractionalIdeal K I).traceDual)).map
            (cZ.toLinearMap.comp (traceEmbeddingIntLinearMap K)) := by
      rw [hrange, Submodule.map_span]
    _ = (((traceDualIdealUnit K I :
          FractionalIdeal (𝓞 K)⁰ K) :
        Submodule (𝓞 K) K).restrictScalars ℤ).map
            (cZ.toLinearMap.comp (traceEmbeddingIntLinearMap K)) := by
      rw [span_traceDual_basisOfFractionalIdeal]
    _ = conjugateTraceIdealLattice K (traceDualIdealUnit K I) := by
      rw [Submodule.map_comp, map_traceEmbeddingIntLinearMap_fractionalIdeal]
      rfl

open Classical in
theorem dualLattice_traceIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    dualLattice (traceIdealLattice K I) =
      conjugateTraceIdealLattice K (traceDualIdealUnit K I) := by
  rw [dualLattice, ← span_traceIdealRealBasis K I]
  rw [LinearMap.BilinForm.dualSubmodule_span_of_basis
    (innerₗ (mixedEmbedding.euclidean.mixedSpace K))
    innerBilin_nondegenerate (traceIdealRealBasis K I)]
  rw [show Set.range
      (LinearMap.BilinForm.dualBasis
        (innerₗ (mixedEmbedding.euclidean.mixedSpace K))
        innerBilin_nondegenerate (traceIdealRealBasis K I)) =
      Set.range (fun i : Free.ChooseBasisIndex ℤ I ↦
        traceConjugation K
          (traceEmbedding K
            ((basisOfFractionalIdeal K I).traceDual i))) by
    congr 1
    funext i
    exact innerDualBasis_traceIdealRealBasis_apply K I i]
  exact span_conjugate_traceDual_basisOfFractionalIdeal K I

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.UnitFractionalIdealResidueEquivalence
section






noncomputable section

open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.Hecke

variable {F : Type} [Field F] [NumberField F]

theorem residueFractionalIdeal_le_one (m : Ideal (NumberField.RingOfIntegers F)) :
    (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) ≤ 1 := by
  exact FractionalIdeal.coeIdeal_le_one

theorem residueFractionalIdeal_ne_zero_iff (m : Ideal (NumberField.RingOfIntegers F)) :
    (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) ≠ 0 ↔ m ≠ ⊥ := by
  exact FractionalIdeal.coeIdeal_ne_zero

def residueUnitLinearEquiv {F : Type} [Field F] :
    NumberField.RingOfIntegers F ≃ₗ[NumberField.RingOfIntegers F]
      (1 : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F).coeToSubmodule := by
  let f := LinearMap.codRestrict
    (1 : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F).coeToSubmodule
    (Algebra.linearMap (NumberField.RingOfIntegers F) F)
    (FractionalIdeal.coe_mem_one (NumberField.RingOfIntegers F)⁰)
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    have hv : (algebraMap (NumberField.RingOfIntegers F) F) x =
        (algebraMap (NumberField.RingOfIntegers F) F) y :=
      congrArg (fun z : (1 : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F).coeToSubmodule => (z : F)) h
    exact Subtype.ext hv
  · intro x
    obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff
      (NumberField.RingOfIntegers F)⁰).mp x.property
    exact ⟨y, Subtype.ext hy⟩

theorem residueUnitLinearEquiv_map {F : Type} [Field F]
    (m : Ideal (NumberField.RingOfIntegers F)) :
    Submodule.map (residueUnitLinearEquiv (F := F)).toLinearMap m =
      (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F).coeToSubmodule.comap
        (1 : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F).coeToSubmodule.subtype := by
  ext x
  rw [Submodule.mem_map]
  change (∃ y ∈ m, residueUnitLinearEquiv y = x) ↔
    (x : F) ∈ (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
  rw [FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, congrArg Subtype.val h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, Subtype.ext h⟩

def residueFractionalOneEquiv (m : Ideal (NumberField.RingOfIntegers F)) :
    (NumberField.RingOfIntegers F ⧸ m) ≃ₗ[NumberField.RingOfIntegers F]
      fractionalIdealQuotient
        (1 : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
        (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) := by
  exact Submodule.Quotient.equiv m _ residueUnitLinearEquiv (residueUnitLinearEquiv_map m)

@[simp] theorem residueFractionalOneEquiv_apply_mk
    (m : Ideal (NumberField.RingOfIntegers F)) (α : NumberField.RingOfIntegers F) :
    residueFractionalOneEquiv m (Ideal.Quotient.mk m α) =
      fractionalIdealQuotientMk
        (1 : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
        (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
        ⟨algebraMap (NumberField.RingOfIntegers F) F α, FractionalIdeal.coe_mem_one (NumberField.RingOfIntegers F)⁰ α⟩ := by
  rfl

end DedekindZetaZeroFree.Hecke

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.FractionalResidues.IdealRatioEquivalence
section






noncomputable section

open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.Hecke

variable {F : Type} [Field F] [NumberField F]

def idealRatioResidueEquiv
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥)
    (I J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
    (hI : I ≠ 0) (hJI : J ≤ I)
    (hratio : I * (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) = J) :
    fractionalIdealQuotient I J ≃ₗ[NumberField.RingOfIntegers F]
      (NumberField.RingOfIntegers F ⧸ m) := by
  exact (FractionalIdeal.quotientEquiv I J 1
    (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
    (by simpa using hratio) hJI (residueFractionalIdeal_le_one m)
    ((residueFractionalIdeal_ne_zero_iff m).2 hm) hI).trans
    (residueFractionalOneEquiv m).symm

theorem fractionalIdealQuotient_finite_of_ratio
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥)
    (I J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
    (hI : I ≠ 0) (hJI : J ≤ I)
    (hratio : I * (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) = J) :
    Finite (fractionalIdealQuotient I J) := by
  letI : Finite (NumberField.RingOfIntegers F ⧸ m) :=
    m.finiteQuotientOfFreeOfNeBot hm
  exact Finite.of_equiv (NumberField.RingOfIntegers F ⧸ m)
    (idealRatioResidueEquiv m hm I J hI hJI hratio).symm.toEquiv

theorem fractionalIdealQuotient_card_of_ratio
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥)
    (I J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
    (hI : I ≠ 0) (hJI : J ≤ I)
    (hratio : I * (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) = J) :
    Nat.card (fractionalIdealQuotient I J) = Ideal.absNorm m := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (idealRatioResidueEquiv m hm I J hI hJI hratio).toEquiv

end DedekindZetaZeroFree.Hecke

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.FractionalIdealShapeLattice
section






/-
Copyright (c) 2026 The FLT Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project
-/

/-
Extracted from `LeanPool/Odlyzko/CompletedZeta/FractionalShapeTheta.lean`,
https://github.com/LeanPool/lean-pool, pinned commit
`68aa6ee63d20ad76bcc15f595adfc72949991f06` (Lean 4.35.0-rc3), ported to rc2.
The original copyright and Apache-2.0 license are retained above, and the full
license is included in the repository root `LICENSE`.
-/

noncomputable section

section

open Complex Module NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

open Classical in

noncomputable def traceToEuclidean :
    mixedEmbedding.euclidean.mixedSpace K ≃L[ℝ]
      mixedEmbedding.euclidean.mixedSpace K :=
  (traceToMixed K).trans (mixedEmbedding.euclidean.toMixed K).symm

open Classical in
theorem traceIdealLattice_eq_comap_euclideanIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    traceIdealLattice K I =
      ZLattice.comap ℝ (euclideanIdealLattice K I)
        (traceToEuclidean K).toLinearMap := by
  rfl

open Classical in
private theorem divideBySqrtTwo_toLinearMap :
    (divideBySqrtTwo : ℂ ≃L[ℝ] ℂ).toLinearMap =
      (Real.sqrt 2)⁻¹ • LinearMap.id := by
  rfl

open Classical in
private theorem det_divideBySqrtTwo :
    LinearMap.det (divideBySqrtTwo : ℂ ≃L[ℝ] ℂ).toLinearMap = 2⁻¹ := by
  rw [divideBySqrtTwo_toLinearMap, LinearMap.det_smul]
  simp

omit [NumberField K] in
open Classical in
private theorem unscaleComplexCoordinates_toLinearMap :
    (unscaleComplexCoordinates K).toLinearMap =
      LinearMap.pi (fun w ↦
        (divideBySqrtTwo : ℂ ≃L[ℝ] ℂ).toLinearMap.comp
          (LinearMap.proj w)) := by
  apply LinearMap.ext
  intro z
  funext w
  simp [unscaleComplexCoordinates]

open Classical in
private theorem det_unscaleComplexCoordinates :
    LinearMap.det (unscaleComplexCoordinates K).toLinearMap =
      (2⁻¹) ^ nrComplexPlaces K := by
  rw [unscaleComplexCoordinates_toLinearMap, LinearMap.det_pi]
  simp [det_divideBySqrtTwo]

open Classical in
private theorem det_traceToEuclidean :
    LinearMap.det (traceToEuclidean K).toLinearMap =
      (2⁻¹) ^ nrComplexPlaces K := by
  let u :=
    (ContinuousLinearEquiv.refl ℝ
      ({w : InfinitePlace K // IsReal w} → ℝ)).prodCongr
        (unscaleComplexCoordinates K)
  have hmap :
      (traceToEuclidean K).toLinearMap =
        (mixedEmbedding.euclidean.toMixed K).symm.toLinearMap.comp
          (u.toLinearMap.comp
            (mixedEmbedding.euclidean.toMixed K).toLinearMap) := by
    rfl
  rw [hmap]
  rw [show LinearMap.det
      ((mixedEmbedding.euclidean.toMixed K).symm.toLinearMap.comp
        (u.toLinearMap.comp
          (mixedEmbedding.euclidean.toMixed K).toLinearMap)) =
      LinearMap.det u.toLinearMap by
        exact LinearMap.det_conj u.toLinearMap
          (mixedEmbedding.euclidean.toMixed K).symm.toLinearEquiv]
  change LinearMap.det
      (LinearMap.prodMap
        (LinearMap.id (R := ℝ)
          (M := {w : InfinitePlace K // IsReal w} → ℝ))
        (unscaleComplexCoordinates K).toLinearMap) = _
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul,
    det_unscaleComplexCoordinates]

open Classical in
theorem covolume_comap_continuousLinearEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : MeasureTheory.Measure E) [MeasureTheory.Measure.IsAddHaarMeasure μ]
    (e : E ≃L[ℝ] E) :
    ZLattice.covolume
        (ZLattice.comap ℝ L e.toLinearMap) μ =
      |LinearMap.det e.toLinearMap|⁻¹ *
        ZLattice.covolume L μ := by
  let b := Free.chooseBasis ℤ L
  have hfund :
      ZSpan.fundamentalDomain
          ((b.ofZLatticeComap ℝ L e.toLinearEquiv).ofZLatticeBasis
            ℝ (ZLattice.comap ℝ L e.toLinearMap)) =
        e ⁻¹'
          ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L) := by
    rw [← e.image_symm_eq_preimage, ← e.symm.coe_toLinearEquiv,
      ZSpan.map_fundamentalDomain]
    congr 1
    ext
    simp
  have hmeasure :
      μ (e ⁻¹' ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) =
        ENNReal.ofReal |(LinearMap.det e.toLinearMap)⁻¹| *
          μ (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) := by
    exact MeasureTheory.Measure.addHaar_preimage_linearMap
      μ (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero _
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _
      μ
      (ZLattice.isAddFundamentalDomain
        (b.ofZLatticeComap ℝ L e.toLinearEquiv)
        μ),
    ZLattice.covolume_eq_measure_fundamentalDomain L
      μ (ZLattice.isAddFundamentalDomain b μ),
    hfund, MeasureTheory.measureReal_def,
    MeasureTheory.measureReal_def,
    hmeasure,
    ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  simp

open Classical in
theorem covolume_traceIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ZLattice.covolume (traceIdealLattice K I) =
      FractionalIdeal.absNorm
          (I : FractionalIdeal (𝓞 K)⁰ K) *
        √|discr K| := by
  rw [traceIdealLattice_eq_comap_euclideanIdealLattice K I,
    covolume_comap_continuousLinearEquiv
      (euclideanIdealLattice K I) MeasureTheory.volume
      (traceToEuclidean K),
    det_traceToEuclidean,
    covolume_euclideanIdealLattice]
  have hpos : 0 < (2⁻¹ : ℝ) ^ nrComplexPlaces K := by positivity
  grind

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Complex NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

open mixedEmbedding

variable (K : Type*) [Field K] [NumberField K]

open Classical in

noncomputable def radialMixedSpaceUnit
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    (mixedSpace K)ˣ where
  val := mixedSpaceOfRealSpace q
  inv := mixedSpaceOfRealSpace fun w ↦ (q w)⁻¹
  val_inv := by
    rw [mixedSpaceOfRealSpace_apply, mixedSpaceOfRealSpace_apply]
    apply Prod.ext
    · funext w
      simp [hq w.1]
    · funext w
      simp_all
  inv_val := by
    rw [mixedSpaceOfRealSpace_apply, mixedSpaceOfRealSpace_apply]
    apply Prod.ext
    · funext w
      simp [hq w.1]
    · funext w
      simp_all

omit [NumberField K] in
open Classical in
@[simp]
theorem radialMixedSpaceUnit_val
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    (radialMixedSpaceUnit K q hq : mixedSpace K) =
      mixedSpaceOfRealSpace q :=
  rfl

open Classical in

noncomputable def traceRadialScale
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    mixedEmbedding.euclidean.mixedSpace K ≃L[ℝ]
      mixedEmbedding.euclidean.mixedSpace K :=
  ((traceToMixed K).toLinearEquiv.trans
      ((radialMixedSpaceUnit K q hq).mulLeftLinearEquiv ℝ (mixedSpace K))).trans
    (traceToMixed K).symm.toLinearEquiv |>.toContinuousLinearEquiv

open Classical in
theorem traceToMixed_traceRadialScale
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (v : mixedEmbedding.euclidean.mixedSpace K) :
    traceToMixed K (traceRadialScale K q hq v) =
      mixedSpaceOfRealSpace q * traceToMixed K v := by
  rw [traceRadialScale]
  simp

open Classical in
theorem inner_traceRadialScale
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (v z : mixedEmbedding.euclidean.mixedSpace K) :
    inner ℝ (traceRadialScale K q hq v) z =
      inner ℝ v (traceRadialScale K q hq z) := by
  suffices
    (∑ w : {w : InfinitePlace K // IsReal w},
        (WithLp.fst z).ofLp w * (q w.1 * (WithLp.fst v).ofLp w)) +
      ∑ w : {w : InfinitePlace K // IsComplex w},
        (((WithLp.snd z).ofLp w).re *
            (Real.sqrt 2 *
              (q w.1 * divideBySqrtTwo ((WithLp.snd v).ofLp w)).re) +
          ((WithLp.snd z).ofLp w).im *
            (Real.sqrt 2 *
              (q w.1 * divideBySqrtTwo ((WithLp.snd v).ofLp w)).im)) =
      (∑ w : {w : InfinitePlace K // IsReal w},
          q w.1 * (WithLp.fst z).ofLp w * (WithLp.fst v).ofLp w) +
        ∑ w : {w : InfinitePlace K // IsComplex w},
          (Real.sqrt 2 *
              (q w.1 * divideBySqrtTwo ((WithLp.snd z).ofLp w)).re *
              ((WithLp.snd v).ofLp w).re +
            Real.sqrt 2 *
              (q w.1 * divideBySqrtTwo ((WithLp.snd z).ofLp w)).im *
              ((WithLp.snd v).ofLp w).im) by
    simpa [traceRadialScale, traceToMixed, unscaleComplexCoordinates,
      mixedEmbedding.euclidean.toMixed, mixedSpaceOfRealSpace_apply,
      radialMixedSpaceUnit, WithLp.prod_inner_apply, PiLp.inner_apply,
      LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.prodCongr_symm, ContinuousLinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.piCongrRight_symm_apply]
  apply congrArg₂ (· + ·)
  · grind
  · apply Finset.sum_congr rfl
    intro w _
    simp [divideBySqrtTwo]
    ring

open Classical in
theorem traceRadialScale_symm_apply
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (v : mixedEmbedding.euclidean.mixedSpace K) :
    (traceRadialScale K q hq).symm v =
      traceRadialScale K (fun w ↦ (q w)⁻¹)
        (fun w ↦ inv_ne_zero (hq w)) v := by
  apply (traceToMixed K).injective
  rw [traceToMixed_traceRadialScale]
  have h := traceToMixed_traceRadialScale K q hq
    ((traceRadialScale K q hq).symm v)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  rw [mixedSpaceOfRealSpace_apply]
  apply Prod.ext
  · funext w
    have hw := congrFun (congrArg Prod.fst h) w
    change (traceToMixed K ((traceRadialScale K q hq).symm v)).1 w =
      (q w.1)⁻¹ * (traceToMixed K v).1 w
    change (traceToMixed K v).1 w =
      q w.1 * (traceToMixed K ((traceRadialScale K q hq).symm v)).1 w at hw
    rw [hw]
    simp_all
  · funext w
    have hw := congrFun (congrArg Prod.snd h) w
    change (traceToMixed K ((traceRadialScale K q hq).symm v)).2 w =
      ((↑((q w.1)⁻¹) : ℂ) * (traceToMixed K v).2 w)
    change (traceToMixed K v).2 w =
      (q w.1 : ℂ) *
        (traceToMixed K ((traceRadialScale K q hq).symm v)).2 w at hw
    rw [hw]
    simp_all

open Classical in
theorem traceConjugation_traceRadialScale
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (v : mixedEmbedding.euclidean.mixedSpace K) :
    traceConjugation K (traceRadialScale K q hq v) =
      traceRadialScale K q hq (traceConjugation K v) := by
  suffices
    (fun w ↦ (Real.sqrt 2 : ℂ) *
        ((q w.1 : ℂ) *
          starRingEnd ℂ (divideBySqrtTwo ((WithLp.snd v).ofLp w)))) =
      (ContinuousLinearEquiv.piCongrRight
        (fun _ ↦ divideBySqrtTwo)).symm
          ((fun w ↦ (q w.1 : ℂ)) *
            (ContinuousLinearEquiv.piCongrRight
              (fun _ ↦ divideBySqrtTwo))
                (fun w ↦ starRingEnd ℂ ((WithLp.snd v).ofLp w))) by
    simpa [traceConjugation, traceRadialScale, traceToMixed,
      unscaleComplexCoordinates, mixedEmbedding.euclidean.toMixed,
      mixedSpaceOfRealSpace_apply, radialMixedSpaceUnit,
      LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.prodCongr_symm, ContinuousLinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.piCongrRight_symm_apply]
  funext w
  rw [ContinuousLinearEquiv.piCongrRight_symm_apply,
    divideBySqrtTwo_symm_apply]
  simp [divideBySqrtTwo]

open Classical in

noncomputable def shapeIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    Submodule ℤ (mixedEmbedding.euclidean.mixedSpace K) :=
  ZLattice.comap ℝ (traceIdealLattice K I)
    (traceRadialScale K q hq).symm.toLinearMap

open Classical in
instance
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    DiscreteTopology (shapeIdealLattice K I q hq) := by
  unfold shapeIdealLattice
  infer_instance

open Classical in
instance
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    IsZLattice ℝ (shapeIdealLattice K I q hq) := by
  unfold shapeIdealLattice
  infer_instance

open Classical in

noncomputable def conjugateShapeIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    Submodule ℤ (mixedEmbedding.euclidean.mixedSpace K) :=
  (shapeIdealLattice K I q hq).map
    ((traceConjugation K).toLinearEquiv.restrictScalars ℤ).toLinearMap

open Classical in
theorem mem_conjugateShapeIdealLattice_iff
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (v : mixedEmbedding.euclidean.mixedSpace K) :
    v ∈ conjugateShapeIdealLattice K I q hq ↔
      traceConjugation K v ∈ shapeIdealLattice K I q hq := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hv
    refine ⟨traceConjugation K v, hv, ?_⟩
    simp

open Classical in
theorem mem_conjugateTraceIdealLattice_iff
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (v : mixedEmbedding.euclidean.mixedSpace K) :
    v ∈ conjugateTraceIdealLattice K I ↔
      traceConjugation K v ∈ traceIdealLattice K I := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hv
    refine ⟨traceConjugation K v, hv, ?_⟩
    simp

open Classical in
theorem mem_dualLattice_shapeIdealLattice_iff
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (v : mixedEmbedding.euclidean.mixedSpace K) :
    v ∈ dualLattice (shapeIdealLattice K I q hq) ↔
      traceRadialScale K q hq v ∈ dualLattice (traceIdealLattice K I) := by
  rw [mem_dualLattice_iff, mem_dualLattice_iff]
  constructor
  · intro hv x
    have hx :
        traceRadialScale K q hq (x : mixedEmbedding.euclidean.mixedSpace K) ∈
          shapeIdealLattice K I q hq := by
      change
        (traceRadialScale K q hq).symm
            (traceRadialScale K q hq
              (x : mixedEmbedding.euclidean.mixedSpace K)) ∈
          traceIdealLattice K I
      simp
    obtain ⟨n, hn⟩ := hv
      ⟨traceRadialScale K q hq
        (x : mixedEmbedding.euclidean.mixedSpace K), hx⟩
    exact ⟨n, (inner_traceRadialScale K q hq v x).trans hn⟩
  · intro hv z
    have hz :
        (traceRadialScale K q hq).symm
            (z : mixedEmbedding.euclidean.mixedSpace K) ∈
          traceIdealLattice K I :=
      z.prop
    obtain ⟨n, hn⟩ := hv
      ⟨(traceRadialScale K q hq).symm
        (z : mixedEmbedding.euclidean.mixedSpace K), hz⟩
    refine ⟨n, ?_⟩
    rw [inner_traceRadialScale K q hq,
      ContinuousLinearEquiv.apply_symm_apply] at hn
    simp_all

open Classical in
theorem dualLattice_shapeIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    dualLattice (shapeIdealLattice K I q hq) =
      conjugateShapeIdealLattice K (traceDualIdealUnit K I)
        (fun w ↦ (q w)⁻¹) (fun w ↦ inv_ne_zero (hq w)) := by
  ext v
  rw [mem_dualLattice_shapeIdealLattice_iff,
    dualLattice_traceIdealLattice,
    mem_conjugateTraceIdealLattice_iff,
    mem_conjugateShapeIdealLattice_iff]
  change
    traceConjugation K (traceRadialScale K q hq v) ∈
        traceIdealLattice K (traceDualIdealUnit K I) ↔
      (traceRadialScale K (fun w ↦ (q w)⁻¹)
        (fun w ↦ inv_ne_zero (hq w))).symm (traceConjugation K v) ∈
        traceIdealLattice K (traceDualIdealUnit K I)
  rw [traceRadialScale_symm_apply,
    traceConjugation_traceRadialScale]
  simp

open Classical in
theorem traceRadialScale_traceEmbedding_mem_shapeIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) (x : K) :
    traceRadialScale K q hq (traceEmbedding K x) ∈
        shapeIdealLattice K I q hq ↔
      x ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
  change
    (traceRadialScale K q hq).symm
        (traceRadialScale K q hq (traceEmbedding K x)) ∈
          traceIdealLattice K I ↔ _
  rw [ContinuousLinearEquiv.symm_apply_apply,
    traceEmbedding_mem_traceIdealLattice]

open Classical in
theorem dualLatticeTheta_shapeIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    dualLatticeTheta (shapeIdealLattice K I q hq) Real.pi =
      latticeTheta
        (shapeIdealLattice K (traceDualIdealUnit K I)
          (fun w ↦ (q w)⁻¹) (fun w ↦ inv_ne_zero (hq w))) Real.pi := by
  rw [dualLatticeTheta, dualLattice_shapeIdealLattice,
    conjugateShapeIdealLattice]
  exact latticeTheta_map_linearIsometryEquiv
    (shapeIdealLattice K (traceDualIdealUnit K I)
      (fun w ↦ (q w)⁻¹) (fun w ↦ inv_ne_zero (hq w)))
    (traceConjugation K) Real.pi

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Complex Module NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

open mixedEmbedding

variable (K : Type*) [Field K] [NumberField K]

omit [NumberField K] in
open Classical in
private theorem radialMixedSpaceUnit_toLinearMap
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    ((radialMixedSpaceUnit K q hq).mulLeftLinearEquiv ℝ
        (mixedSpace K)).toLinearMap =
      LinearMap.prodMap
        (LinearMap.pi (fun w ↦
          (q w.1 • LinearMap.id).comp (LinearMap.proj w)))
        (LinearMap.pi (fun w ↦
          (q w.1 • LinearMap.id).comp (LinearMap.proj w))) := by
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · funext w
    simp [radialMixedSpaceUnit, mixedSpaceOfRealSpace_apply]
  · funext w
    simp [radialMixedSpaceUnit, mixedSpaceOfRealSpace_apply]

open Classical in
theorem det_radialMixedSpaceUnit
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    LinearMap.det
        ((radialMixedSpaceUnit K q hq).mulLeftLinearEquiv ℝ
          (mixedSpace K)).toLinearMap =
      (∏ w : {w : InfinitePlace K // IsReal w}, q w.1) *
        ∏ w : {w : InfinitePlace K // IsComplex w}, (q w.1) ^ 2 := by
  rw [radialMixedSpaceUnit_toLinearMap,
    LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi]
  simp [LinearMap.det_smul]

open Classical in
theorem det_traceRadialScale
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    LinearMap.det (traceRadialScale K q hq).toLinearMap =
      (∏ w : {w : InfinitePlace K // IsReal w}, q w.1) *
        ∏ w : {w : InfinitePlace K // IsComplex w}, (q w.1) ^ 2 := by
  let r :=
    ((radialMixedSpaceUnit K q hq).mulLeftLinearEquiv ℝ
      (mixedSpace K)).toLinearMap
  have hdet :
      LinearMap.det (traceRadialScale K q hq).toLinearMap =
        LinearMap.det r := by
    exact LinearMap.det_conj r (traceToMixed K).symm.toLinearEquiv
  rw [hdet]
  exact det_radialMixedSpaceUnit K q hq

open Classical in
theorem covolume_shapeIdealLattice
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    ZLattice.covolume (shapeIdealLattice K I q hq) =
      |(∏ w : {w : InfinitePlace K // IsReal w}, q w.1) *
        ∏ w : {w : InfinitePlace K // IsComplex w}, (q w.1) ^ 2| *
        (FractionalIdeal.absNorm
          (I : FractionalIdeal (𝓞 K)⁰ K) * √|discr K|) := by
  have hsymm :
      LinearMap.det (traceRadialScale K q hq).symm.toLinearMap =
        (LinearMap.det (traceRadialScale K q hq).toLinearMap)⁻¹ :=
    LinearEquiv.det_coe_symm (traceRadialScale K q hq).toLinearEquiv
  rw [shapeIdealLattice,
    covolume_comap_continuousLinearEquiv
      (traceIdealLattice K I) MeasureTheory.volume
      (traceRadialScale K q hq).symm,
    hsymm,
    det_traceRadialScale, abs_inv, inv_inv,
    covolume_traceIdealLattice]

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Complex NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

open Classical in

noncomputable def fractionalIdealElementShapeMap
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (x : ↥((I : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K)) :
    shapeIdealLattice K I q hq :=
  ⟨traceRadialScale K q hq (traceEmbedding K (x : K)),
    (traceRadialScale_traceEmbedding_mem_shapeIdealLattice
      K I q hq _).2 x.prop⟩

open Classical in
theorem fractionalIdealElementShapeMap_bijective
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    Function.Bijective (fractionalIdealElementShapeMap K I q hq) := by
  constructor
  · intro x y hxy
    have htrace :
        traceEmbedding K (x : K) = traceEmbedding K (y : K) :=
      (traceRadialScale K q hq).injective (congrArg Subtype.val hxy)
    apply Subtype.ext
    apply mixedEmbedding_injective K
    simpa [traceEmbedding] using congrArg (traceToMixed K) htrace
  · intro v
    have hv :
        (traceRadialScale K q hq).symm
            (v : mixedEmbedding.euclidean.mixedSpace K) ∈
          traceIdealLattice K I :=
      v.prop
    obtain ⟨x, hx, hxv⟩ :=
      exists_traceEmbedding_eq_of_mem_traceIdealLattice K I hv
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    change traceRadialScale K q hq (traceEmbedding K x) = v
    simp_all

open Classical in

noncomputable def fractionalIdealElementShapeEquiv
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    ↥((I : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K) ≃ shapeIdealLattice K I q hq :=
  Equiv.ofBijective (fractionalIdealElementShapeMap K I q hq)
    (fractionalIdealElementShapeMap_bijective K I q hq)

open Classical in
@[simp]
theorem fractionalIdealElementShapeEquiv_coe
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (x : ↥((I : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K)) :
    ((fractionalIdealElementShapeEquiv K I q hq x :
        shapeIdealLattice K I q hq) :
      mixedEmbedding.euclidean.mixedSpace K) =
      traceRadialScale K q hq (traceEmbedding K (x : K)) :=
  rfl

open Classical in

noncomputable def fractionalShapeIdealTheta
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) : ℂ :=
  latticeTheta (shapeIdealLattice K I q hq) Real.pi

open Classical in
theorem fractionalShapeIdealTheta_poissonSummation
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    fractionalShapeIdealTheta K I q hq =
      (Real.toNNReal
        (ZLattice.covolume (shapeIdealLattice K I q hq)))⁻¹ •
        fractionalShapeIdealTheta K (traceDualIdealUnit K I)
          (fun w ↦ (q w)⁻¹) (fun w ↦ inv_ne_zero (hq w)) := by
  rw [fractionalShapeIdealTheta,
    latticeGaussian_poissonSummation
      (shapeIdealLattice K I q hq) Real.pi_pos]
  have hpi : ((Real.pi : ℂ) / Real.pi) = 1 := by simp
  have hparam : Real.pi ^ 2 / Real.pi = Real.pi := by grind
  rw [hpi, one_cpow, one_mul, hparam,
    dualLatticeTheta_shapeIdealLattice]
  rfl

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

end
