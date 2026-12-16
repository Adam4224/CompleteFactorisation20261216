-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0268
public import DZ436.P0260
public import DZ436.P0266
public import DZ436.P0246

@[expose] public section

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.TamePolarizationsAndTwistedCoinvariants
section









noncomputable section

namespace DedekindZetaZeroFree.KPTameJacquetBruhatTests.Raw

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

run_cmd Lean.Elab.Command.liftTermElabM do
  let name := ``DedekindZetaZeroFree.KPTameJacquetBruhatTests.Raw.weylHL
  let info ← Lean.getConstInfo name
  let _ ← Lean.Meta.mkCongrSimpForConst? name
    (info.levelParams.map Lean.Level.param)
  pure ()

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

run_cmd Lean.Elab.Command.liftTermElabM do
  let _ ← Lean.Meta.getEqnsFor?
    ``DedekindZetaZeroFree.KPTameJacquetBruhatTests.Raw.jacquetIntegrand
  pure ()

def HasStableValue (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (π : (LocalField F q)ˣ) (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (μ : Measure (LocalField F q)) (a : ActualCover F ζ hζ q)
    (f : scalarSections F ζ hζ q S P hP ε) (z : ℂ) : Prop :=
  ∃ r₀ : ℕ, ∀ r ≥ r₀,
    IntegrableOn (jacquetIntegrand F ζ hζ q S P hP ε ψ a f)
      (expandingBall F q π r) μ ∧
    (∫ x in expandingBall F q π r,
      jacquetIntegrand F ζ hζ q S P hP ε ψ a f x ∂μ) = z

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

end DedekindZetaZeroFree.KPTameJacquetBruhatTests.Raw

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.TameStableWhittakerIntegrals
section






section
noncomputable section
set_option maxHeartbeats 2000000
namespace DedekindZetaZeroFree.KPTameJacquetBruhatTests.Stabilization
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open Raw

private theorem scalar_root_invariant
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (f : scalarSections F ζ hζ q S P hP ε)
    (x : LocalField F q) (g : ActualCover F ζ hζ q) :
    f.val (KPPGLLocalCover.N F ζ hζ (Sum.inr q) x * g) = f.val g := by
  let n := S.borel.upperRoot (Multiplicative.ofAdd x)
  have hn : n ∈ (HL F ζ hζ q S P).comap S.borel.retract := by
    change S.heisenberg.π (S.borel.retract n) ∈ P.L
    rw [S.borel.retract_upperRoot, map_one]
    exact P.L.one_mem
  let b : BL F ζ hζ q S P := ⟨n, ⟨n, hn, rfl⟩⟩
  have he : (b : ActualCover F ζ hζ q) = KPPGLLocalCover.N F ζ hζ (Sum.inr q) x :=
    (S.openCell P).upper_eq x
  have hr : retractL F ζ hζ q S P b = 1 := by
    apply Subtype.ext
    change S.borel.retract (inBorel F ζ hζ q S P b) = 1
    have hb : inBorel F ζ hζ q S P b = n := rfl
    rw [hb, S.borel.retract_upperRoot]
  have hc : chi F ζ hζ q S P hP ε b = 1 := by
    unfold chi
    rw [hr]
    cases ε <;> simp [chiH, normPower, localAbs, residueCardinality]
  rw [← he, f.property.1, hc, one_mul]

private theorem scalar_borel_root_invariant
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (f : scalarSections F ζ hζ q S P hP ε)
    (x : LocalField F q) (b : S.borel.B) :
    f.val (b.val * KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) = f.val b.val := by
  obtain ⟨s, hs⟩ := S.borel.borel_decomposition b
  let h := S.borel.retract b
  have ht := KPJacquetOpenCellSections.torus_conjugates_upperRoot_ratio F ζ hζ q
    (KPAdelicCoverRestrictedProduct.depth F ζ hζ q)
    (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q) h x
  have he : (S.borel.torus h : ActualCover F ζ hζ q) = h.val := S.torus_full h
  have hn : (S.borel.upperRoot s : ActualCover F ζ hζ q) =
      KPPGLLocalCover.N F ζ hζ (Sum.inr q) (Multiplicative.toAdd s) :=
    (S.openCell P).upper_eq _
  have hcomm : (S.borel.upperRoot s : ActualCover F ζ hζ q) *
      KPPGLLocalCover.N F ζ hζ (Sum.inr q) x =
      KPPGLLocalCover.N F ζ hζ (Sum.inr q) x * (S.borel.upperRoot s : ActualCover F ζ hζ q) := by
    rw [hn, ← KPPGLLocalCover.N_add, ← KPPGLLocalCover.N_add, add_comm]
  have hb : b.val = h.val * (S.borel.upperRoot s : ActualCover F ζ hζ q) := by
    exact congrArg Subtype.val hs |>.trans (by
      change (S.borel.torus h : ActualCover F ζ hζ q) * _ = _
      rw [he])
  change h.val * KPPGLLocalCover.N F ζ hζ (Sum.inr q) x * h.val⁻¹ =
    KPPGLLocalCover.N F ζ hζ (Sum.inr q) _ at ht
  have ht' := congrArg (fun g : ActualCover F ζ hζ q => g * h.val) ht
  simp only [mul_assoc, inv_mul_cancel, mul_one] at ht'
  rw [hb, mul_assoc, hcomm, ← mul_assoc, ht', mul_assoc]
  exact scalar_root_invariant F ζ hζ q S P hP ε f _ _

theorem scalar_tail_translation
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P)
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (ε : Sign) (u : (LocalField F q)ˣ)
    (f : scalarSections F ζ hζ q S P hP ε) (t : LocalField F q) :
    ∃ R : ℕ, ∀ x : LocalField F q, x ∉ expandingBall F q π R →
      f.val (KPPGLLocalCover.A F ζ hζ (Sum.inr q) u *
        KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) (x + t)) =
      f.val (KPPGLLocalCover.A F ζ hζ (Sum.inr q) u *
        KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) := by
  classical
  let d := scalarAction F ζ hζ q S P hP ε
    (KPPGLLocalCover.N F ζ hζ (Sum.inr q) t) f - f
  obtain ⟨J, hJ⟩ := d.property.2
  have hd (b : S.borel.B) : d.val b.val = 0 := by
    change f.val (b.val * KPPGLLocalCover.N F ζ hζ (Sum.inr q) t) - f.val b.val = 0
    rw [scalar_borel_root_invariant F ζ hζ q S P hP ε f, sub_self]
  have hL := (KPPGLLocalCover.finite_lifts_continuous F ζ hζ q
    (KPAdelicCoverRestrictedProduct.depth F ζ hζ q)
    (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).2.1
  have hn : {y : LocalField F q |
      KPPGLLocalCover.LowerN F ζ hζ (Sum.inr q) y ∈ J} ∈ nhds 0 := by
    apply hL.continuousAt.preimage_mem_nhds
    have hz : KPPGLLocalCover.LowerN F ζ hζ (Sum.inr q) 0 = 1 :=
      (KPLocalSmoothRepresentation.lowerRoot F ζ hζ q).map_one
    rw [hz]
    exact J.isOpen.mem_nhds J.one_mem
  obtain ⟨e, he, heJ⟩ := Metric.mem_nhds_iff.mp hn
  have hlarge : ∀ x : LocalField F q, e⁻¹ < ‖x‖ →
      d.val (KPPGLLocalCover.A F ζ hζ (Sum.inr q) u *
        KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) = 0 := by
    intro x hx
    have hx0 : x ≠ 0 := by
      intro h
      simp [h] at hx
      linarith [inv_pos.mpr he]
    have hxi : ‖x⁻¹‖ < e := by
      rw [norm_inv]
      exact (inv_lt_comm₀ (norm_pos_iff.mpr hx0) he).mpr hx
    let g := KPPGLLocalCover.A F ζ hζ (Sum.inr q) u *
      KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
      KPPGLLocalCover.N F ζ hζ (Sum.inr q) x
    let A := KubotaRankTwo.d (LocalField F q) u 1 *
      KPStandardLocalRootLifts.weylSwap (LocalField F q) *
      KubotaRankTwo.n (LocalField F q) x
    have hA : Matrix.ProjGenLinGroup.mk A =
        KPLocalSmoothRepresentation.projection F ζ hζ q g := by
      change Matrix.ProjGenLinGroup.mk (_ * _ * _) = _
      simp only [map_mul]
      rfl
    have hdelta : g ∈ KPJacquetBruhatCharts.delta F ζ hζ q := by
      refine ⟨A, hA, ?_⟩
      simpa [A, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
        KPStandardLocalRootLifts.weylSwap, KubotaRankTwo.n,
        Matrix.GeneralLinearGroup.mkOfDetNeZero] using hx0
    have hc : KPJacquetBruhatCharts.deltaCoordinate F ζ hζ q ⟨g, hdelta⟩ = x⁻¹ := by
      rw [KPJacquetBruhatCharts.deltaCoordinate_eq F ζ hζ q _ A hA]
      simp [A, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
        KPStandardLocalRootLifts.weylSwap, KubotaRankTwo.n,
        Matrix.GeneralLinearGroup.mkOfDetNeZero, one_div]
    let b := (KPJacquetBruhatCharts.deltaInverse F ζ hζ q ⟨g, hdelta⟩).1
    have hb : b.val * KPPGLLocalCover.LowerN F ζ hζ (Sum.inr q) x⁻¹ = g := by
      change (g * (KPPGLLocalCover.LowerN F ζ hζ (Sum.inr q)
        (KPJacquetBruhatCharts.deltaCoordinate F ζ hζ q ⟨g, hdelta⟩))⁻¹) * _ = g
      rw [hc, inv_mul_cancel_right]
    have hj := hJ (KPPGLLocalCover.LowerN F ζ hζ (Sum.inr q) x⁻¹)
      (heJ (by simpa only [Metric.mem_ball, dist_zero_right] using hxi))
    have hv := congrFun hj b.val
    change d.val (b.val * KPPGLLocalCover.LowerN F ζ hζ (Sum.inr q) x⁻¹) = d.val b.val at hv
    rw [hb] at hv
    exact hv.trans (hd ⟨b.val, S.borel_eq.symm ▸ b.property⟩)
  have hv : valuation (LocalField F q) (π : LocalField F q) < 1 := by
    apply (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)).toOrderIso.lt_iff_lt.mp
    change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) <
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q) 1
    rw [hπ, map_one]
    norm_num
  have hp : ‖(π : LocalField F q)‖ < 1 := by
    have hh := not_le.mpr hv
    rw [← map_one (valuation (LocalField F q)), ← Valuation.Compatible.vle_iff_le] at hh
    change ¬ Valued.v (1 : LocalField F q) ≤ Valued.v (π : LocalField F q) at hh
    rw [← Valued.toNormedField.norm_le_iff] at hh
    simpa using not_le.mp hh
  have hp0 : 0 < ‖(π : LocalField F q)‖ := norm_pos_iff.mpr π.ne_zero
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_inv₀ hp0 |>.mpr hp)).eventually
      (Filter.eventually_ge_atTop e⁻¹))
  refine ⟨R, ?_⟩
  intro x hx
  have hnorm : ‖(π : LocalField F q)‖⁻¹ ^ R < ‖x‖ := by
    by_contra h
    apply hx
    let a : LocalField F q := ((π ^ R : (LocalField F q)ˣ) : LocalField F q)⁻¹
    have ha : a ≠ 0 := inv_ne_zero (π ^ R).ne_zero
    have hn : ‖a‖ = ‖(π : LocalField F q)‖⁻¹ ^ R := by
      simp [a, norm_inv, norm_pow, inv_pow]
    refine ⟨⟨x / a, ?_⟩, (mul_div_cancel₀ x ha).symm⟩
    rw [Valuation.mem_integer_iff, ← map_one (valuation (LocalField F q)),
      ← Valuation.Compatible.vle_iff_le]
    change Valued.v (x / a) ≤ Valued.v (1 : LocalField F q)
    rw [← Valued.toNormedField.norm_le_iff, norm_one, norm_div,
      div_le_one (norm_pos_iff.mpr ha), hn]
    exact not_lt.mp h
  have hz := hlarge x ((hR R le_rfl).trans_lt hnorm)
  change f.val ((_ * _ * KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) *
    KPPGLLocalCover.N F ζ hζ (Sum.inr q) t) - f.val _ = 0 at hz
  rw [mul_assoc, ← KPPGLLocalCover.N_add] at hz
  exact sub_eq_zero.mp hz

end DedekindZetaZeroFree.KPTameJacquetBruhatTests.Stabilization

end

end

section
noncomputable section
namespace DedekindZetaZeroFree.KPTameJacquetBruhatTests.Stabilization
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries Raw

variable (F : Type) [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F))

private theorem valuation_norm_le (x y : LocalField F q) :
    valuation (LocalField F q) x ≤ valuation (LocalField F q) y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [← Valuation.Compatible.vle_iff_le]
  change Valued.v x ≤ Valued.v y ↔ _
  exact (Valued.toNormedField.norm_le_iff).symm

private theorem expandingBall_norm (π : (LocalField F q)ˣ) (r : ℕ) (x : LocalField F q) :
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

private theorem eventually_mem_ball (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (t : LocalField F q) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, t ∈ expandingBall F q π r := by
  have hv : valuation (LocalField F q) (π : LocalField F q) < 1 := by
    apply (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)).toOrderIso.lt_iff_lt.mp
    change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) <
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q) 1
    rw [hπ, map_one]
    norm_num
  have hn : ‖(π : LocalField F q)‖ < 1 := by
    have hh := not_le.mpr hv
    rw [← map_one (valuation (LocalField F q)), valuation_norm_le] at hh
    simpa using not_le.mp hh
  have hp : 0 < ‖(π : LocalField F q)‖ := norm_pos_iff.mpr π.ne_zero
  have ht := tendsto_pow_atTop_atTop_of_one_lt (one_lt_inv₀ hp |>.mpr hn)
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.mp (ht.eventually (Filter.eventually_ge_atTop ‖t‖))
  exact ⟨r₀, fun r hr => (expandingBall_norm F q π r t).mpr (hr₀ r hr)⟩

private theorem ball_translate (π : (LocalField F q)ˣ) (r : ℕ)
    (t : LocalField F q) (ht : t ∈ expandingBall F q π r) :
    (fun x => x + t) ⁻¹' expandingBall F q π r = expandingBall F q π r := by
  ext x
  simp only [Set.mem_preimage, expandingBall_norm] at *
  constructor
  · intro hx
    have h := IsUltrametricDist.norm_add_le_max (x + t) (-t)
    simpa using h.trans (max_le hx (by simpa using ht))
  · intro hx
    exact (IsUltrametricDist.norm_add_le_max x t).trans (max_le hx ht)

theorem shell_vanishing_of_tail_translation
    (F : Type) [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F))
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (hconductor : HasConductorIntegers F q ψ)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (φ : LocalField F q → ℂ)
    (hint : ∀ r : ℕ,
      IntegrableOn (fun x => φ x * (ψ (Multiplicative.ofAdd (-x)) : ℂ))
        (expandingBall F q π r) μ)
    (htail : ∀ t : LocalField F q, ∃ R : ℕ,
      ∀ x : LocalField F q, x ∉ expandingBall F q π R → φ (x + t) = φ x) :
    ∃ R : ℕ, ∀ r ≥ R,
      (∫ x in expandingBall F q π (r + 1) \ expandingBall F q π r,
        φ x * (ψ (Multiplicative.ofAdd (-x)) : ℂ) ∂μ) = 0 := by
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
  let t : LocalField F q := -((o : LocalField F q) * (π : LocalField F q)⁻¹)
  have hc : (ψ (Multiplicative.ofAdd (-t)) : ℂ) ≠ 1 := by
    intro h
    apply ho
    apply Units.ext
    simpa [t] using h
  obtain ⟨R, hR⟩ := htail t
  obtain ⟨T, hT⟩ := eventually_mem_ball F q π hπ t
  have hn : 1 ≤ ‖(π : LocalField F q)‖⁻¹ := by
    have hh := not_le.mpr hv
    rw [← map_one (valuation (LocalField F q)), valuation_norm_le] at hh
    have hp : 0 < ‖(π : LocalField F q)‖ := norm_pos_iff.mpr π.ne_zero
    exact le_of_lt (one_lt_inv₀ hp |>.mpr (by simpa using not_le.mp hh))
  have hmeas : ∀ r, MeasurableSet (expandingBall F q π r) := by
    intro r
    have hset : expandingBall F q π r =
        (fun x : LocalField F q => ‖x‖) ⁻¹' Set.Iic (‖(π : LocalField F q)‖⁻¹ ^ r) := by
      ext x
      exact expandingBall_norm F q π r x
    rw [hset]
    exact measurableSet_Iic.preimage (by fun_prop)
  refine ⟨max R T, ?_⟩
  intro r hr
  have hRr : R ≤ r := (le_max_left _ _).trans hr
  have hTr : T ≤ r := (le_max_right _ _).trans hr
  have hsub : expandingBall F q π R ⊆ expandingBall F q π r := by
    intro x hx
    rw [expandingBall_norm] at hx ⊢
    exact hx.trans (pow_le_pow_right₀ hn hRr)
  let shell := expandingBall F q π (r + 1) \ expandingBall F q π r
  let g := fun x : LocalField F q => φ x * (ψ (Multiplicative.ofAdd (-x)) : ℂ)
  have hs : (fun x => x + t) ⁻¹' shell = shell := by
    dsimp [shell]
    rw [ball_translate F q π (r + 1) t (hT _ (by omega)),
      ball_translate F q π r t (hT _ hTr)]
  have he : ∀ x ∈ shell, g (x + t) = (ψ (Multiplicative.ofAdd (-t)) : ℂ) * g x := by
    intro x hx
    have hφ := hR x (fun h => hx.2 (hsub h))
    have hψ : (ψ (Multiplicative.ofAdd (-(x+t))) : ℂ) =
        (ψ (Multiplicative.ofAdd (-x)) : ℂ) * (ψ (Multiplicative.ofAdd (-t)) : ℂ) := by
      rw [← Units.val_mul, ← map_mul]
      congr 2
      change -(x+t) = -x + -t
      abel
    change φ (x+t) * (ψ (Multiplicative.ofAdd (-(x+t))) : ℂ) = _
    rw [hφ, hψ]
    change _ = (ψ (Multiplicative.ofAdd (-t)) : ℂ) * (φ x * (ψ (Multiplicative.ofAdd (-x)) : ℂ))
    ring
  have hp := measurePreserving_add_right μ t
  have hm := (Homeomorph.addRight t : LocalField F q ≃ₜ LocalField F q).measurableEmbedding
  have hi := hp.setIntegral_preimage_emb hm g shell
  rw [hs] at hi
  have heq : (∫ x in shell, g (x + t) ∂μ) =
      (ψ (Multiplicative.ofAdd (-t)) : ℂ) * (∫ x in shell, g x ∂μ) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun ((hmeas _).diff (hmeas _)) he
  have hz : ((ψ (Multiplicative.ofAdd (-t)) : ℂ) - 1) *
      (∫ x in shell, g x ∂μ) = 0 := by
    rw [sub_mul, one_mul, ← heq, hi, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hc)

end DedekindZetaZeroFree.KPTameJacquetBruhatTests.Stabilization

end

end

section
noncomputable section
namespace DedekindZetaZeroFree.KPTameJacquetBruhatTests.Stabilization
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries Raw

private theorem pi_mem_integer
    (F : Type) [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F))
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
    (π : LocalField F q) ∈ (valuation (LocalField F q)).integer := by
  have hv : valuation (LocalField F q) (π : LocalField F q) < 1 := by
    apply (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)).toOrderIso.lt_iff_lt.mp
    change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) <
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q) 1
    rw [hπ, map_one]
    norm_num
  exact (Valuation.mem_integer_iff (valuation (LocalField F q)) (π : LocalField F q)).mpr
    (le_of_lt hv)

private theorem ball_subset_succ
    (F : Type) [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F))
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (r : ℕ) : expandingBall F q π r ⊆ expandingBall F q π (r + 1) := by
  have hπO := pi_mem_integer F q π hπ
  rintro x ⟨o, rfl⟩
  refine ⟨⟨(π : LocalField F q) * (o : LocalField F q),
    (valuation (LocalField F q)).integer.mul_mem hπO o.2⟩, ?_⟩
  have hval : ((π ^ (r + 1) : (LocalField F q)ˣ) : LocalField F q) =
      ((π ^ r : (LocalField F q)ˣ) : LocalField F q) * (π : LocalField F q) := by
    rw [pow_succ, Units.val_mul]
  rw [hval]
  field_simp

private theorem ball_measurable
    (F : Type) [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F))
    (π : (LocalField F q)ˣ) (r : ℕ) :
    MeasurableSet (expandingBall F q π r) := by
  have hset : expandingBall F q π r =
      (fun x : LocalField F q =>
        ((π ^ r : (LocalField F q)ˣ) : LocalField F q) * x) ⁻¹' (𝒪[LocalField F q]) := by
    ext x
    constructor
    · rintro ⟨o, rfl⟩
      simp only [Set.mem_preimage]
      have : ((π ^ r : (LocalField F q)ˣ) : LocalField F q) *
          (((π ^ r : (LocalField F q)ˣ) : LocalField F q)⁻¹ * (o : LocalField F q)) =
          (o : LocalField F q) := by
        field_simp
      rw [this]
      exact o.2
    · intro hx
      exact ⟨⟨_, hx⟩, by field_simp⟩
  rw [hset]
  exact MeasurableSet.preimage (valuation (LocalField F q)).isOpen_integer.measurableSet
    (measurable_const.mul measurable_id)

theorem integrals_stabilize_of_shell_vanishing
    (F : Type) [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F))
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (μ : Measure (LocalField F q)) (g : LocalField F q → ℂ)
    (hint : ∀ r : ℕ, IntegrableOn g (expandingBall F q π r) μ)
    (hvan : ∃ R : ℕ, ∀ r ≥ R,
      (∫ x in expandingBall F q π (r + 1) \ expandingBall F q π r, g x ∂μ) = 0) :
    ∃ z : ℂ, ∃ R : ℕ, ∀ r ≥ R,
      IntegrableOn g (expandingBall F q π r) μ ∧
      (∫ x in expandingBall F q π r, g x ∂μ) = z := by
  obtain ⟨R, hR⟩ := hvan
  refine ⟨∫ x in expandingBall F q π R, g x ∂μ, R, ?_⟩

  have key : ∀ k : ℕ,
      (∫ x in expandingBall F q π (R + k), g x ∂μ) =
        ∫ x in expandingBall F q π R, g x ∂μ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsd := setIntegral_sdiff (ball_measurable F q π (R + k))
        (hint (R + k + 1)) (ball_subset_succ F q π hπ (R + k))
      have hz : (∫ x in expandingBall F q π (R + k + 1) \ expandingBall F q π (R + k),
          g x ∂μ) = 0 := hR (R + k) (Nat.le_add_right R k)
      rw [hz] at hsd
      have heq : (∫ x in expandingBall F q π (R + k + 1), g x ∂μ) =
          ∫ x in expandingBall F q π (R + k), g x ∂μ := sub_eq_zero.mp hsd.symm
      rw [Nat.add_succ, heq, ih]
  intro r hr
  refine ⟨hint r, ?_⟩
  rw [← Nat.add_sub_of_le hr]
  exact key (r - R)

end DedekindZetaZeroFree.KPTameJacquetBruhatTests.Stabilization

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

private theorem stable_unique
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

private theorem stable_add
    (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (π : (LocalField F q)ˣ) (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (μ : Measure (LocalField F q)) (a : ActualCover F ζ hζ q)
    (f g : scalarSections F ζ hζ q S P hP ε) (z z' : ℂ)
    (hf : HasStableValue F ζ hζ q S P hP ε π ψ μ a f z)
    (hg : HasStableValue F ζ hζ q S P hP ε π ψ μ a g z') :
    HasStableValue F ζ hζ q S P hP ε π ψ μ a (f + g) (z + z') := by
  have he : jacquetIntegrand F ζ hζ q S P hP ε ψ a (f + g) =
      jacquetIntegrand F ζ hζ q S P hP ε ψ a f +
        jacquetIntegrand F ζ hζ q S P hP ε ψ a g := by
    funext x
    simp [jacquetIntegrand.eq_1, add_mul]
  obtain ⟨r₀, hr⟩ := hf
  obtain ⟨s₀, hs⟩ := hg
  refine ⟨max r₀ s₀, ?_⟩
  intro r hrr
  obtain ⟨hfi, hfv⟩ := hr r ((le_max_left _ _).trans hrr)
  obtain ⟨hgi, hgv⟩ := hs r ((le_max_right _ _).trans hrr)
  rw [he]
  exact ⟨hfi.add hgi, by simp only [Pi.add_apply]; rw [integral_add hfi hgi, hfv, hgv]⟩

private theorem stable_smul
    (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (π : (LocalField F q)ˣ) (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (μ : Measure (LocalField F q)) (a : ActualCover F ζ hζ q)
    (f : scalarSections F ζ hζ q S P hP ε) (z c : ℂ)
    (hf : HasStableValue F ζ hζ q S P hP ε π ψ μ a f z) :
    HasStableValue F ζ hζ q S P hP ε π ψ μ a (c • f) (c * z) := by
  have he : jacquetIntegrand F ζ hζ q S P hP ε ψ a (c • f) =
      fun x => c * jacquetIntegrand F ζ hζ q S P hP ε ψ a f x := by
    funext x
    simp [jacquetIntegrand.eq_1, mul_assoc]
  obtain ⟨r₀, hr⟩ := hf
  refine ⟨r₀, ?_⟩
  intro r hrr
  obtain ⟨hint, hval⟩ := hr r hrr
  rw [he]
  exact ⟨hint.const_mul _, by rw [integral_const_mul, hval]⟩

private theorem valuation_norm_le (x y : LocalField F q) :
    valuation (LocalField F q) x ≤ valuation (LocalField F q) y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [← Valuation.Compatible.vle_iff_le]
  change Valued.v x ≤ Valued.v y ↔ _
  exact (Valued.toNormedField.norm_le_iff).symm

private theorem expandingBall_norm (π : (LocalField F q)ˣ) (r : ℕ) (x : LocalField F q) :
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

private theorem eventually_mem_ball (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (t : LocalField F q) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, t ∈ expandingBall F q π r := by
  have hv : valuation (LocalField F q) (π : LocalField F q) < 1 := by
    apply (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)).toOrderIso.lt_iff_lt.mp
    change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) <
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q) 1
    rw [hπ, map_one]
    norm_num
  have hn : ‖(π : LocalField F q)‖ < 1 := by
    have hh := not_le.mpr hv
    rw [← map_one (valuation (LocalField F q)), valuation_norm_le] at hh
    simpa using not_le.mp hh
  have hp : 0 < ‖(π : LocalField F q)‖ := norm_pos_iff.mpr π.ne_zero
  have ht := tendsto_pow_atTop_atTop_of_one_lt (one_lt_inv₀ hp |>.mpr hn)
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.mp (ht.eventually (Filter.eventually_ge_atTop ‖t‖))
  exact ⟨r₀, fun r hr => (expandingBall_norm F q π r t).mpr (hr₀ r hr)⟩

private theorem ball_translate (π : (LocalField F q)ˣ) (r : ℕ)
    (t : LocalField F q) (ht : t ∈ expandingBall F q π r) :
    (fun x => x + t) ⁻¹' expandingBall F q π r = expandingBall F q π r := by
  ext x
  simp only [Set.mem_preimage, expandingBall_norm] at *
  constructor
  · intro hx
    have h := IsUltrametricDist.norm_add_le_max (x + t) (-t)
    simpa using h.trans (max_le hx (by simpa using ht))
  · intro hx
    exact (IsUltrametricDist.norm_add_le_max x t).trans (max_le hx ht)

private theorem integrand_root
    (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (ψ : Multiplicative (LocalField F q) →* ℂˣ) (a : ActualCover F ζ hζ q)
    (f : scalarSections F ζ hζ q S P hP ε) (t x : LocalField F q) :
    jacquetIntegrand F ζ hζ q S P hP ε ψ a
      (scalarAction F ζ hζ q S P hP ε
        (KPLocalSmoothRepresentation.upperRoot F ζ hζ q (Multiplicative.ofAdd t)) f) x =
    (ψ (Multiplicative.ofAdd t) : ℂ) *
      jacquetIntegrand F ζ hζ q S P hP ε ψ a f (x + t) := by
  change f.val ((a * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
    KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) *
    KPPGLLocalCover.N F ζ hζ (Sum.inr q) t) *
    (ψ (Multiplicative.ofAdd (-x)) : ℂ) = _
  rw [mul_assoc, ← KPPGLLocalCover.N_add]
  have he : (ψ (Multiplicative.ofAdd (-x)) : ℂ) =
      (ψ (Multiplicative.ofAdd t) : ℂ) * (ψ (Multiplicative.ofAdd (-(x+t))) : ℂ) := by
    rw [← Units.val_mul, ← map_mul]
    congr 2
    change -x = t + -(x+t)
    abel
  rw [he]
  simp only [jacquetIntegrand.eq_1]
  ring

private theorem stable_root
    (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (a : ActualCover F ζ hζ q) (f : scalarSections F ζ hζ q S P hP ε)
    (t : Multiplicative (LocalField F q)) (z : ℂ)
    (hz : HasStableValue F ζ hζ q S P hP ε π ψ μ a f z) :
    HasStableValue F ζ hζ q S P hP ε π ψ μ a
      (scalarAction F ζ hζ q S P hP ε (KPLocalSmoothRepresentation.upperRoot F ζ hζ q t) f)
      ((ψ t : ℂ) * z) := by
  obtain ⟨r₀, hr₀⟩ := hz
  obtain ⟨s₀, hs₀⟩ := eventually_mem_ball F q π hπ (Multiplicative.toAdd t)
  refine ⟨max r₀ s₀, ?_⟩
  intro r hr
  obtain ⟨hfi, hfv⟩ := hr₀ r ((le_max_left _ _).trans hr)
  have hball := ball_translate F q π r (Multiplicative.toAdd t) (hs₀ r ((le_max_right _ _).trans hr))
  have he : jacquetIntegrand F ζ hζ q S P hP ε ψ a
      (scalarAction F ζ hζ q S P hP ε (KPLocalSmoothRepresentation.upperRoot F ζ hζ q t) f) =
      fun x => (ψ t : ℂ) * jacquetIntegrand F ζ hζ q S P hP ε ψ a f (x + Multiplicative.toAdd t) := by
    funext x
    exact integrand_root F ζ hζ q S P hP ε ψ a f (Multiplicative.toAdd t) x
  have hp := measurePreserving_add_right μ (Multiplicative.toAdd t)
  have hm := (Homeomorph.addRight (Multiplicative.toAdd t) : LocalField F q ≃ₜ LocalField F q).measurableEmbedding
  have hi := (hp.integrableOn_comp_preimage hm).mpr hfi
  have hv := hp.setIntegral_preimage_emb hm (jacquetIntegrand F ζ hζ q S P hP ε ψ a f) (expandingBall F q π r)
  rw [hball] at hi hv
  rw [he]
  exact ⟨hi.const_mul _, by rw [integral_const_mul, hv, hfv]⟩

private theorem family_of_stable_values
    (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (π : (LocalField F q)ˣ) (ψ : Multiplicative (LocalField F q) →* ℂˣ)
    (μ : Measure (LocalField F q))
    (hex : ∀ j f, ∃ z, HasStableValue F ζ hζ q S P hP ε π ψ μ
      (eta F ζ hζ q π j) f z)
    (hroot : ∀ j t f z,
      HasStableValue F ζ hζ q S P hP ε π ψ μ (eta F ζ hζ q π j) f z →
      HasStableValue F ζ hζ q S P hP ε π ψ μ (eta F ζ hζ q π j)
        (scalarAction F ζ hζ q S P hP ε (KPLocalSmoothRepresentation.upperRoot F ζ hζ q t) f)
        ((ψ t : ℂ) * z)) :
    ∃ L : Fin 3 → whittakerSpace F ζ hζ q S P hP ε ψ,
      ∀ j f, HasStableValue F ζ hζ q S P hP ε π ψ μ
        (eta F ζ hζ q π j) f ((L j).val f) := by
  classical
  let value := fun j f => (hex j f).choose
  have hv : ∀ j f, HasStableValue F ζ hζ q S P hP ε π ψ μ
      (eta F ζ hζ q π j) f (value j f) := fun j f => (hex j f).choose_spec
  let lm : Fin 3 → scalarSections F ζ hζ q S P hP ε →ₗ[ℂ] ℂ := fun j =>
    { toFun := value j
      map_add' := fun f g => stable_unique F ζ hζ q S P hP ε π ψ μ _ _
        (hv j (f + g)) (stable_add F ζ hζ q S P hP ε π ψ μ _ f g _ _ (hv j f) (hv j g))
      map_smul' := fun c f => stable_unique F ζ hζ q S P hP ε π ψ μ _ _
        (hv j (c • f)) (stable_smul F ζ hζ q S P hP ε π ψ μ _ f _ c (hv j f)) }
  refine ⟨fun j => ⟨lm j, ?_⟩, hv⟩
  intro t f
  exact stable_unique F ζ hζ q S P hP ε π ψ μ _ _
    (hv j _) (hroot j t f _ (hv j f))

theorem scalar_section_continuous
    (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (f : scalarSections F ζ hζ q S P hP ε) : Continuous f.val := by
  obtain ⟨J, hJ⟩ := f.property.2
  have hf : IsLocallyConstant f.val := by
    rw [IsLocallyConstant.iff_exists_open]
    intro g
    refine ⟨{x | g⁻¹ * x ∈ J},
      J.isOpen.preimage (continuous_const.mul continuous_id), ?_, ?_⟩
    · simpa using J.one_mem
    · intro x hx
      have he := congrFun (hJ (g⁻¹ * x) hx) g
      simpa only [rightTranslationRepresentation_apply, mul_inv_cancel_left] using he
  exact hf.continuous

theorem expanding_ball_compact (π : (LocalField F q)ˣ) (r : ℕ) :
    IsCompact (expandingBall F q π r) := by
  let a : LocalField F q := ((π ^ r : (LocalField F q)ˣ) : LocalField F q)⁻¹
  have ha : a ≠ 0 := inv_ne_zero (π ^ r).ne_zero
  have he : expandingBall F q π r =
      {x | valuation (LocalField F q) x ≤ valuation (LocalField F q) a} := by
    ext x
    constructor
    · rintro ⟨o, rfl⟩
      change valuation (LocalField F q) (a * o) ≤ valuation (LocalField F q) a
      rw [map_mul]
      exact mul_le_of_le_one_right (show 0 ≤ valuation (LocalField F q) a from bot_le)
        o.property
    · intro hx
      have ho : valuation (LocalField F q) (a⁻¹ * x) ≤ 1 := by
        rw [map_mul, map_inv₀]
        exact (inv_mul_le_one₀ ((valuation (LocalField F q)).pos_iff.mpr ha)).mpr hx
      exact ⟨⟨a⁻¹ * x, ho⟩, by dsimp [a]; simp [ha]⟩
  rw [he]
  exact IsNonarchimedeanLocalField.isCompact_closedBall _ _

theorem jacquet_integrable_on_expanding_ball
    (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign)
    (π : (LocalField F q)ˣ)
    (ψ : Multiplicative (LocalField F q) →* ℂˣ) (hψ : Continuous ψ)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (a : ActualCover F ζ hζ q) (f : scalarSections F ζ hζ q S P hP ε) (r : ℕ) :
    IntegrableOn (jacquetIntegrand F ζ hζ q S P hP ε ψ a f)
      (expandingBall F q π r) μ := by
  have hN : Continuous (KPPGLLocalCover.N F ζ hζ (Sum.inr q)) :=
    (KPPGLLocalCover.finite_lifts_continuous F ζ hζ q _
      (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).1
  have hf : Continuous (fun x : LocalField F q =>
      f.val (a * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) x)) :=
    (scalar_section_continuous F ζ hζ q S P hP ε f).comp
      (continuous_const.mul hN)
  have hc : Continuous (fun x : LocalField F q =>
      (ψ (Multiplicative.ofAdd (-x)) : ℂ)) :=
    Units.continuous_val.comp (hψ.comp (continuous_ofAdd.comp continuous_neg))
  exact (hf.mul hc).continuousOn.integrableOn_compact (expanding_ball_compact F q π r)

theorem stable_whittaker_family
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
    ∃ L : Fin 3 → whittakerSpace F ζ hζ q S P hP ε ψ,
      ∀ j f, HasStableValue F ζ hζ q S P hP ε π ψ μ
        (eta F ζ hζ q π j) f ((L j).val f) := by
  apply family_of_stable_values F ζ hζ q S P hP ε π ψ μ
  · intro j f
    have hint := jacquet_integrable_on_expanding_ball F ζ hζ q S P hP ε π ψ hψ μ
      (eta F ζ hζ q π j) f
    have htail := Stabilization.scalar_tail_translation F ζ hζ q S P hP htame
      π hπ ε (π ^ j.val) f
    have hvan := Stabilization.shell_vanishing_of_tail_translation F q π hπ ψ
      hconductor μ
      (fun x => f.val (eta F ζ hζ q π j * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) x)) hint htail
    exact Stabilization.integrals_stabilize_of_shell_vanishing F q π hπ μ
      (jacquetIntegrand F ζ hζ q S P hP ε ψ (eta F ζ hζ q π j) f) hint hvan
  · intro j t f z hz
    exact stable_root F ζ hζ q S P hP ε π hπ ψ μ _ f t z hz

end DedekindZetaZeroFree.KPTameJacquetBruhatTests

end

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Tame.BruhatSupportUniformizerClasses
section






section

noncomputable section
namespace DedekindZetaZeroFree.KPTameJacquetBruhatTests.BruhatGeometry

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open Raw

 def vm (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Kˣ →* Multiplicative (ZMod 3) where
  toFun y := Multiplicative.ofAdd (KPCubicExpansion.valuationExponent K y : ZMod 3)
  map_one' := by simp [KPCubicExpansion.valuationExponent]
  map_mul' y z := by
    change (KPCubicExpansion.valuationExponent K (y*z) : ZMod 3) = _ + _
    change (KPCubicExpansion.valuationExponent K (y*z) : ZMod 3) =
      (KPCubicExpansion.valuationExponent K y : ZMod 3) +
      (KPCubicExpansion.valuationExponent K z : ZMod 3)
    rw [KPCubicExpansion.valuationExponent_mul, Int.cast_add]
private lemma vm_cube (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : CubicCharacters.cubes Kˣ ≤ (vm K).ker := by
  rintro y ⟨z, rfl⟩
  change (KPCubicExpansion.valuationExponent K (z ^ 3) : ZMod 3) = 0
  rw [← zpow_natCast z 3, KPCubicExpansion.valuationExponent_zpow, Int.cast_mul]
  change (3 : ZMod 3) * _ = 0
  rw [show (3 : ZMod 3) = 0 from rfl, zero_mul]
private lemma unit_class_vm (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (u : Kˣ)
    (hu : QuotientGroup.mk' (CubicCharacters.cubes Kˣ) u ∈ KPTameValuationCoordinates.unitCubeClasses K) :
    (KPCubicExpansion.valuationExponent K u : ZMod 3) = 0 := by
  let φ := QuotientGroup.lift (CubicCharacters.cubes Kˣ) (vm K) (vm_cube K)
  have hh : KPTameValuationCoordinates.unitCubeClasses K ≤ φ.ker := by
    apply Subgroup.map_le_iff_le_comap.mpr
    apply sup_le
    · rintro y ⟨z, rfl⟩
      change (KPCubicExpansion.valuationExponent K (KPRamifiedBeta.unitsInclusion K z) : ZMod 3) = 0
      rw [show KPRamifiedBeta.unitsInclusion K z = Units.map (𝒪[K]).subtype.toMonoidHom z from rfl,
        KPCubicExpansion.valuationExponent_unit]
      rfl
    · intro y hy
      change φ (QuotientGroup.mk' (CubicCharacters.cubes Kˣ) y) = 1
      exact vm_cube K hy
  exact hh hu

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)

private lemma coord_vm (hP : IsTamePolarization F ζ hζ q S P) (b : BL F ζ hζ q S P) :
    (KPCubicExpansion.valuationExponent (LocalField F q)
      (S.borel.coordinate (retractL F ζ hζ q S P b)) : ZMod 3) = 0 := by
  apply unit_class_vm
  change QuotientGroup.mk (S.borel.coordinate (retractL F ζ hζ q S P b)) ∈ _
  rw [← S.cube_class, ← hP]
  exact ⟨S.heisenberg.π (retractL F ζ hζ q S P b),
    (retractL F ζ hζ q S P b).property, rfl⟩

set_option maxHeartbeats 1000000 in

theorem bruhat_support_index_eq
    (hP : IsTamePolarization F ζ hζ q S P)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F q m)
    (i j : Fin 3) (x : LocalField F q)
    (hg : eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
      KPPGLLocalCover.N F ζ hζ (Sum.inr q) x ∈
        bruhatSupport F ζ hζ q S P π j m) :
    i = j := by
  obtain ⟨b, k, hk, hg⟩ := hg
  obtain ⟨k, rfl⟩ := hk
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
  have hp := congrArg S.borel.projection hg
  simp only [map_mul, pb] at hp
  have pa (l : Fin 3) : S.borel.projection (eta F ζ hζ q π l) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d (LocalField F q) (π ^ l.val) 1) :=
    (S.openCell P).projection_eq _
  have pw : S.borel.projection (KPPGLLocalCover.W F ζ hζ (Sum.inr q)) =
      Matrix.ProjGenLinGroup.mk (KPStandardLocalRootLifts.weylSwap (LocalField F q)) :=
    (S.openCell P).projection_eq _
  have pn : S.borel.projection (KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n (LocalField F q) x) :=
    (S.openCell P).projection_eq _
  have pk : S.borel.projection (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPLocalCover.sectionMap F ζ hζ (Sum.inr q) k.val)) = Matrix.ProjGenLinGroup.mk k.val :=
    (S.openCell P).projection_eq _
  rw [pa, pa, pw, pn, pk, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul] at hp
  obtain ⟨c, hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hp
  have h10 := congrArg (fun g : GL (Fin 2) (LocalField F q) => (g : Matrix (Fin 2) (Fin 2) (LocalField F q)) 1 0) hc
  simp [Matrix.mul_apply, Fin.sum_univ_two, KPStandardLocalRootLifts.weylSwap,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, Matrix.diagonal_apply,
    Matrix.vecMul, dotProduct] at h10
  have hd := congrArg Matrix.GeneralLinearGroup.det hc
  simp only [map_mul, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin] at hd
  have detd (u : (LocalField F q)ˣ) : Matrix.GeneralLinearGroup.det
      (KubotaRankTwo.d (LocalField F q) u 1) = u := by
    apply Units.ext
    simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have detn (z : LocalField F q) : Matrix.GeneralLinearGroup.det
      (KubotaRankTwo.n (LocalField F q) z) = 1 := by
    apply Units.ext
    simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have detw : Matrix.GeneralLinearGroup.det
      (KPStandardLocalRootLifts.weylSwap (LocalField F q)) = -1 := by
    apply Units.ext
    simp [Matrix.GeneralLinearGroup.val_det_apply, KPStandardLocalRootLifts.weylSwap, Matrix.det_fin_two]
  rw [detd, detd, detd, detn, detn, detw] at hd
  have hd' : π ^ i.val * c ^ 2 = S.borel.coordinate (retractL F ζ hζ q S P b) *
      π ^ j.val * Matrix.GeneralLinearGroup.det k.val := by
    simpa [mul_assoc] using hd
  obtain ⟨r, hr⟩ := (hm.2 k.val k.property).1 1
  have hc' : c = r ^ 3 := Units.ext (h10.trans hr.symm)
  obtain ⟨d, hdv⟩ := (hm.2 k.val k.property).2
  change d ^ 3 = Matrix.GeneralLinearGroup.det k.val at hdv
  rw [hc', ← hdv] at hd'
  have hv := congrArg (vm (LocalField F q)) hd'
  simp only [map_mul, map_pow] at hv
  have vr (u : (LocalField F q)ˣ) : vm (LocalField F q) u ^ 3 = 1 := by
    have hu : u ^ 3 ∈ (vm (LocalField F q)).ker :=
      vm_cube (LocalField F q) (show u ^ 3 ∈ CubicCharacters.cubes (LocalField F q)ˣ from ⟨u, rfl⟩)
    change vm (LocalField F q) (u ^ 3) = 1 at hu
    simpa only [map_pow] using hu
  rw [vr, vr, one_pow, mul_one, mul_one] at hv
  have vb : vm (LocalField F q) (S.borel.coordinate (retractL F ζ hζ q S P b)) = 1 :=
    coord_vm F ζ hζ q S P hP b
  rw [vb, one_mul] at hv
  have vpi : vm (LocalField F q) π = Multiplicative.ofAdd (1 : ZMod 3) := by
    change (KPCubicExpansion.valuationExponent (LocalField F q) π : ZMod 3) = 1
    simp [KPCubicExpansion.valuationExponent, hπ, WithZero.log_exp]
  rw [vpi] at hv
  have hij : (i.val : ZMod 3) = (j.val : ZMod 3) := by
    simpa using congrArg Multiplicative.toAdd hv
  have hij' := congrArg ZMod.val hij
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hij'
  exact Fin.ext hij'

end DedekindZetaZeroFree.KPTameJacquetBruhatTests.BruhatGeometry

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.KPTameJacquetBruhatTests.BruhatGeometry

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open Raw

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)

theorem bruhat_support_same_cell_root
    (π : (LocalField F q)ˣ)
    (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F q m)
    (j : Fin 3) (x : LocalField F q)
    (hg : eta F ζ hζ q π j * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
      KPPGLLocalCover.N F ζ hζ (Sum.inr q) x ∈
        bruhatSupport F ζ hζ q S P π j m) :
    x ∈ rootLevelSet F ζ hζ q m := by
  obtain ⟨b, k, hk, he⟩ := hg
  obtain ⟨g, rfl⟩ := hk
  have hb : (b : ActualCover F ζ hζ q) ∈ KPLocalSmoothRepresentation.Borel F ζ hζ q := by
    change (b : ActualCover F ζ hζ q) ∈ actualBorel F ζ hζ q
    rw [← S.borel_eq]
    exact (inBorel F ζ hζ q S P b).property
  obtain ⟨B, hB, hB10⟩ := hb
  have hp := congrArg (KPLocalSmoothRepresentation.projection F ζ hζ q) he
  have hp' : Matrix.ProjGenLinGroup.mk
      (KubotaRankTwo.d (LocalField F q) (π ^ j.val) 1 *
        KPStandardLocalRootLifts.weylSwap (LocalField F q) *
        KubotaRankTwo.n (LocalField F q) x) =
      Matrix.ProjGenLinGroup.mk
      (B * KubotaRankTwo.d (LocalField F q) (π ^ j.val) 1 * g.val *
        KPStandardLocalRootLifts.weylSwap (LocalField F q)) := by
    simp only [map_mul, ← hB] at hp
    exact hp
  obtain ⟨c, hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hp'
  have h10 := congrArg (fun A : GL (Fin 2) (LocalField F q) => A 1 0) hc
  have h11 := congrArg (fun A : GL (Fin 2) (LocalField F q) => A 1 1) hc
  simp [Matrix.mul_apply, Fin.sum_univ_two, KubotaRankTwo.d,
    KubotaRankTwo.n, KPStandardLocalRootLifts.weylSwap,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, Matrix.diagonal_apply,
    hB10] at h10 h11
  have hB11 : B 1 1 ≠ 0 := by
    intro h
    have hc0 : (c : LocalField F q) = 0 := by simpa [h] using h10
    exact c.ne_zero hc0
  have hx : x * g.val 1 1 = g.val 1 0 := by
    apply mul_left_cancel₀ hB11
    calc
      _ = x * (B 1 1 * g.val 1 1) := by ring
      _ = x * (c : LocalField F q) := by rw [h10]
      _ = _ := h11
  obtain ⟨g₀, hg₀, he₀⟩ := g.property
  have hentries := (KPLocalCube.mem_integerCongruence_iff F q m g₀).mp hg₀
  have h11ideal : g₀ 1 1 - 1 ∈ KPLocalCube.maximalIdeal F q ^ m := by
    simpa using hentries 1 1
  have h10ideal : g₀ 1 0 ∈ KPLocalCube.maximalIdeal F q ^ m := by
    simpa using hentries 1 0
  have hu : IsUnit (g₀ 1 1) := by
    apply IsLocalRing.isUnit_of_mem_nonunits_one_sub_self
    have hmem : g₀ 1 1 - 1 ∈ KPLocalCube.maximalIdeal F q :=
      Ideal.pow_le_self (by have := hm.1; omega) h11ideal
    change 1 - g₀ 1 1 ∈ KPLocalCube.maximalIdeal F q
    simpa only [neg_sub] using (KPLocalCube.maximalIdeal F q).neg_mem hmem
  obtain ⟨u, hu⟩ := hu
  let y : KPLocalCube.LocalIntegers F q := g₀ 1 0 * (↑u⁻¹)
  have hyideal : y ∈ KPLocalCube.maximalIdeal F q ^ m :=
    (KPLocalCube.maximalIdeal F q ^ m).mul_mem_right _ h10ideal
  have hy : (y : LocalField F q) = x := by
    have hx' : x * (g₀ 1 1 : LocalField F q) = (g₀ 1 0 : LocalField F q) := by
      simpa only [← he₀, KPLocalCube.integerInclusion,
        Matrix.GeneralLinearGroup.map_apply, Subring.subtype_apply] using hx
    have huf : (u : LocalField F q) ≠ 0 := by
      exact (Units.map (KPLocalCube.LocalIntegers F q).subtype.toMonoidHom u).ne_zero
    apply (mul_right_cancel₀ huf)
    rw [← hu] at hx'
    have hyu : (y : LocalField F q) * (u : LocalField F q) =
        (g₀ 1 0 : LocalField F q) := by
      change ((g₀ 1 0 * (↑u⁻¹) * ↑u : KPLocalCube.LocalIntegers F q) : LocalField F q) = _
      simp only [mul_assoc, Units.inv_mul, mul_one]
    exact hyu.trans hx'.symm
  let n₀ : KPLocalCube.IntegerGL2 F q :=
    ⟨!![1,y;0,1], !![1,-y;0,1], by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply], by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
  have hn₀ : n₀ ∈ KPLocalCube.integerCongruence F q m := by
    rw [KPLocalCube.mem_integerCongruence_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [n₀, hyideal]
  have hn : KubotaRankTwo.n (LocalField F q) x ∈ KPLocalCube.Gamma F q m := by
    refine ⟨n₀, hn₀, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [n₀, KPLocalCube.integerInclusion, Matrix.GeneralLinearGroup.map_apply,
        KubotaRankTwo.n, hy]
  exact ⟨⟨KubotaRankTwo.n (LocalField F q) x, hn⟩, rfl⟩

end DedekindZetaZeroFree.KPTameJacquetBruhatTests.BruhatGeometry

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.KPTameJacquetBruhatTests.BruhatGeometry

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open Raw

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)

 def integralSwap : KPLocalCube.IntegerGL2 F q :=
  ⟨!![0,1;1,0], !![0,1;1,0], by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply], by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
private lemma integralSwap_map : KPLocalCube.integerInclusion F q (integralSwap F q) =
    KPStandardLocalRootLifts.weylSwap (LocalField F q) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [integralSwap, KPLocalCube.integerInclusion, Matrix.GeneralLinearGroup.map_apply, KPStandardLocalRootLifts.weylSwap]
private lemma gamma_swap (m : ℕ) (k : KPLocalCube.LocalGL2 F q)
    (hk : k ∈ KPLocalCube.Gamma F q m) :
    KPStandardLocalRootLifts.weylSwap (LocalField F q) * k *
      (KPStandardLocalRootLifts.weylSwap (LocalField F q))⁻¹ ∈ KPLocalCube.Gamma F q m := by
  obtain ⟨g, hg, he⟩ := hk
  refine ⟨integralSwap F q * g * (integralSwap F q)⁻¹, ?_, ?_⟩
  · have hn : (KPLocalCube.integerCongruence F q m).Normal := by
      unfold KPLocalCube.integerCongruence
      infer_instance
    exact hn.conj_mem g hg _
  · simp only [map_mul, map_inv, integralSwap_map, he]
private lemma gamma_antitone {m r : ℕ} (hm : r ≤ m) :
    KPLocalCube.Gamma F q m ≤ KPLocalCube.Gamma F q r := by
  apply Subgroup.map_mono
  intro g hg
  rw [KPLocalCube.mem_integerCongruence_iff] at hg ⊢
  intro i j
  exact Ideal.pow_le_pow_right hm (hg i j)
private lemma eventually_normalized :
    ∃ r : ℕ, ∀ m ≥ r, ∀ k : ActualCover F ζ hζ q,
      k ∈ splitCongruenceSet F ζ hζ q m ↔
      KPPGLLocalCover.W F ζ hζ (Sum.inr q) * k *
        (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹ ∈ splitCongruenceSet F ζ hζ q m := by
  obtain ⟨d, hd, hcubes, hbasis, hcharts⟩ := KPLocalCube.deep_principal_units_and_matrix_charts F q
  obtain ⟨r, hr, hconj⟩ := KPDeepConjugationGerms.raw_extension_conjugation_near_identity
    F ζ hζ q d hd (hcharts d le_rfl).2.2 (KPStandardLocalRootLifts.weylSwap (LocalField F q))
  refine ⟨r, ?_⟩
  intro m hm
  have hf : ∀ k : ActualCover F ζ hζ q,
      k ∈ splitCongruenceSet F ζ hζ q m →
      KPPGLLocalCover.W F ζ hζ (Sum.inr q) * k *
        (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹ ∈ splitCongruenceSet F ζ hζ q m := by
    intro k hk
    obtain ⟨g, rfl⟩ := hk
    let g' := KPStandardLocalRootLifts.weylSwap (LocalField F q) * g.val *
      (KPStandardLocalRootLifts.weylSwap (LocalField F q))⁻¹
    have hg' : g' ∈ KPLocalCube.Gamma F q m := gamma_swap F q m g.val g.property
    have he := (hconj g.val (gamma_antitone F q hm g.property)).2
      (KPStandardLocalRootLifts.W F ζ hζ (Sum.inr q)) rfl
    refine ⟨⟨g', hg'⟩, ?_⟩
    exact (congrArg (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)) he).symm.trans (by
      simp only [map_mul, map_inv]; rfl)
  intro k
  constructor
  · exact hf k
  · intro hk
    have hw : (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹ = KPPGLLocalCover.W F ζ hζ (Sum.inr q) :=
      inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using KPPGLLocalCover.W_sq F ζ hζ (Sum.inr q))
    have hh := hf _ hk
    have he : KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        (KPPGLLocalCover.W F ζ hζ (Sum.inr q) * k * (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹) *
        (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹ = k := by
      rw [hw]
      have hs : KPPGLLocalCover.W F ζ hζ (Sum.inr q) * KPPGLLocalCover.W F ζ hζ (Sum.inr q) = 1 := by
        simpa only [pow_two] using KPPGLLocalCover.W_sq F ζ hζ (Sum.inr q)
      calc
        _ = (KPPGLLocalCover.W F ζ hζ (Sum.inr q) * KPPGLLocalCover.W F ζ hζ (Sum.inr q)) * k *
          (KPPGLLocalCover.W F ζ hζ (Sum.inr q) * KPPGLLocalCover.W F ζ hζ (Sum.inr q)) := by group
        _ = k := by rw [hs]; simp
    rwa [he] at hh

private theorem polarization_kernel_open {H D : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CommGroup D] [Finite D]
    (T : LocalHeisenbergData H D) (P : Polarization T) :
    IsOpen {h : P.L.comap T.π | P.ωL h = 1} := by
  let J : Subgroup H := T.ω.toMonoidHom.ker.map T.C.subtype
  have hJ : IsOpen (J : Set H) :=
    T.center_open.isOpenMap_subtype_val _ T.character_kernel_open
  have hJP : J ≤ P.L.comap T.π := by
    intro h hh
    obtain ⟨c, hc, rfl⟩ := hh
    have hc' : (c : H) ∈ T.π.ker := by rw [T.quotient_kernel]; exact c.property
    change T.π (c : H) ∈ P.L
    rw [show T.π (c : H) = 1 from hc']
    exact P.L.one_mem
  let JP : Subgroup (P.L.comap T.π) := J.comap (P.L.comap T.π).subtype
  have hop : IsOpen (JP : Set (P.L.comap T.π)) := hJ.preimage continuous_subtype_val
  have hle : JP ≤ P.ωL.toMonoidHom.ker := by
    intro h hh
    obtain ⟨c, hc, he⟩ := hh
    change (c : H) = (h : H) at he
    have hc' : (h : H) ∈ T.C := he ▸ c.property
    change P.ωL h = 1
    rw [P.extends_center h hc']
    have hh : (⟨(h : H), hc'⟩ : T.C) = c := Subtype.ext he.symm
    rw [hh]
    exact hc
  exact Subgroup.isOpen_mono hle hop

private theorem unit_sphere_open : IsOpen {y : (LocalField F q)ˣ | valuation (LocalField F q) (y : LocalField F q) = 1} := by
  have h := Valuation.isOpen_sphere (v := valuation (LocalField F q)) (by simp : (1 : (valuation (LocalField F q)).ValueGroup₀) ≠ 0)
  have h' : IsOpen {x : LocalField F q | valuation (LocalField F q) x = 1} := by
    convert h using 1
    ext x
    simp only [Valuation.restrict_eq_one_iff]
  exact h'.preimage Units.continuous_val
private theorem chi_neighborhood
    (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign) :
    ∃ U : Set (ActualCover F ζ hζ q), IsOpen U ∧ 1 ∈ U ∧
      ∀ b : BL F ζ hζ q S P, (b : ActualCover F ζ hζ q) ∈ U → chi F ζ hζ q S P hP ε b = 1 := by
  have hc : Continuous (retractL F ζ hζ q S P) := by
    apply Continuous.subtype_mk
    exact S.borel.retract_continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
  have hw : Continuous (weylHL F ζ hζ q S P hP) := by
    apply Continuous.subtype_mk
    exact S.borel.weyl.continuous.comp continuous_subtype_val
  let U : Set (HL F ζ hζ q S P) := {h | P.ωL h = 1 ∧
    P.ωL (weylHL F ζ hζ q S P hP h) = 1 ∧
    valuation (LocalField F q) (S.borel.coordinate h : LocalField F q) = 1}
  have hU : IsOpen U := (polarization_kernel_open S.heisenberg P).inter
    (((polarization_kernel_open S.heisenberg P).preimage hw).inter
      ((unit_sphere_open F q).preimage (S.borel.coordinate_continuous.comp continuous_subtype_val)))
  have hone : retractL F ζ hζ q S P 1 = 1 := by
    apply Subtype.ext
    change S.borel.retract (inBorel F ζ hζ q S P 1) = 1
    rw [show inBorel F ζ hζ q S P 1 = 1 from Subtype.ext rfl, map_one]
  have hV : IsOpen ((retractL F ζ hζ q S P) ⁻¹' U) := hU.preimage hc
  obtain ⟨V, hVo, heV⟩ := isOpen_induced_iff.mp hV
  refine ⟨V, hVo, ?_, ?_⟩
  · change (1 : BL F ζ hζ q S P) ∈ Subtype.val ⁻¹' V
    rw [heV]
    simp [U, hone]
  · intro b hb
    have hh : retractL F ζ hζ q S P b ∈ U := by
      change b ∈ (retractL F ζ hζ q S P) ⁻¹' U
      rw [← heV]
      exact hb
    obtain ⟨hp, hm, hv⟩ := hh
    have ha : localAbs (LocalField F q) (S.borel.coordinate (retractL F ζ hζ q S P b)) = 1 := by
      simp [localAbs, hv]
    cases ε <;> simp [chi, chiH, hp, hm, normPower, ha]
private theorem eventually_split_subset (U : Set (ActualCover F ζ hζ q))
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
private theorem eventually_chi_descent
    (hP : IsTamePolarization F ζ hζ q S P) (ε : Sign) (π : (LocalField F q)ˣ) :
    ∃ r : ℕ, ∀ m ≥ r, ∀ (j : Fin 3) (b : BL F ζ hζ q S P),
      (eta F ζ hζ q π j)⁻¹ * (b : ActualCover F ζ hζ q) * eta F ζ hζ q π j ∈
        splitCongruenceSet F ζ hζ q m → chi F ζ hζ q S P hP ε b = 1 := by
  obtain ⟨U, hU, h1, hchi⟩ := chi_neighborhood F ζ hζ q S P hP ε
  have ht : ∀ j : Fin 3, ∃ r : ℕ, ∀ m ≥ r, ∀ k ∈ splitCongruenceSet F ζ hζ q m,
      eta F ζ hζ q π j * k * (eta F ζ hζ q π j)⁻¹ ∈ U := by
    intro j
    letI : IsTopologicalGroup (ActualCover F ζ hζ q) :=
      (KPPGLLocalCover.finite_topological_cover F ζ hζ q _
        (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).2.2.1
    have hc : Continuous (fun k : ActualCover F ζ hζ q => eta F ζ hζ q π j * k * (eta F ζ hζ q π j)⁻¹) := by fun_prop
    obtain ⟨r, hr⟩ := eventually_split_subset F ζ hζ q _ (hU.preimage hc) (by simp; exact h1)
    exact ⟨r, hr⟩
  choose r hr using ht
  refine ⟨Finset.univ.sup r, ?_⟩
  intro m hm j b hb
  apply hchi b
  have hmr : r j ≤ m := (Finset.le_sup (f := r) (Finset.mem_univ j)).trans hm
  have hh := hr j m hmr _ hb
  simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using hh
private theorem compact_open_split (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F q m) :
    ∃ K : OpenSubgroup (ActualCover F ζ hζ q),
      (K : Set (ActualCover F ζ hζ q)) = splitCongruenceSet F ζ hζ q m ∧
      IsCompact (K : Set (ActualCover F ζ hζ q)) := by
  letI := KPLocalChartTopology.translatedTopology F ζ hζ q m
  letI := (KPLocalChartTopology.finite_topological_group F ζ hζ q m hm).2.2
  have htop : KPRankOneOpenCellKernel.coverTopology F ζ hζ q =
      KPPGLLocalCover.finiteTopology F ζ hζ q m :=
    KPPGLLocalCover.finiteTopology_independent F ζ hζ q _ m
      (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q) hm
  rw [htop]
  letI : TopologicalSpace (ActualCover F ζ hζ q) := KPPGLLocalCover.finiteTopology F ζ hζ q m
  have hsigma := KPDeepRawSplitting.sigmaTwo_eq_one_on_Gamma F ζ hζ q m hm.2
  obtain ⟨s, hs, _, _⟩ := KPDeepRawSplitting.raw_section_splitting F ζ hζ q m (fun g hg h hh => hsigma g h hg hh)
  let f := (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)).comp s
  have he : (f.range : Set (ActualCover F ζ hζ q)) = splitCongruenceSet F ζ hζ q m := by
    simp only [MonoidHom.coe_range, splitCongruenceSet]
    congr 1
    funext k
    exact congrArg (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)) (hs k)
  have hc : Continuous s := by
    have hh := (KPLocalChartTopology.translatedChart_isOpenEmbedding F ζ hζ q m hm 1).continuous
    convert hh using 1
    funext k
    simp only [KPLocalChartTopology.translatedChart, one_mul, hs]
  have hq : Continuous (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)) :=
    continuous_quotient_mk'
  have hopen : IsOpen (f.range : Set (ActualCover F ζ hζ q)) := by
    have hrange : Set.range s = Set.range (KPLocalChartTopology.translatedChart F ζ hζ q m 1) := by
      congr 1
      funext k
      simp only [KPLocalChartTopology.translatedChart, one_mul, hs]
    have hsopen : IsOpen (Set.range s) := by
      rw [hrange]
      exact (KPLocalChartTopology.translatedChart_isOpenEmbedding F ζ hζ q m hm 1).isOpen_range
    change IsOpen (Set.range f)
    rw [show Set.range f = (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)) '' Set.range s from Set.range_comp (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)) s]
    exact QuotientGroup.isOpenMap_coe _ hsopen
  letI : CompactSpace (KPLocalCube.Gamma F q m) :=
    isCompact_iff_compactSpace.mp (KPLocalCube.Gamma_compact_open F q m hm.1).1
  exact ⟨⟨f.range, hopen⟩, he, isCompact_range (hq.comp hc)⟩

private theorem root_open_zero (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F q m) :
    IsOpen (rootLevelSet F ζ hζ q m) ∧
      (0 : LocalField F q) ∈ rootLevelSet F ζ hζ q m := by
  obtain ⟨K, hK, _⟩ := compact_open_split F ζ hζ q m hm
  have hc : Continuous (KPPGLLocalCover.N F ζ hζ (Sum.inr q)) :=
    (KPPGLLocalCover.finite_lifts_continuous F ζ hζ q _
      (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).1
  refine ⟨?_, ?_⟩
  · change IsOpen (KPPGLLocalCover.N F ζ hζ (Sum.inr q) ⁻¹' splitCongruenceSet F ζ hζ q m)
    rw [← hK]
    exact K.isOpen.preimage hc
  · change KPPGLLocalCover.N F ζ hζ (Sum.inr q) 0 ∈ splitCongruenceSet F ζ hζ q m
    rw [← hK]
    have hn : KPPGLLocalCover.N F ζ hζ (Sum.inr q) 0 = 1 := by
      exact map_one (KPLocalSmoothRepresentation.upperRoot F ζ hζ q)
    rw [hn]
    exact K.one_mem

private theorem root_subset_integer (m : ℕ) :
    rootLevelSet F ζ hζ q m ⊆ (ValuativeRel.valuation (LocalField F q)).integer := by
  intro x hx
  obtain ⟨g, hg⟩ := hx
  obtain ⟨g₀, hg₀, he₀⟩ := g.property
  have hp := congrArg (KPLocalSmoothRepresentation.projection F ζ hζ q) hg
  have hp' : Matrix.ProjGenLinGroup.mk (KPLocalCube.integerInclusion F q g₀) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n (LocalField F q) x) := by
    change KPLocalSmoothRepresentation.ordinaryPGLMap F q
        (KPPGLLocalCover.baseQuotient F (Sum.inr q) g.val) =
      KPLocalSmoothRepresentation.ordinaryPGLMap F q
        (KPPGLLocalCover.baseQuotient F (Sum.inr q) (KubotaRankTwo.n (LocalField F q) x)) at hp
    rw [← he₀] at hp
    exact hp
  obtain ⟨c, hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hp'
  have h00 := congrArg (fun g : GL (Fin 2) (LocalField F q) => g 0 0) hc
  have h01 := congrArg (fun g : GL (Fin 2) (LocalField F q) => g 0 1) hc
  have hdet := congrArg Matrix.GeneralLinearGroup.det hc
  have hvdet : ValuativeRel.valuation (LocalField F q)
      ((Matrix.GeneralLinearGroup.det (KPLocalCube.integerInclusion F q g₀) : (LocalField F q)ˣ) : LocalField F q) = 1 := by
    rw [show Matrix.GeneralLinearGroup.det (KPLocalCube.integerInclusion F q g₀) =
      (Units.map (KPLocalCube.LocalIntegers F q).subtype) (Matrix.GeneralLinearGroup.det g₀) from
      Matrix.GeneralLinearGroup.map_det _ _]
    exact (Valuation.Integers.isUnit_iff_valuation_eq_one
        (Valuation.integer.integers (ValuativeRel.valuation (LocalField F q)))).mp
        (Matrix.GeneralLinearGroup.det g₀).isUnit
  have hv : ValuativeRel.valuation (LocalField F q) (c : LocalField F q) = 1 := by
    have hd : (c : LocalField F q) ^ 2 =
        ((Matrix.GeneralLinearGroup.det (KPLocalCube.integerInclusion F q g₀) : (LocalField F q)ˣ) : LocalField F q)⁻¹ := by
      have hn : Matrix.GeneralLinearGroup.det (KubotaRankTwo.n (LocalField F q) x) = 1 := by
        apply Units.ext
        simp [KubotaRankTwo.n, Matrix.det_fin_two]
      have hd' : Matrix.GeneralLinearGroup.det (KPLocalCube.integerInclusion F q g₀) * c ^ 2 = 1 := by
        simpa [map_mul, Matrix.GeneralLinearGroup.det_scalar, hn] using hdet
      have hv' := congrArg (fun u : (LocalField F q)ˣ => (u : LocalField F q)) hd'
      exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using hv')
    have hv' := congrArg (ValuativeRel.valuation (LocalField F q)) hd
    rw [map_pow, map_inv₀, hvdet, inv_one] at hv'
    exact (pow_eq_one_iff_of_nonneg zero_le (by decide : (2 : ℕ) ≠ 0)).mp hv'
  have hx' : x = (g₀ 0 1 : LocalField F q) * (c : LocalField F q) := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar, Matrix.diagonal_apply, KPLocalCube.integerInclusion,
      Matrix.GeneralLinearGroup.map_apply] using h01.symm
  rw [hx']
  change ValuativeRel.valuation (LocalField F q) _ ≤ 1
  rw [map_mul, hv, mul_one]
  exact (g₀ 0 1).property

private theorem root_compact (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F q m) :
    IsCompact (rootLevelSet F ζ hζ q m) := by
  letI : T2Space (ActualCover F ζ hζ q) :=
    (KPPGLLocalCover.finite_topological_cover F ζ hζ q _
      (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).1
  obtain ⟨K, hK, hcompact⟩ := compact_open_split F ζ hζ q m hm
  have hc : Continuous (KPPGLLocalCover.N F ζ hζ (Sum.inr q)) :=
    (KPPGLLocalCover.finite_lifts_continuous F ζ hζ q _
      (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).1
  have hclosed : IsClosed (rootLevelSet F ζ hζ q m) := by
    change IsClosed (KPPGLLocalCover.N F ζ hζ (Sum.inr q) ⁻¹' splitCongruenceSet F ζ hζ q m)
    rw [← hK]
    exact hcompact.isClosed.preimage hc
  have hI : IsCompact ((ValuativeRel.valuation (LocalField F q)).integer : Set (LocalField F q)) := by
    have hr := isCompact_range (continuous_subtype_val :
      Continuous (fun x : ↥(ValuativeRel.valuation (LocalField F q)).integer => (x : LocalField F q)))
    convert hr using 1
    ext x
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.property⟩
  exact hI.of_isClosed_subset hclosed (root_subset_integer F ζ hζ q m)

theorem eventually_actual_raw_bruhat_geometry
    (hP : IsTamePolarization F ζ hζ q S P)
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (ε : Sign) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ K : OpenSubgroup (ActualCover F ζ hζ q),
      (K : Set (ActualCover F ζ hζ q)) = splitCongruenceSet F ζ hζ q m ∧
      IsCompact (K : Set (ActualCover F ζ hζ q)) ∧
      (∀ k : ActualCover F ζ hζ q,
        k ∈ K ↔ KPPGLLocalCover.W F ζ hζ (Sum.inr q) * k *
          (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹ ∈ K) ∧
      (∀ (j : Fin 3) (b : BL F ζ hζ q S P),
        (eta F ζ hζ q π j)⁻¹ * (b : ActualCover F ζ hζ q) *
          eta F ζ hζ q π j ∈ K → chi F ζ hζ q S P hP ε b = 1) ∧
      IsCompact (rootLevelSet F ζ hζ q m) ∧
      IsOpen (rootLevelSet F ζ hζ q m) ∧
      (0 : LocalField F q) ∈ rootLevelSet F ζ hζ q m ∧
      rootLevelSet F ζ hζ q m ⊆ (valuation (LocalField F q)).integer ∧
      (∀ (i j : Fin 3) (x : LocalField F q),
        eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
          KPPGLLocalCover.N F ζ hζ (Sum.inr q) x ∈
            bruhatSupport F ζ hζ q S P π j m ↔
          i = j ∧ x ∈ rootLevelSet F ζ hζ q m) := by
  obtain ⟨d, hd, hcubes, hbasis, hcharts⟩ :=
    KPLocalCube.deep_principal_units_and_matrix_charts F q
  obtain ⟨r, hnormal⟩ := eventually_normalized F ζ hζ q
  obtain ⟨c, hc⟩ := eventually_chi_descent F ζ hζ q S P hP ε π
  refine ⟨max (max d r) c, ?_⟩
  intro m hm
  have hmdr : max d r ≤ m := (le_max_left (max d r) c).trans hm
  have hdm : d ≤ m := (le_max_left d r).trans hmdr
  have hrm : r ≤ m := (le_max_right d r).trans hmdr
  have hcm : c ≤ m := (le_max_right (max d r) c).trans hm
  have hdepth : KPLocalChartTopology.MatrixChartDepth F q m :=
    ⟨hd.trans hdm, (hcharts m hdm).2.2⟩
  obtain ⟨K, hK, hcompact⟩ := compact_open_split F ζ hζ q m hdepth
  obtain ⟨hopen, hzero⟩ := root_open_zero F ζ hζ q m hdepth
  refine ⟨K, hK, hcompact, ?_, ?_, root_compact F ζ hζ q m hdepth,
    hopen, hzero, root_subset_integer F ζ hζ q m, ?_⟩
  · intro k
    change k ∈ (K : Set (ActualCover F ζ hζ q)) ↔
      KPPGLLocalCover.W F ζ hζ (Sum.inr q) * k *
        (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹ ∈ (K : Set (ActualCover F ζ hζ q))
    rw [hK]
    exact hnormal m hrm k
  · intro j b hb
    apply hc m hcm j b
    change _ ∈ (K : Set (ActualCover F ζ hζ q)) at hb
    rwa [hK] at hb
  · intro i j x
    constructor
    · intro hg
      have hij := bruhat_support_index_eq F ζ hζ q S P hP π hπ m hdepth i j x hg
      refine ⟨hij, ?_⟩
      subst j
      exact bruhat_support_same_cell_root F ζ hζ q S P π m hdepth i x hg
    · rintro ⟨rfl, hx⟩
      let w := KPPGLLocalCover.W F ζ hζ (Sum.inr q)
      let n := KPPGLLocalCover.N F ζ hζ (Sum.inr q) x
      have hnx : n ∈ splitCongruenceSet F ζ hζ q m := hx
      have hwk : w * n * w⁻¹ ∈ splitCongruenceSet F ζ hζ q m :=
        (hnormal m hrm n).mp hnx
      refine ⟨1, w * n * w⁻¹, hwk, ?_⟩
      simp only [Subgroup.coe_one, one_mul]
      change eta F ζ hζ q π i * w * n = eta F ζ hζ q π i * (w * n * w⁻¹) * w
      group

end DedekindZetaZeroFree.KPTameJacquetBruhatTests.BruhatGeometry

end

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.CompactCoefficients.Unitarization
section






namespace DedekindZetaZeroFree.CuspidalFiniteCosetForm

variable {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V]

theorem finite_support_descended_noT2 [IsTopologicalGroup G]
    (ρ : Representation ℂ G V) (ℓ : Module.Dual ℂ V)
    (U : CompactOpenLevel G) (hU : FixesFunctional ρ U ℓ)
    (v : V) (hc : HasCompactSupport (coefficient ρ ℓ v)) :
    (Function.support (descendedCoefficient ρ ℓ U v)).Finite := by
  have hlc : IsLocallyConstant (cosetMk U) := by
    apply (IsLocallyConstant.iff_exists_open _).2
    intro g
    refine ⟨(fun u : G => u * g) '' (U.toOpenSubgroup : Set G),
      isOpenMap_mul_right g _ U.toOpenSubgroup.isOpen, ⟨1, U.toOpenSubgroup.one_mem, by simp⟩, ?_⟩
    rintro x ⟨u, hu, rfl⟩
    exact Quotient.sound ⟨⟨u, hu⟩, rfl⟩
  letI : CompactSpace (tsupport (coefficient ρ ℓ v)) := isCompact_iff_compactSpace.mp hc.isCompact
  have hf := (hlc.comp_continuous
    (continuous_subtype_val : Continuous (fun x : tsupport (coefficient ρ ℓ v) => (x : G)))).range_finite
  apply hf.subset
  intro q hq
  refine ⟨⟨q.out, ?_⟩, Quotient.out_eq q⟩
  apply subset_closure
  exact hq

private theorem pair_finite_noT2 [IsTopologicalGroup G]
    (ρ : Representation ℂ G V) (ℓ : Module.Dual ℂ V)
    (U : CompactOpenLevel G) (hU : FixesFunctional ρ U ℓ)
    (hc : ∀ v : V, HasCompactSupport (coefficient ρ ℓ v)) (v w : V) :
    (Function.support (fun q => descendedCoefficient ρ ℓ U v q *
      star (descendedCoefficient ρ ℓ U w q))).Finite := by
  apply (finite_support_descended_noT2 ρ ℓ U hU v (hc v)).subset
  intro q hq
  exact fun hz => hq (by simp [hz])

private theorem form_add_left_noT2 [IsTopologicalGroup G]
    (ρ : Representation ℂ G V) (ℓ : Module.Dual ℂ V)
    (U : CompactOpenLevel G) (hU : FixesFunctional ρ U ℓ)
    (hc : ∀ v : V, HasCompactSupport (coefficient ρ ℓ v)) (v₁ v₂ w : V) :
    form ρ ℓ U (v₁ + v₂) w = form ρ ℓ U v₁ w + form ρ ℓ U v₂ w := by
  unfold form
  simp only [descendedCoefficient, coefficient, map_add, add_mul]
  exact finsum_add_distrib (pair_finite_noT2 ρ ℓ U hU hc v₁ w) (pair_finite_noT2 ρ ℓ U hU hc v₂ w)

private theorem form_smul_left_noT2 (ρ : Representation ℂ G V) (ℓ : Module.Dual ℂ V)
    (U : CompactOpenLevel G) (a : ℂ) (v w : V) :
    form ρ ℓ U (a • v) w = a * form ρ ℓ U v w := by
  unfold form
  simp only [descendedCoefficient, coefficient, map_smul, smul_eq_mul, mul_assoc]
  exact (mul_finsum _ _).symm

private theorem form_hermitian_noT2 (ρ : Representation ℂ G V) (ℓ : Module.Dual ℂ V)
    (U : CompactOpenLevel G) (v w : V) :
    form ρ ℓ U v w = star (form ρ ℓ U w v) := by
  unfold form
  change _ = (starAddEquiv : ℂ ≃+ ℂ) _
  rw [AddEquiv.map_finsum]
  apply finsum_congr
  intro q
  simp [mul_comm]

def rightCosetEquiv_noT2 (U : CompactOpenLevel G) (g : G) : LeftCosets U ≃ LeftCosets U where
  toFun := Quotient.map (fun x => x * g) (by
    rintro a b ⟨u, hu⟩
    refine ⟨u, ?_⟩
    change (u : G) * (b * g) = a * g
    change (u : G) * b = a at hu
    rw [← mul_assoc, hu])
  invFun := Quotient.map (fun x => x * g⁻¹) (by
    rintro a b ⟨u, hu⟩
    refine ⟨u, ?_⟩
    change (u : G) * (b * g⁻¹) = a * g⁻¹
    change (u : G) * b = a at hu
    rw [← mul_assoc, hu])
  left_inv q := by induction q using Quotient.inductionOn; simp [mul_assoc]
  right_inv q := by induction q using Quotient.inductionOn; simp [mul_assoc]

private theorem form_invariant_noT2 (ρ : Representation ℂ G V) (ℓ : Module.Dual ℂ V)
    (U : CompactOpenLevel G) (hU : FixesFunctional ρ U ℓ) (g : G) (v w : V) :
    form ρ ℓ U (ρ g v) (ρ g w) = form ρ ℓ U v w := by
  have he (v : V) (q : LeftCosets U) : descendedCoefficient ρ ℓ U (ρ g v) q =
      descendedCoefficient ρ ℓ U v (rightCosetEquiv_noT2 U g q) := by
    rw [descendedCoefficient_eq ρ ℓ U hU v _ (q.out * g)]
    · simp [descendedCoefficient, coefficient, map_mul, Module.End.mul_apply]
    · exact congrArg (rightCosetEquiv_noT2 U g) (Quotient.out_eq q)
  unfold form
  simp_rw [he]
  exact finsum_comp_equiv (rightCosetEquiv_noT2 U g)
    (f := fun q => descendedCoefficient ρ ℓ U v q * star (descendedCoefficient ρ ℓ U w q))

private theorem coefficient_separates_noT2 (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (ℓ : Module.Dual ℂ V) (hℓ : ℓ ≠ 0) (v : V) (hv : v ≠ 0) :
    ∃ g : G, coefficient ρ ℓ v g ≠ 0 := by
  let K : Subrepresentation ρ :=
    { toSubmodule :=
        { carrier := {v | ∀ g : G, coefficient ρ ℓ v g = 0}
          zero_mem' := by simp [coefficient]
          add_mem' := by intro x y hx hy g; simp [coefficient] at *; simp [hx g, hy g]
          smul_mem' := by intro a x hx g; simp [coefficient] at *; simp [hx g] }
      apply_mem_toSubmodule := by
        intro g x hx h
        simpa [coefficient, map_mul, Module.End.mul_apply] using hx (h * g) }
  have hK : K = ⊥ := by
    rcases eq_bot_or_eq_top K with h | h
    · exact h
    · exfalso
      apply hℓ
      ext x
      have hx : x ∈ K := by rw [h]; trivial
      simpa [coefficient] using hx 1
  by_contra hn
  have hx : v ∈ K := by
    change ∀ g, coefficient ρ ℓ v g = 0
    simpa using hn
  rw [hK] at hx
  exact hv hx

private theorem diagonal_sum_noT2 [IsTopologicalGroup G]
    (ρ : Representation ℂ G V) (ℓ : Module.Dual ℂ V)
    (U : CompactOpenLevel G) (hU : FixesFunctional ρ U ℓ)
    (v : V) (hc : HasCompactSupport (coefficient ρ ℓ v)) :
    form ρ ℓ U v v =
      ((∑ q ∈ (finite_support_descended_noT2 ρ ℓ U hU v hc).toFinset,
        Complex.normSq (descendedCoefficient ρ ℓ U v q)) : ℝ) := by
  classical
  unfold form
  rw [finsum_eq_sum_of_support_subset _ (s :=
    (finite_support_descended_noT2 ρ ℓ U hU v hc).toFinset)]
  · rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro q hq
    exact Complex.mul_conj _
  · intro q hq
    apply (finite_support_descended_noT2 ρ ℓ U hU v hc).mem_toFinset.mpr
    exact fun hz => hq (by simp [hz])

theorem unitarization_noT2 [IsTopologicalGroup G]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (hρ : SmoothRepresentation ρ)
    (ℓ : Module.Dual ℂ V) (hℓ : ℓ ≠ 0)
    (U : CompactOpenLevel G) (hU : FixesFunctional ρ U ℓ)
    (hc : ∀ v : V, HasCompactSupport (coefficient ρ ℓ v)) :
    (∀ v : V, (Function.support (descendedCoefficient ρ ℓ U v)).Finite) ∧
    (∀ v₁ v₂ w : V, form ρ ℓ U (v₁ + v₂) w =
      form ρ ℓ U v₁ w + form ρ ℓ U v₂ w) ∧
    (∀ (a : ℂ) (v w : V), form ρ ℓ U (a • v) w = a * form ρ ℓ U v w) ∧
    (∀ v w₁ w₂ : V, form ρ ℓ U v (w₁ + w₂) =
      form ρ ℓ U v w₁ + form ρ ℓ U v w₂) ∧
    (∀ (a : ℂ) (v w : V), form ρ ℓ U v (a • w) =
      star a * form ρ ℓ U v w) ∧
    (∀ v w : V, form ρ ℓ U v w = star (form ρ ℓ U w v)) ∧
    (∀ v : V, (form ρ ℓ U v v).im = 0 ∧ 0 ≤ (form ρ ℓ U v v).re) ∧
    (∀ v : V, v ≠ 0 → 0 < (form ρ ℓ U v v).re) ∧
    (∀ (g : G) (v w : V), form ρ ℓ U (ρ g v) (ρ g w) = form ρ ℓ U v w) ∧
    (∀ w : V, ∃ L : Module.Dual ℂ V,
      (∀ v : V, L v = form ρ ℓ U v w) ∧ SmoothVector ρ.dual L) := by
  classical
  have hadd := form_add_left_noT2 ρ ℓ U hU hc
  have hsmul := form_smul_left_noT2 ρ ℓ U
  have hherm := form_hermitian_noT2 ρ ℓ U
  have hinv := form_invariant_noT2 ρ ℓ U hU
  have hnonneg (v : V) : (form ρ ℓ U v v).im = 0 ∧ 0 ≤ (form ρ ℓ U v v).re := by
    rw [diagonal_sum_noT2 ρ ℓ U hU v (hc v)]
    simp only [Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨trivial, Finset.sum_nonneg (fun q hq => Complex.normSq_nonneg _)⟩
  have hpos (v : V) (hv : v ≠ 0) : 0 < (form ρ ℓ U v v).re := by
    rcases coefficient_separates_noT2 ρ ℓ hℓ v hv with ⟨g, hg⟩
    have hq : descendedCoefficient ρ ℓ U v (cosetMk U g) ≠ 0 := by
      rwa [descendedCoefficient_eq ρ ℓ U hU v _ g rfl]
    rw [diagonal_sum_noT2 ρ ℓ U hU v (hc v), Complex.ofReal_re]
    apply Finset.sum_pos'
    · intro q hq; exact Complex.normSq_nonneg _
    · exact ⟨cosetMk U g,
        (finite_support_descended_noT2 ρ ℓ U hU v (hc v)).mem_toFinset.mpr hq,
        Complex.normSq_pos.mpr hq⟩
  refine ⟨fun v => finite_support_descended_noT2 ρ ℓ U hU v (hc v),
    hadd, hsmul, ?_, ?_, hherm, hnonneg, hpos, hinv, ?_⟩
  · intro v w₁ w₂
    rw [hherm, hadd, star_add]
    rw [← hherm v w₁, ← hherm v w₂]
  · intro a v w
    rw [hherm, hsmul, star_mul, ← hherm v w, mul_comm]
  · intro w
    let L : Module.Dual ℂ V :=
      { toFun := fun v => form ρ ℓ U v w
        map_add' := fun v₁ v₂ => hadd v₁ v₂ w
        map_smul' := fun a v => hsmul a v w }
    refine ⟨L, fun v => rfl, ?_⟩
    rcases hρ w with ⟨J, hJ⟩
    refine ⟨J, fun j hj => ?_⟩
    ext v
    change form ρ ℓ U (ρ j⁻¹ v) w = form ρ ℓ U v w
    have hw := hJ j⁻¹ (J.inv_mem hj)
    calc
      form ρ ℓ U (ρ j⁻¹ v) w = form ρ ℓ U (ρ j⁻¹ v) (ρ j⁻¹ w) := by rw [hw]
      _ = form ρ ℓ U v w := hinv j⁻¹ v w

end DedekindZetaZeroFree.CuspidalFiniteCosetForm

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.CuspidalProjectiveRetraction
section








section
namespace DedekindZetaZeroFree.CuspidalProjectiveRetractProof
open scoped Topology
variable {G S : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup S] [Module ℂ S]

 theorem smoothFunctional (ρ : Representation ℂ G S) (ℓ : Module.Dual ℂ S)
    (U : CompactOpenLevel G) (hU : CuspidalFiniteCosetForm.FixesFunctional ρ U ℓ) :
    SmoothVector ρ.dual ℓ := by
  refine ⟨U.toOpenSubgroup, ?_⟩
  intro u hu
  ext s
  change ℓ (ρ u⁻¹ s) = ℓ s
  exact hU u⁻¹ (U.toOpenSubgroup.inv_mem hu) s

variable (ρ : Representation ℂ G S) [ρ.IsIrreducible]
  (hρ : SmoothRepresentation ρ) (ℓ : Module.Dual ℂ S) (hℓ : ℓ ≠ 0)
  (U : CompactOpenLevel G) (hU : CuspidalFiniteCosetForm.FixesFunctional ρ U ℓ)
  (hc : ∀ L : Module.Dual ℂ S, SmoothVector ρ.dual L →
    ∀ s : S, HasCompactSupport (CuspidalFiniteCosetForm.coefficient ρ L s))

include hρ hℓ hU hc

 theorem form_add (s t w : S) :
    CuspidalFiniteCosetForm.form ρ ℓ U (s + t) w =
      CuspidalFiniteCosetForm.form ρ ℓ U s w + CuspidalFiniteCosetForm.form ρ ℓ U t w :=
  (CuspidalFiniteCosetForm.unitarization_noT2 ρ hρ ℓ hℓ U hU
    (hc ℓ (smoothFunctional ρ ℓ U hU))).2.1 s t w

 theorem form_smul (a : ℂ) (s w : S) :
    CuspidalFiniteCosetForm.form ρ ℓ U (a • s) w = a * CuspidalFiniteCosetForm.form ρ ℓ U s w :=
  (CuspidalFiniteCosetForm.unitarization_noT2 ρ hρ ℓ hℓ U hU
    (hc ℓ (smoothFunctional ρ ℓ U hU))).2.2.1 a s w

 theorem form_hermitian (s w : S) :
    CuspidalFiniteCosetForm.form ρ ℓ U s w = star (CuspidalFiniteCosetForm.form ρ ℓ U w s) :=
  (CuspidalFiniteCosetForm.unitarization_noT2 ρ hρ ℓ hℓ U hU
    (hc ℓ (smoothFunctional ρ ℓ U hU))).2.2.2.2.2.1 s w

 theorem form_real (s : S) : (CuspidalFiniteCosetForm.form ρ ℓ U s s).im = 0 :=
  ((CuspidalFiniteCosetForm.unitarization_noT2 ρ hρ ℓ hℓ U hU
    (hc ℓ (smoothFunctional ρ ℓ U hU))).2.2.2.2.2.2.1 s).1

 theorem form_pos (s : S) (hs : s ≠ 0) : 0 < (CuspidalFiniteCosetForm.form ρ ℓ U s s).re :=
  (CuspidalFiniteCosetForm.unitarization_noT2 ρ hρ ℓ hℓ U hU
    (hc ℓ (smoothFunctional ρ ℓ U hU))).2.2.2.2.2.2.2.1 s hs

 theorem form_invariant (g : G) (s w : S) :
    CuspidalFiniteCosetForm.form ρ ℓ U (ρ g s) (ρ g w) = CuspidalFiniteCosetForm.form ρ ℓ U s w :=
  (CuspidalFiniteCosetForm.unitarization_noT2 ρ hρ ℓ hℓ U hU
    (hc ℓ (smoothFunctional ρ ℓ U hU))).2.2.2.2.2.2.2.2.1 g s w

 theorem form_coefficient_compact (s w : S) :
    HasCompactSupport (fun g => CuspidalFiniteCosetForm.form ρ ℓ U (ρ g s) w) := by
  obtain ⟨L, hL, hs⟩ :=
    (CuspidalFiniteCosetForm.unitarization_noT2 ρ hρ ℓ hℓ U hU
      (hc ℓ (smoothFunctional ρ ℓ U hU))).2.2.2.2.2.2.2.2.2 w
  have he : CuspidalFiniteCosetForm.coefficient ρ L s =
      (fun g => CuspidalFiniteCosetForm.form ρ ℓ U (ρ g s) w) := by
    funext g
    exact hL (ρ g s)
  rw [← he]
  exact hc L hs s

 theorem section_smooth (W : CompactOpenLevel G) (s w : S)
    (F : EqSections (CompactInductionProjectivity.inducingSubgroup W)
      (Representation.trivial ℂ (CompactInductionProjectivity.inducingSubgroup W) ℂ) 1)
    (hF : ∀ g, F.val g = CuspidalFiniteCosetForm.form ρ ℓ U (ρ g s) w) :
    F ∈ SmoothInd (CompactInductionProjectivity.inducingSubgroup W)
      (Representation.trivial ℂ (CompactInductionProjectivity.inducingSubgroup W) ℂ) 1 := by
  apply (mem_smoothSubmodule _ _).mpr
  obtain ⟨J, hJ⟩ := hρ s
  refine ⟨J, ?_⟩
  intro j hj
  apply Subtype.ext
  funext g
  change F.val (g * j) = F.val g
  simp only [hF, map_mul, Module.End.mul_apply, hJ j hj]

 theorem section_compact (s w : S) (W : CompactOpenLevel G) :
    HasCompactSupportModH (CompactInductionProjectivity.inducingSubgroup W)
      (fun g => CuspidalFiniteCosetForm.form ρ ℓ U (ρ g s) w) := by
  let H := CompactInductionProjectivity.inducingSubgroup W
  letI : DiscreteTopology (SectionCosetSpace H) := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro c
    rw [isOpen_coinduced]
    have heq : (Quotient.mk (QuotientGroup.rightRel H)) ⁻¹' {c} =
        (fun g : G => c.out * g⁻¹) ⁻¹' (H : Set G) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      conv_lhs => rw [← Quotient.out_eq c]
      rw [Quotient.eq, QuotientGroup.rightRel_apply]
      rfl
    change IsOpen ((Quotient.mk (QuotientGroup.rightRel H)) ⁻¹' {c})
    rw [heq]
    exact W.toOpenSubgroup.isOpen.preimage (continuous_const.mul continuous_inv)
  have hcpt := form_coefficient_compact ρ hρ ℓ hℓ U hU hc s w
  have him := hcpt.isCompact.image
    (continuous_quotient_mk' : Continuous (Quotient.mk (QuotientGroup.rightRel H)))
  apply him.of_isClosed_subset isClosed_closure
  apply closure_minimal _ him.isClosed
  exact Set.image_mono subset_closure

end DedekindZetaZeroFree.CuspidalProjectiveRetractProof

end

section

namespace DedekindZetaZeroFree.CuspidalProjectiveRetract

open scoped Topology

variable {G S : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [AddCommGroup S] [Module ℂ S]

def CompactSmoothCoefficients (ρ : Representation ℂ G S) : Prop :=
  ∀ L : Module.Dual ℂ S, SmoothVector ρ.dual L →
    ∀ s : S, HasCompactSupport (CuspidalFiniteCosetForm.coefficient ρ L s)

noncomputable def beta (ρ : Representation ℂ G S) (ℓ : Module.Dual ℂ S)
    (U : CompactOpenLevel G) (s t : S) : ℂ :=
  CuspidalFiniteCosetForm.form ρ ℓ U s t

section ExplicitMaps

variable (ρ : Representation ℂ G S) [ρ.IsIrreducible]
    (hρ : SmoothRepresentation ρ) (ℓ : Module.Dual ℂ S) (hℓ : ℓ ≠ 0)
    (U : CompactOpenLevel G) (hU : CuspidalFiniteCosetForm.FixesFunctional ρ U ℓ)
    (hc : CompactSmoothCoefficients ρ) (W : CompactOpenLevel G)
    (v₀ : fixedSubmodule ρ (CompactInductionProjectivity.inducingSubgroup W))

noncomputable def coefficientEmbedding
    (ρ : Representation ℂ G S) [ρ.IsIrreducible]
    (hρ : SmoothRepresentation ρ) (ℓ : Module.Dual ℂ S) (hℓ : ℓ ≠ 0)
    (U : CompactOpenLevel G) (hU : CuspidalFiniteCosetForm.FixesFunctional ρ U ℓ)
    (hc : CompactSmoothCoefficients ρ) (W : CompactOpenLevel G)
    (v₀ : fixedSubmodule ρ (CompactInductionProjectivity.inducingSubgroup W)) :
    Representation.IntertwiningMap ρ (CompactInductionProjectivity.representation W) where
  toLinearMap :=
    { toFun := fun s => ⟨⟨⟨fun g => beta ρ ℓ U (ρ g s) v₀.val,
          by
            intro u g
            change beta ρ ℓ U (ρ ((u : G) * g) s) v₀.val =
              (1 : ℂ) • beta ρ ℓ U (ρ g s) v₀.val
            rw [one_smul, map_mul, Module.End.mul_apply]
            have hv := v₀.property u
            change ρ (u : G) v₀.val = v₀.val at hv
            simpa only [hv, beta] using
              CuspidalProjectiveRetractProof.form_invariant ρ hρ ℓ hℓ U hU hc (u : G) (ρ g s) v₀.val⟩,
          by
            exact CuspidalProjectiveRetractProof.section_smooth ρ hρ ℓ hℓ U hU hc W s v₀.val _
              (fun g => rfl)⟩,
        by exact CuspidalProjectiveRetractProof.section_compact ρ hρ ℓ hℓ U hU hc s v₀.val W⟩
      map_add' := by
        intro s t
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        funext g
        change beta ρ ℓ U (ρ g (s + t)) v₀.val = _
        rw [map_add]
        exact CuspidalProjectiveRetractProof.form_add ρ hρ ℓ hℓ U hU hc _ _ _
      map_smul' := by
        intro a s
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        funext g
        change beta ρ ℓ U (ρ g (a • s)) v₀.val = _
        rw [map_smul]
        exact CuspidalProjectiveRetractProof.form_smul ρ hρ ℓ hℓ U hU hc _ _ _ }
  isIntertwining' := by
    intro h
    apply LinearMap.ext
    intro s
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    funext g
    change beta ρ ℓ U (ρ g (ρ h s)) v₀.val = beta ρ ℓ U (ρ (g * h) s) v₀.val
    rw [map_mul, Module.End.mul_apply]

@[simp] theorem coefficientEmbedding_apply (s : S) (g : G) :
    CompactInductionProjectivity.sectionValue W
      (coefficientEmbedding ρ hρ ℓ hℓ U hU hc W v₀ s) g =
    beta ρ ℓ U (ρ g s) v₀.val := rfl

noncomputable def unnormalizedRetraction :
    Representation.IntertwiningMap (CompactInductionProjectivity.representation W) ρ :=
  CompactInductionProjectivity.finiteSumMap W ρ v₀

theorem unnormalizedRetraction_apply (F : CompactInductionProjectivity.P W) :
    unnormalizedRetraction ρ W v₀ F =
      ∑ c ∈ (CompactInductionProjectivity.finiteSupportEquiv W F).support,
        (CompactInductionProjectivity.finiteSupportEquiv W F) c • ρ c.out⁻¹ v₀.val := by
  rfl

noncomputable def coefficientSquareSum : ℝ :=
  ∑ c ∈ (CompactInductionProjectivity.finiteSupportEquiv W
      (coefficientEmbedding ρ hρ ℓ hℓ U hU hc W v₀ v₀.val)).support,
    ‖beta ρ ℓ U (ρ c.out v₀.val) v₀.val‖ ^ 2

theorem pairing_unnormalized_composite :
    beta ρ ℓ U
      (unnormalizedRetraction ρ W v₀
        (coefficientEmbedding ρ hρ ℓ hℓ U hU hc W v₀ v₀.val)) v₀.val =
    (coefficientSquareSum ρ hρ ℓ hℓ U hU hc W v₀ : ℂ) := by
  classical
  obtain ⟨L, hL, hsL⟩ := (CuspidalFiniteCosetForm.unitarization ρ hρ ℓ hℓ U hU
    (hc ℓ (CuspidalProjectiveRetractProof.smoothFunctional ρ ℓ U hU))).2.2.2.2.2.2.2.2.2 v₀.val
  change CuspidalFiniteCosetForm.form ρ ℓ U _ v₀.val = _
  rw [← hL]
  rw [unnormalizedRetraction_apply, map_sum]
  unfold coefficientSquareSum
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro c hc'
  rw [map_smul, hL]
  change _ * beta ρ ℓ U (ρ c.out⁻¹ v₀.val) v₀.val = _
  have hinv : beta ρ ℓ U (ρ c.out⁻¹ v₀.val) v₀.val =
      star (beta ρ ℓ U (ρ c.out v₀.val) v₀.val) := by
    have hi := CuspidalProjectiveRetractProof.form_invariant ρ hρ ℓ hℓ U hU hc
      c.out (ρ c.out⁻¹ v₀.val) v₀.val
    simp only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply] at hi
    unfold beta
    rw [← hi]
    exact CuspidalProjectiveRetractProof.form_hermitian ρ hρ ℓ hℓ U hU hc _ _
  rw [hinv]
  change beta ρ ℓ U (ρ c.out v₀.val) v₀.val * star (beta ρ ℓ U (ρ c.out v₀.val) v₀.val) = _
  simpa only [Complex.normSq_eq_norm_sq, starRingEnd_apply] using
    Complex.mul_conj (beta ρ ℓ U (ρ c.out v₀.val) v₀.val)

theorem coefficientSquareSum_pos (hv₀ : v₀.val ≠ 0) :
    0 < coefficientSquareSum ρ hρ ℓ hℓ U hU hc W v₀ := by
  classical
  have hp := CuspidalProjectiveRetractProof.form_pos ρ hρ ℓ hℓ U hU hc v₀.val hv₀
  have hb : beta ρ ℓ U v₀.val v₀.val ≠ 0 := by
    intro hz
    change 0 < (beta ρ ℓ U v₀.val v₀.val).re at hp
    rw [hz, Complex.zero_re] at hp
    exact (lt_irrefl 0 hp)
  let c₁ : CompactInductionProjectivity.Cosets W := Quotient.mk _ (1 : G)
  have he : beta ρ ℓ U (ρ c₁.out v₀.val) v₀.val = beta ρ ℓ U v₀.val v₀.val := by
    have hh := CompactInductionProjectivity.finiteSupportEquiv_apply W
      (coefficientEmbedding ρ hρ ℓ hℓ U hU hc W v₀ v₀.val) 1
    change beta ρ ℓ U (ρ c₁.out v₀.val) v₀.val =
      CompactInductionProjectivity.sectionValue W
        (coefficientEmbedding ρ hρ ℓ hℓ U hU hc W v₀ v₀.val) 1 at hh
    simpa only [coefficientEmbedding_apply, map_one, Module.End.one_apply] using hh
  unfold coefficientSquareSum
  apply Finset.sum_pos'
  · intro c hc'; exact sq_nonneg _
  · refine ⟨c₁, ?_, ?_⟩
    · apply Finsupp.mem_support_iff.mpr
      change beta ρ ℓ U (ρ c₁.out v₀.val) v₀.val ≠ 0
      rwa [he]
    · rw [he]
      exact sq_pos_of_pos (norm_pos_iff.mpr hb)

theorem positive_scalar_composite
    [Nontrivial S]
    (hcompactOpen : ∀ N ∈ 𝓝 (1 : G),
      ∃ J : CompactOpenLevel G, (J.toOpenSubgroup : Set G) ⊆ N)
    (hadmissible : Admissible ρ) (hv₀ : v₀.val ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
      (unnormalizedRetraction ρ W v₀).comp
        (coefficientEmbedding ρ hρ ℓ hℓ U hU hc W v₀) =
          (c : ℂ) • Representation.IntertwiningMap.id ρ ∧
      c = coefficientSquareSum ρ hρ ℓ hℓ U hU hc W v₀ /
        (beta ρ ℓ U v₀.val v₀.val).re := by
  obtain ⟨a, ha⟩ := admissible_irreducible_endomorphism_scalar hcompactOpen ρ hρ hadmissible
    ((unnormalizedRetraction ρ W v₀).comp (coefficientEmbedding ρ hρ ℓ hℓ U hU hc W v₀))
  have hav : unnormalizedRetraction ρ W v₀
      (coefficientEmbedding ρ hρ ℓ hℓ U hU hc W v₀ v₀.val) = a • v₀.val := by
    have hh := congrArg (fun T : S →ₗ[ℂ] S => T v₀.val) ha
    exact hh
  have hp := CuspidalProjectiveRetractProof.form_pos ρ hρ ℓ hℓ U hU hc v₀.val hv₀
  have hr := CuspidalProjectiveRetractProof.form_real ρ hρ ℓ hℓ U hU hc v₀.val
  change 0 < (beta ρ ℓ U v₀.val v₀.val).re at hp
  change (beta ρ ℓ U v₀.val v₀.val).im = 0 at hr
  have hb : beta ρ ℓ U v₀.val v₀.val = ((beta ρ ℓ U v₀.val v₀.val).re : ℂ) := by
    apply Complex.ext <;> simp [hr]
  have hpair := pairing_unnormalized_composite ρ hρ ℓ hℓ U hU hc W v₀
  rw [hav] at hpair
  change CuspidalFiniteCosetForm.form ρ ℓ U (a • v₀.val) v₀.val = _ at hpair
  rw [CuspidalProjectiveRetractProof.form_smul ρ hρ ℓ hℓ U hU hc] at hpair
  change a * beta ρ ℓ U v₀.val v₀.val = _ at hpair
  rw [hb] at hpair
  let c := coefficientSquareSum ρ hρ ℓ hℓ U hU hc W v₀ / (beta ρ ℓ U v₀.val v₀.val).re
  have hac : a = (c : ℂ) := by
    apply (mul_left_inj' (show ((beta ρ ℓ U v₀.val v₀.val).re : ℂ) ≠ 0 by
      exact_mod_cast ne_of_gt hp)).mp
    rw [hpair]
    dsimp [c]
    rw [Complex.ofReal_div]
    exact (div_mul_cancel₀ _ (show ((beta ρ ℓ U v₀.val v₀.val).re : ℂ) ≠ 0 by
      exact_mod_cast ne_of_gt hp)).symm
  refine ⟨c, div_pos (coefficientSquareSum_pos ρ hρ ℓ hℓ U hU hc W v₀ hv₀) hp, ?_, rfl⟩
  apply Representation.IntertwiningMap.ext
  rw [ha, hac]
  rfl

noncomputable def normalizedRetraction (c : ℝ) :
    Representation.IntertwiningMap (CompactInductionProjectivity.representation W) ρ :=
  ((c : ℂ)⁻¹) • unnormalizedRetraction ρ W v₀

theorem normalizedRetraction_comp (c : ℝ) (hcpos : 0 < c)
    (hscalar : (unnormalizedRetraction ρ W v₀).comp
      (coefficientEmbedding ρ hρ ℓ hℓ U hU hc W v₀) =
        (c : ℂ) • Representation.IntertwiningMap.id ρ) :
    (normalizedRetraction ρ W v₀ c).comp
      (coefficientEmbedding ρ hρ ℓ hℓ U hU hc W v₀) =
        Representation.IntertwiningMap.id ρ := by
  rw [normalizedRetraction, Representation.IntertwiningMap.smul_comp, hscalar, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast ne_of_gt hcpos), one_smul]

end ExplicitMaps

theorem exists_explicit_retract [Nontrivial S]
    (hcompactOpen : ∀ N ∈ 𝓝 (1 : G),
      ∃ J : CompactOpenLevel G, (J.toOpenSubgroup : Set G) ⊆ N)
    (ρ : Representation ℂ G S) [ρ.IsIrreducible]
    (hρ : SmoothRepresentation ρ) (hadmissible : Admissible ρ)
    (hc : CompactSmoothCoefficients ρ) :
    ∃ (ℓ : Module.Dual ℂ S) (U W : CompactOpenLevel G),
      ℓ ≠ 0 ∧ CuspidalFiniteCosetForm.FixesFunctional ρ U ℓ ∧
      ∃ v₀ : fixedSubmodule ρ (CompactInductionProjectivity.inducingSubgroup W),
        v₀.val ≠ 0 ∧ ∃ c : ℝ, 0 < c ∧
        ∃ j : Representation.IntertwiningMap ρ (CompactInductionProjectivity.representation W),
        ∃ r₀ r : Representation.IntertwiningMap (CompactInductionProjectivity.representation W) ρ,
          (∀ (s : S) (g : G), CompactInductionProjectivity.sectionValue W (j s) g =
            beta ρ ℓ U (ρ g s) v₀.val) ∧
          r₀ = unnormalizedRetraction ρ W v₀ ∧
          r₀.comp j = (c : ℂ) • Representation.IntertwiningMap.id ρ ∧
          r = ((c : ℂ)⁻¹) • r₀ ∧ r.comp j = Representation.IntertwiningMap.id ρ := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : S)
  obtain ⟨ℓ, hℓsmooth, hℓv⟩ :=
    exists_smooth_dual_separating hcompactOpen ρ hρ hadmissible v hv
  have hℓ : ℓ ≠ 0 := by
    intro h
    exact hℓv (by rw [h]; rfl)
  have hBasis : ∀ J : OpenSubgroup G, ∃ U : CompactOpenLevel G,
      U.toOpenSubgroup ≤ J := by
    intro J
    obtain ⟨U, hU⟩ := hcompactOpen (J : Set G) (J.isOpen.mem_nhds J.one_mem)
    exact ⟨U, hU⟩
  obtain ⟨U, hU⟩ := CuspidalFiniteCosetForm.exists_fixing_level hBasis ρ ℓ hℓsmooth
  obtain ⟨W, hW⟩ := (smoothVector_iff_compactOpen_fixed hcompactOpen ρ v).mp (hρ v)
  let v₀ : fixedSubmodule ρ (CompactInductionProjectivity.inducingSubgroup W) := ⟨v, hW⟩
  obtain ⟨c, hcpos, hscalar, hnorm⟩ :=
    positive_scalar_composite ρ hρ ℓ hℓ U hU hc W v₀ hcompactOpen hadmissible hv
  refine ⟨ℓ, U, W, hℓ, hU, v₀, hv, c, hcpos,
    coefficientEmbedding ρ hρ ℓ hℓ U hU hc W v₀,
    unnormalizedRetraction ρ W v₀, normalizedRetraction ρ W v₀ c,
    ?_, rfl, hscalar, rfl, ?_⟩
  · intro s g
    rfl
  · exact normalizedRetraction_comp ρ hρ ℓ hℓ U hU hc W v₀ c hcpos hscalar

theorem lift_equivariant_surjection [Nontrivial S]
    (hcompactOpen : ∀ N ∈ 𝓝 (1 : G),
      ∃ J : CompactOpenLevel G, (J.toOpenSubgroup : Set G) ⊆ N)
    (ρ : Representation ℂ G S) [ρ.IsIrreducible]
    (hρ : SmoothRepresentation ρ) (hadmissible : Admissible ρ)
    (hc : CompactSmoothCoefficients ρ)
    {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (σ : Representation ℂ G X) (τ : Representation ℂ G Y)
    (hσ : SmoothRepresentation σ) (hτ : SmoothRepresentation τ)
    (q : Representation.IntertwiningMap σ τ) (hq : Function.Surjective q)
    (f : Representation.IntertwiningMap ρ τ) :
    ∃ f' : Representation.IntertwiningMap ρ σ, q.comp f' = f := by
  obtain ⟨ℓ, U, W, hℓ, hU, v₀, hv₀, c, hcpos, j, r₀, r, hform, hr₀, hscalar, hr, hrj⟩ :=
    exists_explicit_retract hcompactOpen ρ hρ hadmissible hc
  obtain ⟨T', hT'⟩ := CompactInductionProjectivity.lift_equivariant_surjection W hcompactOpen
    σ τ hσ hτ q hq (f.comp r)
  refine ⟨T'.comp j, ?_⟩
  calc q.comp (T'.comp j) = (q.comp T').comp j := by ext v; rfl
    _ = (f.comp r).comp j := by rw [hT']
    _ = f.comp (r.comp j) := by ext v; rfl
    _ = f.comp (Representation.IntertwiningMap.id ρ) := by rw [hrj]
    _ = f := by ext v; rfl

end DedekindZetaZeroFree.CuspidalProjectiveRetract

end

end
