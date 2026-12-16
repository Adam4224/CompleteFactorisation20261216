-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0255
public import DZ436.P0256
public import DZ436.P0254
public import DZ436.P0258
public import DZ436.P0259

@[expose] public section

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.OpenCell.SmoothCovariantExtension
section








section

open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory
namespace DedekindZetaZeroFree.KPRankOneBruhatKernelTransport
open KPLocalPrincipalSeries KPLocalStoneVonNeumann KPRankOneShellContinuation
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

 def muMat (s : LocalField F q) : KubotaRankTwo.GL2 (LocalField F q) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; -1, -s]
    (by simp [Matrix.det_fin_two])

private lemma weylMat_mul_muMat (s : LocalField F q) :
    (KubotaRankTwo.d (LocalField F q) (-1) 1 *
        KPStandardLocalRootLifts.weylSwap (LocalField F q)) * muMat F q s =
      KubotaRankTwo.n (LocalField F q) s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [KubotaRankTwo.coe_n, KubotaRankTwo.coe_d, muMat,
      KPStandardLocalRootLifts.weylSwap, Matrix.mul_apply]

private lemma proj_openCoordinate (B : Binding F ζ hζ q A P) (s : LocalField F q) :
    A.projection (openCoordinate F ζ hζ q s) =
      Matrix.ProjGenLinGroup.mk (muMat F q s) := by
  have hsw : A.projection (signedWeyl F ζ hζ q) =
      Matrix.ProjGenLinGroup.mk
        (KubotaRankTwo.d (LocalField F q) (-1) 1 *
          KPStandardLocalRootLifts.weylSwap (LocalField F q)) := by
    rw [signedWeyl, B.projection_eq]
    rfl
  have hinv : (KubotaRankTwo.d (LocalField F q) (-1) 1 *
        KPStandardLocalRootLifts.weylSwap (LocalField F q))⁻¹ *
      KubotaRankTwo.n (LocalField F q) s = muMat F q s := by
    rw [← weylMat_mul_muMat F q s]; group
  rw [openCoordinate, map_mul, map_inv, hsw]
  rw [nLift, KPPGLLocalCover.N, B.projection_eq]
  rw [show (KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) s).g =
    KubotaRankTwo.n (LocalField F q) s from rfl]
  rw [← map_inv, ← map_mul, hinv]

theorem open_cell_decomposition_unique (B : Binding F ζ hζ q A P)
    (b₁ b₂ : A.B) (s₁ s₂ : LocalField F q)
    (h : (b₁ : Cover F ζ hζ q) * openCoordinate F ζ hζ q s₁ =
      (b₂ : Cover F ζ hζ q) * openCoordinate F ζ hζ q s₂) :
    b₁ = b₂ ∧ s₁ = s₂ := by

  obtain ⟨t₁, ht₁⟩ := A.borel_decomposition b₁
  obtain ⟨t₂, ht₂⟩ := A.borel_decomposition b₂
  have hb₁ : (b₁ : Cover F ζ hζ q) =
      (A.torus (A.retract b₁) : Cover F ζ hζ q) *
        (A.upperRoot t₁ : Cover F ζ hζ q) := congrArg Subtype.val ht₁
  have hb₂ : (b₂ : Cover F ζ hζ q) =
      (A.torus (A.retract b₂) : Cover F ζ hζ q) *
        (A.upperRoot t₂ : Cover F ζ hζ q) := congrArg Subtype.val ht₂

  have hp₁ : A.projection (b₁ : Cover F ζ hζ q) =
      Matrix.ProjGenLinGroup.mk
        (KubotaRankTwo.d (LocalField F q) (A.coordinate (A.retract b₁)) 1 *
          KubotaRankTwo.n (LocalField F q) (Multiplicative.toAdd t₁)) := by
    rw [hb₁, map_mul, A.torus_projection, A.upperRoot_projection, ← map_mul]
  have hp₂ : A.projection (b₂ : Cover F ζ hζ q) =
      Matrix.ProjGenLinGroup.mk
        (KubotaRankTwo.d (LocalField F q) (A.coordinate (A.retract b₂)) 1 *
          KubotaRankTwo.n (LocalField F q) (Multiplicative.toAdd t₂)) := by
    rw [hb₂, map_mul, A.torus_projection, A.upperRoot_projection, ← map_mul]

  have hproj : A.projection (b₁ : Cover F ζ hζ q) *
        A.projection (openCoordinate F ζ hζ q s₁) =
      A.projection (b₂ : Cover F ζ hζ q) *
        A.projection (openCoordinate F ζ hζ q s₂) := by
    rw [← map_mul, ← map_mul, h]
  rw [proj_openCoordinate F ζ hζ q A P B s₁, proj_openCoordinate F ζ hζ q A P B s₂,
    hp₁, hp₂, ← map_mul, ← map_mul] at hproj

  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hproj
  have h10 := congrArg (fun g : KubotaRankTwo.GL2 (LocalField F q) =>
      (g : Matrix (Fin 2) (Fin 2) (LocalField F q)) 1 0) hu
  have h11 := congrArg (fun g : KubotaRankTwo.GL2 (LocalField F q) =>
      (g : Matrix (Fin 2) (Fin 2) (LocalField F q)) 1 1) hu

  simp [Matrix.GeneralLinearGroup.coe_mul, muMat, KubotaRankTwo.coe_n,
    KubotaRankTwo.coe_d, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply,
    Fin.sum_univ_two] at h10 h11
  have hu1 : (u : LocalField F q) = 1 := by rw [h10]; simp
  have hs : s₁ = s₂ := by
    rw [hu1, mul_one] at h11
    exact h11
  refine ⟨?_, hs⟩
  have hx : openCoordinate F ζ hζ q s₁ = openCoordinate F ζ hζ q s₂ := by rw [hs]
  rw [hx] at h
  exact Subtype.ext (mul_right_cancel h)

end
end DedekindZetaZeroFree.KPRankOneBruhatKernelTransport

end

section

namespace DedekindZetaZeroFree.KPRankOneBruhatKernelTransport
noncomputable section
set_option autoImplicit false

theorem covariant_extension_of_unique_coordinates
    {G X V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (S : Subgroup G) (ρ : Representation ℂ S V) (c : X → G)
    (hunique : ∀ (b₁ b₂ : S) (x₁ x₂ : X),
      (b₁ : G) * c x₁ = (b₂ : G) * c x₂ → b₁ = b₂ ∧ x₁ = x₂)
    (φ : X → V) :
    ∃ f : G → V,
      (∀ (b : S) (g : G), f ((b : G) * g) = ρ b (f g)) ∧
      (∀ x, f (c x) = φ x) ∧
      (∀ g, (¬ ∃ (b : S) (x : X), g = (b : G) * c x) → f g = 0) := by
  classical

  have key : ∀ g, (∃ (b : S) (x : X), g = (b : G) * c x) →
      ∃ v : V, ∀ (b : S) (x : X), g = (b : G) * c x → v = ρ b (φ x) := by
    rintro g ⟨b₀, x₀, h₀⟩
    refine ⟨ρ b₀ (φ x₀), ?_⟩
    intro b x h
    obtain ⟨hb, hx⟩ := hunique b b₀ x x₀ (h.symm.trans h₀)
    simp only [hb, hx]
  let f : G → V := fun g =>
    if h : ∃ (b : S) (x : X), g = (b : G) * c x then (key g h).choose else 0
  refine ⟨f, ?_, ?_, ?_⟩
  ·
    intro b g
    by_cases hg : ∃ (b' : S) (x' : X), g = (b' : G) * c x'
    · obtain ⟨b', x', hx'⟩ := hg
      have hmem : ∃ (b' : S) (x' : X), g = (b' : G) * c x' := ⟨b', x', hx'⟩
      have h1 : f g = ρ b' (φ x') := by
        simp only [f, dif_pos hmem]
        exact (key g hmem).choose_spec b' x' hx'
      have hbg : ∃ (b'' : S) (x'' : X), (b : G) * g = (b'' : G) * c x'' :=
        ⟨b * b', x', by rw [hx', Subgroup.coe_mul]; group⟩
      have h2 : f ((b : G) * g) = ρ (b * b') (φ x') := by
        simp only [f, dif_pos hbg]
        exact (key ((b : G) * g) hbg).choose_spec (b * b') x'
          (by rw [hx', Subgroup.coe_mul]; group)
      rw [h1, h2, map_mul, Module.End.mul_apply]
    ·
      have hbg : ¬ ∃ (b'' : S) (x'' : X), (b : G) * g = (b'' : G) * c x'' := by
        rintro ⟨b'', x'', hx''⟩
        apply hg
        refine ⟨b⁻¹ * b'', x'', ?_⟩
        have h1 : (b : G) * g = (b : G) * (((b⁻¹ * b'' : S) : G) * c x'') := by
          rw [hx'', Subgroup.coe_mul, Subgroup.coe_inv]
          group
        exact mul_left_cancel h1
      simp only [f, dif_neg hg, dif_neg hbg, map_zero]
  · intro x
    have hc : ∃ (b : S) (x' : X), c x = (b : G) * c x' := ⟨1, x, by simp⟩
    simp only [f, dif_pos hc]
    rw [(key (c x) hc).choose_spec 1 x (by simp), map_one]
    simp
  · intro g hg
    simp only [f, dif_neg hg]

end
end DedekindZetaZeroFree.KPRankOneBruhatKernelTransport

end

section

open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open scoped Topology
namespace DedekindZetaZeroFree.KPRankOneBruhatKernelTransport.OpenCellSmoothnessSteps
open KPJacquetBruhatCharts KPLocalSmoothRepresentation
open KPLocalPrincipalSeries KPLocalStoneVonNeumann KPRankOneShellContinuation
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))
variable [ValuativeRel (LocalField F q)] [IsNonarchimedeanLocalField (LocalField F q)]
variable {H D : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CommGroup D] [Finite D]
variable {T : LocalHeisenbergData H D}
variable (A : LocalBorelData (K := LocalField F q) (G := Cover F ζ hζ q) T)
variable (P : Polarization T)

private theorem localAbs_lc : IsLocallyConstant (fun y : (LocalField F q)ˣ => localAbs (LocalField F q) y) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  have he : {x : LocalField F q | valuation (LocalField F q) x = valuation (LocalField F q) (y : LocalField F q)} ∈ nhds (y : LocalField F q) := by
    rw [IsValuativeTopology.mem_nhds_iff]
    refine ⟨Units.mk0 (valuation (LocalField F q) (y : LocalField F q)) (by simp), ?_⟩
    rintro x ⟨t, ht, rfl⟩
    exact Valuation.map_eq_of_sub_lt _ (by simpa using ht)
  have hc := (Units.continuous_val (M := LocalField F q)).continuousAt (x := y)
  filter_upwards [hc.preimage_mem_nhds he] with x hx
  change valuation (LocalField F q) (x : LocalField F q) = valuation (LocalField F q) (y : LocalField F q) at hx
  simp only [localAbs, hx]

private theorem smooth_pullback {G V J : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (hρ : SmoothRepresentation ρ) (j : J →* G) (hj : Continuous j) :
    SmoothRepresentation (ρ.comp j) := by
  intro v
  obtain ⟨U, hU⟩ := hρ v
  refine ⟨U.comap j hj, ?_⟩
  intro x hx
  exact hU (j x) hx

private theorem inducingAction_smooth (ε : Sign) (z : ℂ) : SmoothRepresentation (inducingAction A P ε z) := by
  have hb : SmoothRepresentation (borelAction A P ε) := by
    cases ε
    · exact smooth_pullback (tau P) (tau_smooth T P) A.retract A.retract_continuous
    · exact smooth_pullback (tau P) (tau_smooth T P)
        (A.weyl.toMulEquiv.toMonoidHom.comp A.retract)
        (A.weyl.continuous.comp A.retract_continuous)
  let a : A.B →* ℂˣ := {
    toFun b := Units.mk0 (inducingScalar A z b) (by
      simp [inducingScalar, deltaHalf, normPower])
    map_one' := by
      apply Units.ext
      simpa [inducingScalar, deltaHalf, normPower, localAbs_one]
    map_mul' x y := by
      apply Units.ext
      simp only [Units.val_mk0, Units.val_mul, inducingScalar, deltaHalf]
      simp only [normPower, map_mul, localAbs_mul,
        Real.log_mul (ne_of_gt (localAbs_pos _ _)) (ne_of_gt (localAbs_pos _ _)),
        Complex.ofReal_add, mul_add, Complex.exp_add]
      ring }
  have ha : IsLocallyConstant a := by
    have hc := (localAbs_lc F q).comp_continuous
      (A.coordinate_continuous.comp A.retract_continuous)
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro b
    filter_upwards [hc.eventually_eq b] with c hc
    apply Units.ext
    change inducingScalar A z c = inducingScalar A z b
    change localAbs (LocalField F q) (A.coordinate (A.retract c)) = localAbs (LocalField F q) (A.coordinate (A.retract b)) at hc
    simp only [inducingScalar, deltaHalf, normPower, hc]
  let U : OpenSubgroup A.B := ⟨a.ker, ha.isOpen_fiber 1⟩
  intro v
  obtain ⟨J, hJ⟩ := hb v
  refine ⟨J ⊓ U, ?_⟩
  intro b hb
  have he : inducingScalar A z b = 1 := congrArg Units.val hb.2
  change inducingScalar A z b • borelAction A P ε b v = v
  rw [he, hJ b hb.1, one_smul]

private theorem kernel_mem (B : Binding F ζ hζ q A P) (g : Cover F ζ hζ q)
    (hg : A.projection g = 1) : g ∈ A.B := by
  induction g using QuotientGroup.induction_on with
  | _ g =>
    change A.projection (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) g) = 1 at hg
    rw [B.projection_eq] at hg
    letI := KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr q)
    have he : Matrix.ProjGenLinGroup.mk g.g = Matrix.ProjGenLinGroup.mk 1 := by simpa using hg
    obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp he
    have he' : KPPGLLocalCover.projection F ζ hζ (Sum.inr q)
        (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) g) = 1 := by
      change KPPGLLocalCover.baseQuotient F (Sum.inr q) g.g = 1
      apply (QuotientGroup.eq_one_iff _).mpr
      refine ⟨u⁻¹, ?_⟩
      change Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹ = g.g
      have hu' := congrArg (fun a => a * Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹) hu
      simpa [← map_mul, mul_assoc] using hu'.symm
    have hm := he'
    rw [← MonoidHom.mem_ker, ← KPPGLLocalCover.range_centralInjection_eq_ker_projection] at hm
    obtain ⟨e, he⟩ := hm
    change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) g ∈ A.B
    rw [← he, ← B.central_eq]
    exact (A.torus (B.centralTorus e)).property

private theorem torus_surj (B : Binding F ζ hζ q A P) (y : (LocalField F q)ˣ) :
    ∃ h : H, A.coordinate h = y := by
  refine ⟨(A.cubeLift y : H) * (B.rootTorus y)⁻¹, ?_⟩
  rw [map_mul, map_inv, A.cube_coordinate, B.coordinate_eq]
  group

private theorem projection_eq_concrete (B : Binding F ζ hζ q A P) :
    A.projection = KPLocalSmoothRepresentation.projection F ζ hζ q := by
  apply MonoidHom.ext
  intro g
  induction g using QuotientGroup.induction_on with
  | _ g =>
    change A.projection (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) g) = _
    rw [B.projection_eq]
    change _ = KPLocalSmoothRepresentation.ordinaryPGLMap F q
      (KPPGLLocalCover.baseQuotient F (Sum.inr q) g.g)
    rw [KPLocalSmoothRepresentation.ordinaryPGLMap]
    rfl

private theorem borel_eq (B : Binding F ζ hζ q A P) :
    A.B = KPLocalSmoothRepresentation.Borel F ζ hζ q := by
  apply le_antisymm
  · intro b hb
    obtain ⟨t, ht⟩ := A.borel_decomposition ⟨b, hb⟩
    have hb' := congrArg Subtype.val ht
    have hp : A.projection b = Matrix.ProjGenLinGroup.mk
        (KubotaRankTwo.d (LocalField F q) (A.coordinate (A.retract ⟨b, hb⟩)) 1 *
          KubotaRankTwo.n (LocalField F q) (Multiplicative.toAdd t)) := by
      calc
        A.projection b = A.projection _ := congrArg A.projection hb'
        _ = _ := by rw [Subgroup.coe_mul, map_mul, A.torus_projection, A.upperRoot_projection, ← map_mul]
    rw [projection_eq_concrete F ζ hζ q A P B] at hp
    refine ⟨_, hp.symm, ?_⟩
    simp [KubotaRankTwo.d, KubotaRankTwo.n, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  · intro b hb
    obtain ⟨M, hM, h10⟩ := hb
    have hd := Matrix.GeneralLinearGroup.det_ne_zero M
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hd
    have ha : M 0 0 ≠ 0 := (mul_ne_zero_iff.mp hd).1
    have hh : M 1 1 ≠ 0 := (mul_ne_zero_iff.mp hd).2
    let y : (LocalField F q)ˣ := Units.mk0 (M 0 0 / M 1 1) (div_ne_zero ha hh)
    obtain ⟨h, he⟩ := torus_surj F ζ hζ q A P B y
    let b' : A.B := A.torus h * A.upperRoot (Multiplicative.ofAdd (M 0 1 / M 0 0))
    have hm : Matrix.ProjGenLinGroup.mk M = Matrix.ProjGenLinGroup.mk
        (KubotaRankTwo.d (LocalField F q) y 1 *
          KubotaRankTwo.n (LocalField F q) (M 0 1 / M 0 0)) := by
      apply Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr
      refine ⟨(Units.mk0 (M 1 1) hh)⁻¹, ?_⟩
      apply Units.ext
      simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Units.val_inv_eq_inv_val,
        Units.val_mk0]
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [KubotaRankTwo.d, KubotaRankTwo.n, Units.val_mul, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.GeneralLinearGroup.mkOfDetNeZero,
          Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, Matrix.diagonal_apply,
          y, h10] <;> try field_simp [ha, hh]
    have hp : A.projection b = A.projection (b' : Cover F ζ hζ q) := by
      rw [projection_eq_concrete F ζ hζ q A P B] at ⊢
      rw [← hM, hm]
      rw [← projection_eq_concrete F ζ hζ q A P B]
      change _ = A.projection ((A.torus h : Cover F ζ hζ q) * _)
      simp only [map_mul, A.torus_projection, A.upperRoot_projection, he]
      rfl
    have hk : b * (b' : Cover F ζ hζ q)⁻¹ ∈ A.B :=
      kernel_mem F ζ hζ q A P B _ (by rw [map_mul, map_inv, hp, mul_inv_cancel])
    simpa using A.B.mul_mem hk b'.property

private theorem orbit_lc {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hρ : SmoothRepresentation ρ) (v : V) :
    IsLocallyConstant (fun g => ρ g v) := by
  obtain ⟨J, hJ⟩ := hρ v
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨{x | g⁻¹ * x ∈ J},
    J.isOpen.preimage (continuous_const.mul continuous_id), ?_, ?_⟩
  · simpa using J.one_mem
  · intro x hx
    have he := congrArg (fun w => ρ g w) (hJ (g⁻¹ * x) hx)
    simpa only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] using he

private theorem compact_avoids_inverse {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [T1Space K] {S : Set K} (hS : IsCompact S) :
    ∃ U : Set K, IsOpen U ∧ 0 ∈ U ∧ ∀ y ∈ U, ∀ x ∈ S, y * x ≠ 1 := by
  have hO : IsOpen {p : K × K | p.1 * p.2 ≠ 1} :=
    isClosed_singleton.isOpen_compl.preimage (continuous_fst.mul continuous_snd)
  obtain ⟨U, V, hU, hV, h0, hSV, hUV⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : K))) hS hO
      (by rintro ⟨y, x⟩ ⟨hy, hx⟩; change y = 0 at hy; simp [hy])
  refine ⟨U, hU, h0 (Set.mem_singleton 0), ?_⟩
  intro y hy x hx
  exact hUV (show (y, x) ∈ U ×ˢ V from ⟨hy, hSV hx⟩)

private theorem chart_local_constancy
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ (KPLocalSmoothRepresentation.Borel F ζ hζ q) E)
    (hρ : SmoothRepresentation ρ) (f : Cover F ζ hζ q → E)
    (hcov : ∀ (b : KPLocalSmoothRepresentation.Borel F ζ hζ q) g,
      f ((b : Cover F ζ hζ q) * g) = ρ b (f g))
    (hlc : IsLocallyConstant (fun x : LocalField F q =>
      f (KPPGLLocalCover.W F ζ hζ (Sum.inr q) * nLift F ζ hζ q x)))
    (hcs : HasCompactSupport (fun x : LocalField F q =>
      f (KPPGLLocalCover.W F ζ hζ (Sum.inr q) * nLift F ζ hζ q x)))
    (hclosed : ∀ b : KPLocalSmoothRepresentation.Borel F ζ hζ q, f b = 0) :
    IsLocallyConstant f := by
  let ψ := fun x : LocalField F q => f (KPPGLLocalCover.W F ζ hζ (Sum.inr q) * nLift F ζ hζ q x)
  have hvalues (x : LocalField F q) : f (KPPGLLocalCover.W F ζ hζ (Sum.inr q) * KPLocalSmoothRepresentation.upperRoot F ζ hζ q (Multiplicative.ofAdd x)) = ψ x := rfl
  let m := KPAdelicCoverRestrictedProduct.depth F ζ hζ q
  have hm := KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q
  have hΩ := (charts_open_and_borel_closed F ζ hζ q m hm).1
  have hΔ := (charts_open_and_borel_closed F ζ hζ q m hm).2.1
  have hchart : IsLocallyConstant (fun p : Borel F ζ hζ q ×
      KPRankOneInduction.LocalField F q => f (omegaMap F ζ hζ q p).val) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro p
    have hb := ((orbit_lc ρ hρ (ψ p.2)).comp_continuous
      continuous_fst).eventually_eq p
    have hx := (hlc.comp_continuous continuous_snd).eventually_eq p
    filter_upwards [hb, hx] with q0 hqb hqx
    change ψ q0.2 = ψ p.2 at hqx
    change ρ q0.1 (ψ p.2) =
      ρ p.1 (ψ p.2) at hqb
    change f (q0.1.val * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        upperRoot F ζ hζ q (Multiplicative.ofAdd q0.2)) = _
    rw [mul_assoc, hcov, hvalues]
    change ρ q0.1 (ψ q0.2) = _
    rw [hqx]
    change ρ q0.1 (ψ p.2) = _
    rw [hqb]
    change _ = f (p.1.val * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        upperRoot F ζ hζ q (Multiplicative.ofAdd p.2))
    rw [mul_assoc, hcov, hvalues]
  exact (by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    by_cases hg : g ∈ omega F ζ hζ q
    · let q0 : omega F ζ hζ q := ⟨g, hg⟩
      have hc : IsLocallyConstant (fun q0 : omega F ζ hζ q => f q0.val) := by
        have hh := hchart.comp_continuous
          (omegaHomeomorph F ζ hζ q m hm).symm.continuous
        have heq : (fun x : omega F ζ hζ q =>
            f (omegaMap F ζ hζ q ((omegaHomeomorph F ζ hζ q m hm).symm x)).val) =
            (fun x => f x.val) := by
          funext x
          exact congrArg (fun y : omega F ζ hζ q => f y.val)
            ((omegaHomeomorph F ζ hζ q m hm).apply_symm_apply x)
        simpa only [Function.comp_def, heq] using hh
      have he := hc.eventually_eq q0
      rw [← hΩ.isOpenEmbedding_subtypeVal.map_nhds_eq q0]
      exact he
    · have hgB : g ∈ Borel F ζ hζ q := by
        change g ∈ (Borel F ζ hζ q : Set (FiniteCover F ζ hζ q))
        rw [← omega_complement F ζ hζ q]; exact hg
      have hgΔ : g ∈ delta F ζ hζ q := by
        have hh := (charts_cover F ζ hζ q) ▸ Set.mem_univ g
        exact hh.resolve_left hg
      let q0 : delta F ζ hζ q := ⟨g, hgΔ⟩
      have hy0 : deltaCoordinate F ζ hζ q q0 = 0 :=
        (closed_cell_coordinate F ζ hζ q q0).mp hgB
      obtain ⟨U, hU, h0U, havoid⟩ := compact_avoids_inverse hcs
      have hy : Continuous (deltaCoordinate F ζ hζ q) :=
        (continuous_snd.comp (deltaHomeomorph F ζ hζ q m hm).symm.continuous)
      have he : ∀ᶠ r : delta F ζ hζ q in nhds q0,
          deltaCoordinate F ζ hζ q r ∈ U :=
        hy.continuousAt.preimage_mem_nhds (hy0 ▸ hU.mem_nhds h0U)
      have heq : ∀ᶠ r : delta F ζ hζ q in nhds q0, f r.val = f g := by
        filter_upwards [he] with r hr
        have hg0 : f g = 0 := hclosed ⟨g, hgB⟩
        rw [hg0]
        by_cases hrΩ : r.val ∈ omega F ζ hζ q
        · let s : omega F ζ hζ q := ⟨r.val, hrΩ⟩
          let p := (omegaHomeomorph F ζ hζ q m hm).symm s
          have hp : (omegaMap F ζ hζ q p).val = r.val :=
            congrArg Subtype.val ((omegaHomeomorph F ζ hζ q m hm).apply_symm_apply s)
          have hpx : p.2 = (deltaCoordinate F ζ hζ q r)⁻¹ :=
            (overlap_coordinates F ζ hζ q r.val hrΩ r.property).1
          have hxS : p.2 ∉ tsupport (ψ : KPRankOneInduction.LocalField F q → E) := by
            intro hxS
            have hn := havoid _ hr _ hxS
            rw [hpx, mul_inv_cancel₀
              (overlap_coordinates F ζ hζ q r.val hrΩ r.property).2.2] at hn
            exact hn rfl
          rw [← hp]
          change f (p.1.val * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
            upperRoot F ζ hζ q (Multiplicative.ofAdd p.2)) = 0
          rw [mul_assoc, hcov, hvalues]
          change ρ p.1 (ψ p.2) = 0
          rw [image_eq_zero_of_notMem_tsupport hxS, map_zero]
        · have hrB : r.val ∈ Borel F ζ hζ q := by
            change r.val ∈ (Borel F ζ hζ q : Set (FiniteCover F ζ hζ q))
            rw [← omega_complement F ζ hζ q]; exact hrΩ
          exact hclosed ⟨r.val, hrB⟩
      rw [← hΔ.isOpenEmbedding_subtypeVal.map_nhds_eq q0]
      exact heq)

theorem local_constancy_of_open_cell_data (B : Binding F ζ hζ q A P)
    (ε : Sign) (z : ℂ) (f : Cover F ζ hζ q → InducedModule P)
    (hcov : ∀ (b : A.B) (g : Cover F ζ hζ q),
      f ((b : Cover F ζ hζ q) * g) = inducingAction A P ε z b (f g))
    (hlc : IsLocallyConstant (fun s : LocalField F q =>
      f (openCoordinate F ζ hζ q s)))
    (hcs : HasCompactSupport (fun s : LocalField F q =>
      f (openCoordinate F ζ hζ q s)))
    (hoff : ∀ g : Cover F ζ hζ q,
      (¬ ∃ (b : A.B) (s : LocalField F q),
        g = (b : Cover F ζ hζ q) * openCoordinate F ζ hζ q s) → f g = 0) :
    IsLocallyConstant f := by
  let CB := KPLocalSmoothRepresentation.Borel F ζ hζ q
  have hAB := borel_eq F ζ hζ q A P B
  let j : CB →* A.B := (MulEquiv.subgroupCongr hAB.symm).toMonoidHom
  have hj : Continuous j := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val
  let ρ := (inducingAction A P ε z).comp j
  have hρ : SmoothRepresentation ρ :=
    smooth_pullback _ (inducingAction_smooth F ζ hζ q A P ε z) j hj
  let c : Cover F ζ hζ q := KPPGLLocalCover.W F ζ hζ (Sum.inr q) * signedWeyl F ζ hζ q
  have hc : c ∈ A.B := by
    rw [hAB]
    have hp : KPLocalSmoothRepresentation.projection F ζ hζ q c =
        Matrix.ProjGenLinGroup.mk
          (KPStandardLocalRootLifts.weylSwap (LocalField F q) *
            (KubotaRankTwo.d (LocalField F q) (-1) 1 *
              KPStandardLocalRootLifts.weylSwap (LocalField F q))) := by
      rw [← projection_eq_concrete F ζ hζ q A P B]
      change A.projection (KPPGLLocalCover.W F ζ hζ (Sum.inr q) * signedWeyl F ζ hζ q) = _
      rw [map_mul, signedWeyl, B.projection_eq]
      have hw : A.projection (KPPGLLocalCover.W F ζ hζ (Sum.inr q)) =
          Matrix.ProjGenLinGroup.mk (KPStandardLocalRootLifts.weylSwap (LocalField F q)) := by
        exact B.projection_eq _
      rw [hw, ← map_mul]
      rfl
    refine ⟨_, hp.symm, ?_⟩
    simp [KubotaRankTwo.d, KPStandardLocalRootLifts.weylSwap, Units.val_mul,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  let cb : A.B := ⟨c, hc⟩
  have hon (x : LocalField F q) :
      KPPGLLocalCover.W F ζ hζ (Sum.inr q) * nLift F ζ hζ q x =
        c * openCoordinate F ζ hζ q x := by
    dsimp [c, openCoordinate]
    group
  have hvalues (x : LocalField F q) :
      f (KPPGLLocalCover.W F ζ hζ (Sum.inr q) * nLift F ζ hζ q x) =
        inducingAction A P ε z cb (f (openCoordinate F ζ hζ q x)) := by
    rw [hon]
    exact hcov cb _
  apply chart_local_constancy F ζ hζ q ρ hρ f
  · intro b g
    exact hcov (j b) g
  · have hh := hlc.comp (inducingAction A P ε z cb)
    simpa only [Function.comp_def, ← hvalues] using hh
  · have hh := hcs.comp_left (g := inducingAction A P ε z cb) (map_zero _)
    simpa only [Function.comp_def, ← hvalues] using hh
  · intro b
    apply hoff
    rintro ⟨d, x, hx⟩
    have hp : (b : Cover F ζ hζ q) ∈ omega F ζ hζ q := by
      let d' : CB := ⟨(d : Cover F ζ hζ q) * c⁻¹,
        by change _ ∈ KPLocalSmoothRepresentation.Borel F ζ hζ q; rw [← hAB]; exact A.B.mul_mem d.property (A.B.inv_mem hc)⟩
      have hm := (omegaMap F ζ hζ q (d', x)).property
      have he : (omegaMap F ζ hζ q (d', x)).val = b := by
        change ((d : Cover F ζ hζ q) * c⁻¹) *
          KPPGLLocalCover.W F ζ hζ (Sum.inr q) * nLift F ζ hζ q x = _
        rw [mul_assoc, hon, hx]
        group
      exact he ▸ hm
    have hb : (b : Cover F ζ hζ q) ∈ (omega F ζ hζ q)ᶜ := by
      rw [omega_complement]
      exact b.property
    exact hb hp

end
end DedekindZetaZeroFree.KPRankOneBruhatKernelTransport.OpenCellSmoothnessSteps

end

section

open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory
namespace DedekindZetaZeroFree.KPRankOneBruhatKernelTransport.OpenCellSmoothnessSteps
open KPLocalPrincipalSeries KPLocalStoneVonNeumann KPRankOneShellContinuation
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

theorem compact_representatives_of_open_cell_support (B : Binding F ζ hζ q A P)
    (ε : Sign) (z : ℂ) (f : Cover F ζ hζ q → InducedModule P)
    (hcov : ∀ (b : A.B) (g : Cover F ζ hζ q),
      f ((b : Cover F ζ hζ q) * g) = inducingAction A P ε z b (f g))
    (hcs : HasCompactSupport (fun s : LocalField F q =>
      f (openCoordinate F ζ hζ q s)))
    (hoff : ∀ g : Cover F ζ hζ q,
      (¬ ∃ (b : A.B) (s : LocalField F q),
        g = (b : Cover F ζ hζ q) * openCoordinate F ζ hζ q s) → f g = 0) :
    ∃ C : Set (Cover F ζ hζ q), IsCompact C ∧
      ∀ g : Cover F ζ hζ q, f g ≠ 0 →
        ∃ (b : A.B) (c : Cover F ζ hζ q), c ∈ C ∧
          g = (b : Cover F ζ hζ q) * c := by
  classical

  have hcont : Continuous (openCoordinate F ζ hζ q) := by
    have hN : Continuous (nLift F ζ hζ q) := by
      letI := KPPGLLocalCover.finiteTopology F ζ hζ q
        (KPAdelicCoverRestrictedProduct.depth F ζ hζ q)
      exact (KPPGLLocalCover.finite_lifts_continuous F ζ hζ q _
        (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).1
    show Continuous (fun s : LocalField F q => (signedWeyl F ζ hζ q)⁻¹ * nLift F ζ hζ q s)
    exact continuous_const.mul hN

  refine ⟨openCoordinate F ζ hζ q '' tsupport
    (fun s : LocalField F q => f (openCoordinate F ζ hζ q s)), ?_, ?_⟩
  · exact hcs.isCompact.image hcont
  · intro g hg
    by_cases h : ∃ (b : A.B) (s : LocalField F q),
        g = (b : Cover F ζ hζ q) * openCoordinate F ζ hζ q s
    · obtain ⟨b, s, hs⟩ := h
      refine ⟨b, openCoordinate F ζ hζ q s, ⟨s, ?_, rfl⟩, hs⟩

      apply subset_closure
      rw [Function.mem_support]
      intro h0
      exact hg (by rw [hs, hcov b (openCoordinate F ζ hζ q s), h0, map_zero])
    · exact absurd (hoff g h) hg

end
end DedekindZetaZeroFree.KPRankOneBruhatKernelTransport.OpenCellSmoothnessSteps

end

section

open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory
namespace DedekindZetaZeroFree.KPRankOneBruhatKernelTransport
open KPLocalPrincipalSeries KPLocalStoneVonNeumann KPRankOneShellContinuation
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

theorem open_cell_covariant_smooth (B : Binding F ζ hζ q A P)
    (ε : Sign) (z : ℂ) (f : Cover F ζ hζ q → InducedModule P)
    (hcov : ∀ (b : A.B) (g : Cover F ζ hζ q),
      f ((b : Cover F ζ hζ q) * g) = inducingAction A P ε z b (f g))
    (hlc : IsLocallyConstant (fun s : LocalField F q =>
      f (openCoordinate F ζ hζ q s)))
    (hcs : HasCompactSupport (fun s : LocalField F q =>
      f (openCoordinate F ζ hζ q s)))
    (hoff : ∀ g : Cover F ζ hζ q,
      (¬ ∃ (b : A.B) (s : LocalField F q),
        g = (b : Cover F ζ hζ q) * openCoordinate F ζ hζ q s) → f g = 0) :
    SmoothVector vectorRightTranslation f := by
  have hlocal : IsLocallyConstant f :=
    OpenCellSmoothnessSteps.local_constancy_of_open_cell_data
      F ζ hζ q A P B ε z f hcov hlc hcs hoff
  obtain ⟨C, hC, hrep⟩ :=
    OpenCellSmoothnessSteps.compact_representatives_of_open_cell_support
      F ζ hζ q A P B ε z f hcov hcs hoff
  exact OpenCellSmoothnessSteps.covariant_smooth_of_compact_representatives
    A.B (inducingAction A P ε z) f hcov hlocal C hC hrep

end
end DedekindZetaZeroFree.KPRankOneBruhatKernelTransport

end

section
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPRankOneBruhatKernelTransport
open KPLocalPrincipalSeries KPLocalStoneVonNeumann KPRankOneShellContinuation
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

theorem open_cell_extension (B : Binding F ζ hζ q A P) (ε : Sign) (z : ℂ)
    (φ : LocalField F q → InducedModule P)
    (hφlc : IsLocallyConstant φ) (hφcs : HasCompactSupport φ) :
    ∃ f : sectionSpace A P ε z,
      IsOpenCellSection F ζ hζ q A P ε z f ∧
        ∀ s, f.val (openCoordinate F ζ hζ q s) = φ s := by
  obtain ⟨f, hcov, hvalues, hoff⟩ :=
    covariant_extension_of_unique_coordinates A.B (inducingAction A P ε z)
      (openCoordinate F ζ hζ q)
      (fun b₁ b₂ s₁ s₂ h =>
        open_cell_decomposition_unique F ζ hζ q A P B b₁ b₂ s₁ s₂ h) φ
  have hrestriction : (fun s : LocalField F q =>
      f (openCoordinate F ζ hζ q s)) = φ := funext hvalues
  have hlc : IsLocallyConstant (fun s : LocalField F q =>
      f (openCoordinate F ζ hζ q s)) := hrestriction ▸ hφlc
  have hcs : HasCompactSupport (fun s : LocalField F q =>
      f (openCoordinate F ζ hζ q s)) := hrestriction ▸ hφcs
  have hsmooth := open_cell_covariant_smooth F ζ hζ q A P B ε z f
    hcov hlc hcs hoff
  refine ⟨⟨f, hcov, hsmooth⟩, ?_, hvalues⟩
  exact ⟨hcs, hoff⟩

end
end DedekindZetaZeroFree.KPRankOneBruhatKernelTransport

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.OpenBruhatCellCorrespondence
section








open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPRankOneOpenCellKernel

open KPLocalPrincipalSeries KPLocalStoneVonNeumann KPRankOneShellContinuation

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))

abbrev LocalField := q.adicCompletion F
abbrev Cover := KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q)
abbrev RawCover := KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)

instance coverTopology : TopologicalSpace (Cover F ζ hζ q) :=
  KPPGLLocalCover.finiteTopology F ζ hζ q
    (KPAdelicCoverRestrictedProduct.depth F ζ hζ q)

instance coverTopologicalGroup : IsTopologicalGroup (Cover F ζ hζ q) :=
  (KPPGLLocalCover.finite_topological_cover F ζ hζ q _
    (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).2.2.1

def signedWeylRaw : RawCover F ζ hζ q :=
  KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) (-1) *
    KPStandardLocalRootLifts.W F ζ hζ (Sum.inr q)

theorem signedWeyl_matrix :
    (signedWeylRaw F ζ hζ q).g = KubotaRankTwo.w (LocalField F q) := by
  simp only [signedWeylRaw, KPLocalCover.mul_g, KPStandardLocalRootLifts.A,
    KPStandardLocalRootLifts.W, KPLocalCover.sectionMap_g]
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [KubotaRankTwo.coe_d, KPStandardLocalRootLifts.weylSwap, Matrix.mul_apply]

theorem signedWeyl_eq_prescribed_signed :
    signedWeylRaw F ζ hζ q = KPStandardLocalRootLifts.signedW F ζ hζ (Sum.inr q) := by
  have hm : KubotaRankTwo.d (LocalField F q) (-1) 1 *
      KPStandardLocalRootLifts.weylSwap (LocalField F q) =
      KubotaRankTwo.w (LocalField F q) := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KubotaRankTwo.d, KPStandardLocalRootLifts.weylSwap, KubotaRankTwo.w,
        Matrix.mul_apply]
  have hs : KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q)
      (KubotaRankTwo.d (LocalField F q) (-1) 1)
      (KPStandardLocalRootLifts.weylSwap (LocalField F q)) = 1 := by
    simp only [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, hm,
      KubotaRankTwo.X_w, KubotaRankTwo.X_d, KubotaRankTwo.det_d]
    have hX : KubotaRankTwo.X (LocalField F q)
        (KPStandardLocalRootLifts.weylSwap (LocalField F q)) = 1 := by
      apply Units.ext
      simp [KubotaRankTwo.X, KubotaRankTwo.x, KPStandardLocalRootLifts.weylSwap]
    have hd : KubotaRankTwo.det (LocalField F q)
        (KPStandardLocalRootLifts.weylSwap (LocalField F q)) = -1 := by
      apply Units.ext
      simp [KubotaRankTwo.det, KPStandardLocalRootLifts.weylSwap, Matrix.det_fin_two]
    obtain ⟨hL, _, _, _, _, ha⟩ := KPHilbert.B3_laws F ζ hζ (Sum.inr q)
    have h1 (b) : KPHilbert.B3 F ζ hζ (Sum.inr q) 1 b = 1 := by
      have h := hL 1 1 b
      simp only [one_mul] at h
      exact mul_eq_left.mp h.symm
    simp only [hX, hd, one_div, inv_one, mul_one, h1, (ha (-1)).1,
      one_mul, one_pow]
  rw [signedWeylRaw, KPStandardLocalRootLifts.signedW, KPStandardLocalRootLifts.A,
    KPStandardLocalRootLifts.W, KPLocalCover.sectionMap_mul, hs, hm]
  simp only [map_one, one_mul]

def signedWeyl : Cover F ζ hζ q :=
  KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (signedWeylRaw F ζ hζ q)

def nLift (s : LocalField F q) : Cover F ζ hζ q :=
  KPPGLLocalCover.N F ζ hζ (Sum.inr q) s

def hLift (v : (LocalField F q)ˣ) : Cover F ζ hζ q :=
  KPPGLLocalCover.A F ζ hζ (Sum.inr q) (v ^ 2)

def bruhatLeft (v : (LocalField F q)ˣ) (s : LocalField F q) : RawCover F ζ hζ q :=
  (signedWeylRaw F ζ hζ q)⁻¹ *
    KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) (-((v⁻¹ : (LocalField F q)ˣ) : LocalField F q)) *
    (signedWeylRaw F ζ hζ q)⁻¹ * KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) s

def bruhatRight (v : (LocalField F q)ˣ) (s : LocalField F q) : RawCover F ζ hζ q :=
  KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inr q) v⁻¹ *
    (KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) (v ^ 2) *
      KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) ((v⁻¹ : (LocalField F q)ˣ) : LocalField F q) *
      (signedWeylRaw F ζ hζ q)⁻¹ *
      KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) (s + (v : LocalField F q)))

def kappa (v : (LocalField F q)ˣ) (s : LocalField F q) : rootsOfUnity 3 F :=
  (bruhatLeft F ζ hζ q v s).epsilon / (bruhatRight F ζ hζ q v s).epsilon

private theorem signed_bruhat_matrix_aux {L : Type*} [Field L] (v : Lˣ) (z : L) :
    (KubotaRankTwo.w L)⁻¹ * KubotaRankTwo.n L (-((v⁻¹ : Lˣ) : L)) *
        (KubotaRankTwo.w L)⁻¹ * KubotaRankTwo.n L z =
    Matrix.GeneralLinearGroup.scalar (Fin 2) v⁻¹ *
      (KubotaRankTwo.d L (v ^ 2) 1 * KubotaRankTwo.n L ((v⁻¹ : Lˣ) : L) *
        (KubotaRankTwo.w L)⁻¹ * KubotaRankTwo.n L (z + (v : L))) := by
  have hw : (KubotaRankTwo.w L)⁻¹ =
      KubotaRankTwo.d L (-1) (-1) * KubotaRankTwo.w L := by
    rw [inv_eq_of_mul_eq_one_right]
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KubotaRankTwo.coe_d, KubotaRankTwo.coe_w, Matrix.mul_apply,
        Fin.sum_univ_two]
  let A : Matrix.GeneralLinearGroup (Fin 2) L :=
    (KubotaRankTwo.w L)⁻¹ * KubotaRankTwo.n L (-((v⁻¹ : Lˣ) : L)) *
      (KubotaRankTwo.w L)⁻¹ * KubotaRankTwo.n L z
  let B : Matrix.GeneralLinearGroup (Fin 2) L :=
    KubotaRankTwo.d L (v ^ 2) 1 * KubotaRankTwo.n L ((v⁻¹ : Lˣ) : L) *
      (KubotaRankTwo.w L)⁻¹ * KubotaRankTwo.n L (z + (v : L))
  change A = Matrix.GeneralLinearGroup.scalar (Fin 2) v⁻¹ * B
  have key : Matrix.GeneralLinearGroup.scalar (Fin 2) v * A = B := by
    dsimp only [A, B]
    rw [hw]
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KubotaRankTwo.coe_d, KubotaRankTwo.coe_w, KubotaRankTwo.coe_n,
        Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.scalar_apply] <;>
      field_simp <;> ring
  have h : A = Matrix.GeneralLinearGroup.scalar (Fin 2) v⁻¹ *
      (Matrix.GeneralLinearGroup.scalar (Fin 2) v * A) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  rw [h, key]

theorem raw_bruhat_identity (v : (LocalField F q)ˣ) (s : LocalField F q) :
    bruhatLeft F ζ hζ q v s =
      KPLocalCover.centralInjection F ζ hζ (Sum.inr q) (kappa F ζ hζ q v s) *
        bruhatRight F ζ hζ q v s := by
  have hg : (bruhatLeft F ζ hζ q v s).g = (bruhatRight F ζ hζ q v s).g := by
    simp only [bruhatLeft, bruhatRight, KPLocalCover.mul_g, KPLocalCover.inv_g,
      KPStandardLocalRootLifts.N, KPStandardLocalRootLifts.A,
      KPStandardLocalRootLifts.W, KPScalarSplitCentral.scalarHom,
      KPScalarSplitCentral.scalarLift, KPLocalCover.sectionMap_g]
    rw [signedWeyl_matrix F ζ hζ q]
    exact signed_bruhat_matrix_aux v s
  have he : (bruhatLeft F ζ hζ q v s).epsilon =
      (KPLocalCover.centralInjection F ζ hζ (Sum.inr q) (kappa F ζ hζ q v s) *
        bruhatRight F ζ hζ q v s).epsilon := by
    simp only [KPLocalCover.mul_epsilon, KPLocalCover.centralInjection_epsilon,
      KPLocalCover.centralInjection_g, KPLocalCover.sigmaTwo_one_left, mul_one]
    simp only [kappa]
    rw [div_mul_cancel]
  show KPLocalCover.CubicGL2Raw.mk (bruhatLeft F ζ hζ q v s).g
      (bruhatLeft F ζ hζ q v s).epsilon =
    KPLocalCover.CubicGL2Raw.mk
      (KPLocalCover.centralInjection F ζ hζ (Sum.inr q) (kappa F ζ hζ q v s) *
        bruhatRight F ζ hζ q v s).g
      (KPLocalCover.centralInjection F ζ hζ (Sum.inr q) (kappa F ζ hζ q v s) *
        bruhatRight F ζ hζ q v s).epsilon
  rw [KPLocalCover.CubicGL2Raw.mk.injEq]
  refine ⟨?_, ?_⟩
  · simpa only [KPLocalCover.mul_g, KPLocalCover.centralInjection_g, one_mul] using hg
  · exact he

theorem lifted_bruhat_identity (v : (LocalField F q)ˣ) (s : LocalField F q) :
    (signedWeyl F ζ hζ q)⁻¹ *
      nLift F ζ hζ q (-((v⁻¹ : (LocalField F q)ˣ) : LocalField F q)) *
      (signedWeyl F ζ hζ q)⁻¹ * nLift F ζ hζ q s =
    KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) (kappa F ζ hζ q v s) *
      hLift F ζ hζ q v *
      nLift F ζ hζ q ((v⁻¹ : (LocalField F q)ˣ) : LocalField F q) *
      (signedWeyl F ζ hζ q)⁻¹ * nLift F ζ hζ q (s + (v : LocalField F q)) := by
  have hz : (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inr q) v))⁻¹ = 1 := by
    have h1 : KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
        (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inr q) v) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr
        (show ∃ y, KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inr q) y =
          KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inr q) v from ⟨v, rfl⟩)
    rw [h1, inv_one]
  have h := congrArg (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q))
    (raw_bruhat_identity F ζ hζ q v s)
  rw [bruhatLeft, bruhatRight] at h
  simp only [map_mul, map_inv] at h
  rw [hz, one_mul] at h
  simpa only [signedWeyl, nLift, hLift, KPPGLLocalCover.centralInjection,
    KPPGLLocalCover.N, KPPGLLocalCover.A, MonoidHom.comp_apply, mul_assoc] using h

variable [ValuativeRel (LocalField F q)] [IsNonarchimedeanLocalField (LocalField F q)]
variable {H D : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CommGroup D] [Finite D]
variable {T : LocalHeisenbergData H D}

structure Binding
    (A : LocalBorelData (K := LocalField F q) (G := Cover F ζ hζ q) T)
    (P : Polarization T) where
  projection_eq : ∀ g : RawCover F ζ hζ q,
    A.projection (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) g) =
      Matrix.ProjGenLinGroup.mk g.g
  weyl_eq : A.liftedW = signedWeyl F ζ hζ q
  upper_eq : ∀ s : LocalField F q,
    (A.upperRoot (Multiplicative.ofAdd s) : Cover F ζ hζ q) = nLift F ζ hζ q s
  rootTorus : (LocalField F q)ˣ → H
  torus_eq : ∀ v, (A.torus (rootTorus v) : Cover F ζ hζ q) = hLift F ζ hζ q v
  coordinate_eq : ∀ v, A.coordinate (rootTorus v) = v ^ 2
  centralTorus : rootsOfUnity 3 F → H
  central_eq : ∀ e, (A.torus (centralTorus e) : Cover F ζ hζ q) =
    KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e
  central_coordinate : ∀ e, A.coordinate (centralTorus e) = 1
  eta : rootsOfUnity 3 F →* ℂˣ
  eta_injective : Function.Injective eta
  genuine : ∀ (ε : Sign) e (V : InducedModule P),
    (borelAction A P ε) (A.torus (centralTorus e)) V = (eta e : ℂ) • V

variable (A : LocalBorelData (K := LocalField F q) (G := Cover F ζ hζ q) T)
variable (P : Polarization T)

 def rawAliasOpenBruhatCellBinding (B : Binding F ζ hζ q A P) :
    KPRankOneBruhatKernelTransport.Binding F ζ hζ q A P where
  projection_eq := B.projection_eq
  weyl_eq := B.weyl_eq
  upper_eq := B.upper_eq
  rootTorus := B.rootTorus
  torus_eq := B.torus_eq
  coordinate_eq := B.coordinate_eq
  centralTorus := B.centralTorus
  central_eq := B.central_eq
  central_coordinate := B.central_coordinate
  eta := B.eta
  eta_injective := B.eta_injective
  genuine := B.genuine

def openCoordinate (s : LocalField F q) : Cover F ζ hζ q :=
  (signedWeyl F ζ hζ q)⁻¹ * nLift F ζ hζ q s

def IsOpenCellSection (ε : Sign) (z : ℂ) (f : sectionSpace A P ε z) : Prop :=
  HasCompactSupport (fun s : LocalField F q => f.val (openCoordinate F ζ hζ q s)) ∧
    ∀ g : Cover F ζ hζ q,
      (¬ ∃ (b : A.B) (s : LocalField F q), g = (b : Cover F ζ hζ q) * openCoordinate F ζ hζ q s) →
      f.val g = 0

theorem open_cell_correspondence (B : Binding F ζ hζ q A P) (ε : Sign) (z : ℂ) :
    (∀ f : sectionSpace A P ε z, IsOpenCellSection F ζ hζ q A P ε z f →
      IsLocallyConstant (fun s => f.val (openCoordinate F ζ hζ q s))) ∧
    (∀ φ : LocalField F q → InducedModule P,
      IsLocallyConstant φ → HasCompactSupport φ →
      ∃! f : sectionSpace A P ε z,
        IsOpenCellSection F ζ hζ q A P ε z f ∧
          ∀ s, f.val (openCoordinate F ζ hζ q s) = φ s) := by
  constructor
  · intro f _
    have hl : IsLocallyConstant f.val := by
      obtain ⟨J, hJ⟩ := f.property.2
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g
      have hc : Continuous (fun y : Cover F ζ hζ q => g⁻¹ * y) :=
        continuous_const.mul continuous_id
      have hmem : ∀ᶠ y : Cover F ζ hζ q in nhds g, g⁻¹ * y ∈ J :=
        hc.continuousAt.preimage_mem_nhds (by simpa using J.isOpen.mem_nhds J.one_mem)
      filter_upwards [hmem] with y hy
      have he := congrFun (hJ (g⁻¹ * y) hy) g
      simpa [vectorRightTranslation] using he
    apply hl.comp_continuous
    have hn : Continuous (nLift F ζ hζ q) := by
      have he : nLift F ζ hζ q = fun s =>
          (A.upperRoot (Multiplicative.ofAdd s) : Cover F ζ hζ q) := by
        funext s
        exact (B.upper_eq s).symm
      rw [he]
      exact continuous_subtype_val.comp (A.upperRoot_continuous.comp continuous_ofAdd)
    exact continuous_const.mul hn
  · intro φ hφlc hφcs
    obtain ⟨f, hf⟩ : ∃ f : sectionSpace A P ε z,
        IsOpenCellSection F ζ hζ q A P ε z f ∧
          ∀ s, f.val (openCoordinate F ζ hζ q s) = φ s := by
      exact KPRankOneBruhatKernelTransport.open_cell_extension F ζ hζ q A P
        (rawAliasOpenBruhatCellBinding F ζ hζ q A P B) ε z φ hφlc hφcs
    refine ⟨f, hf, ?_⟩
    intro f' hf'
    apply Subtype.ext
    funext g
    by_cases hg : ∃ (b : A.B) (s : LocalField F q),
        g = (b : Cover F ζ hζ q) * openCoordinate F ζ hζ q s
    · obtain ⟨b, s, rfl⟩ := hg
      rw [f'.property.1, f.property.1, hf'.2, hf.2]
    · rw [hf'.1.2 g hg, hf.1.2 g hg]

end
end DedekindZetaZeroFree.KPRankOneOpenCellKernel

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.FiniteHeisenbergInducingData
section









open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPLocalExceptionalConstruction
open KPLocalPrincipalSeries KPLocalStoneVonNeumann
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))

abbrev LocalField := q.adicCompletion F
abbrev ActualCover := KPRankOneOpenCellKernel.Cover F ζ hζ q

instance localValuativeRel : ValuativeRel (LocalField F q) :=
  ClassFieldTheory.finitePlaceCompletionValuativeRel F q
instance localNonarchimedean : IsNonarchimedeanLocalField (LocalField F q) :=
  ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F q
instance localMeasurableSpace : MeasurableSpace (LocalField F q) :=
  borel (LocalField F q)
instance localBorelSpace : BorelSpace (LocalField F q) := ⟨rfl⟩

abbrev actualTorus := KPLocalSmoothRepresentation.Torus F ζ hζ q
abbrev actualBorel := KPLocalSmoothRepresentation.Borel F ζ hζ q
abbrev actualCubeClasses := KPLocalTorus.CubeClasses (LocalField F q)ˣ

def ordinaryIota : rootsOfUnity 3 F →* ℂˣ :=
  (KPLocalCover.coefficientEmbedding F ζ hζ).comp (KPLocalCover.threeToSix F)

structure CanonicalFiniteInducingData where
  D : Type
  [groupD : CommGroup D]
  [finiteD : Finite D]
  cubeClassEquiv : D ≃* actualCubeClasses F q
  heisenberg : LocalHeisenbergData (actualTorus F ζ hζ q) D
  borel : LocalBorelData (K := LocalField F q) (G := ActualCover F ζ hζ q) heisenberg
  borel_eq : borel.B = actualBorel F ζ hζ q
  torus_full : ∀ t : actualTorus F ζ hζ q,
    (borel.torus t : ActualCover F ζ hζ q) = (t : ActualCover F ζ hζ q)
  coordinate_lift : ∀ t : actualTorus F ζ hζ q, ∀ y : (LocalField F q)ˣ,
    (t : ActualCover F ζ hζ q) = KPPGLLocalCover.A F ζ hζ (Sum.inr q) y →
      borel.coordinate t = y
  cube_class : ∀ t : actualTorus F ζ hζ q,
    cubeClassEquiv (heisenberg.π t) =
      QuotientGroup.mk (borel.coordinate t)
  center_exact : heisenberg.C = Subgroup.center (actualTorus F ζ hζ q)
  cube_actual : ∀ y : (LocalField F q)ˣ,
    ((borel.cubeLift y : actualTorus F ζ hζ q) : ActualCover F ζ hζ q) =
      KPPGLLocalCover.A F ζ hζ (Sum.inr q) (y ^ 3)
  central : rootsOfUnity 3 F →* heisenberg.C
  central_actual : ∀ e,
    ((central e : actualTorus F ζ hζ q) : ActualCover F ζ hζ q) =
      KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e
  central_character : ∀ e, heisenberg.ω (central e) = ordinaryIota F ζ hζ e
  center_parameterization : ∀ c : heisenberg.C,
    ∃ (e : rootsOfUnity 3 F) (x y : (LocalField F q)ˣ),
      c = central e * borel.cubeLift (x / y)
  prescribed_center : ∀ (e : rootsOfUnity 3 F) (x y : (LocalField F q)ˣ),
    (heisenberg.ω (central e * borel.cubeLift (x / y)) : ℂ) =
      (ordinaryIota F ζ hζ e : ℂ) * normPower (LocalField F q) (x ^ 3 / y ^ 3) (1 / 6)
  split_scalars : ∀ z : (LocalField F q)ˣ,
    KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inr q) z) = 1
  polarization : Polarization heisenberg
  iwasawa : IwasawaData borel
  openCell : ∀ P : Polarization heisenberg,
    KPRankOneOpenCellKernel.Binding F ζ hζ q borel P
  openCell_ordinary : ∀ P : Polarization heisenberg,
    (openCell P).eta = ordinaryIota F ζ hζ

attribute [instance] CanonicalFiniteInducingData.groupD CanonicalFiniteInducingData.finiteD

end
end DedekindZetaZeroFree.KPLocalExceptionalConstruction

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.SignedWeylInversion
section







namespace DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion.SmallTail
namespace SignedBlockAlgebra
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory
open KPLocalStoneVonNeumann KPLocalPrincipalSeries KPRankOneShellContinuation
open KPRankOneOpenCellKernel
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
variable [ValuativeRel (LocalField F q)] [IsNonarchimedeanLocalField (LocalField F q)]
private lemma winv (K : Type*) [Field K] : (KubotaRankTwo.w K)⁻¹ = KubotaRankTwo.d K (-1) (-1) * KubotaRankTwo.w K := by
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
private lemma Xwinv (K : Type*) [Field K] : KubotaRankTwo.X K (KubotaRankTwo.w K)⁻¹ = -1 := by
  rw [winv]
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, Matrix.mul_apply]
private lemma Xwnw (K : Type*) [Field K] (v : Kˣ) :
    KubotaRankTwo.X K ((KubotaRankTwo.w K)⁻¹ * KubotaRankTwo.n K (-((v⁻¹ : Kˣ) : K)) * (KubotaRankTwo.w K)⁻¹) = -v⁻¹ := by
  rw [winv]
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, Matrix.mul_apply, Units.ne_zero]

private lemma BoneL (a : (LocalField F q)ˣ) : KPHilbert.B3 F ζ hζ (Sum.inr q) 1 a = 1 :=
  KubotaDefectSymbolAlgebra.one_left _ _ _ (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1 a
private lemma BoneR (a : (LocalField F q)ˣ) : KPHilbert.B3 F ζ hζ (Sum.inr q) a 1 = 1 :=
  KubotaDefectSymbolAlgebra.one_right _ _ _ (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.1 a
private lemma BnegR (a : (LocalField F q)ˣ) : KPHilbert.B3 F ζ hζ (Sum.inr q) a (-1) = 1 :=
  (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.2 a |>.2.1
private lemma sigmanR (g : KubotaRankTwo.GL2 (LocalField F q)) (s : LocalField F q) :
    KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q) g (KubotaRankTwo.n (LocalField F q) s) = 1 := by
  simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, BoneL, BoneR]
private lemma sigww : KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q)
    (KubotaRankTwo.w (LocalField F q)) (KubotaRankTwo.w (LocalField F q))⁻¹ = 1 := by
  simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, Xwinv, BoneL, BoneR]
private lemma sigwnw (v : (LocalField F q)ˣ) : KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q)
    ((KubotaRankTwo.w (LocalField F q))⁻¹ * KubotaRankTwo.n (LocalField F q) (-((v⁻¹ : (LocalField F q)ˣ) : LocalField F q)))
    (KubotaRankTwo.w (LocalField F q))⁻¹ = 1 := by
  simp only [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, Xwnw, KubotaRankTwo.X_mul_n,
    Xwinv, map_mul, map_inv, KubotaRankTwo.det_n, KubotaRankTwo.det_w, inv_one, one_mul,
    mul_one, one_pow]
  have hr : (-v⁻¹) / (-1) = v⁻¹ := by simp
  rw [hr, (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.2 v⁻¹ |>.1, BoneL]
  simp
private lemma Xdnw (K : Type*) [Field K] (v : Kˣ) (s : K) :
    KubotaRankTwo.X K (KubotaRankTwo.d K (v ^ 2) 1 * KubotaRankTwo.n K s * (KubotaRankTwo.w K)⁻¹) = -1 := by
  rw [winv]
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, Matrix.mul_apply]
private lemma Bselfpow (a : (LocalField F q)ˣ) (m n : ℤ) :
    KPHilbert.B3 F ζ hζ (Sum.inr q) (a ^ m) (a ^ n) = 1 := by
  let BL (b : (LocalField F q)ˣ) : (LocalField F q)ˣ →* rootsOfUnity 3 F :=
    { toFun := fun x => KPHilbert.B3 F ζ hζ (Sum.inr q) x b
      map_one' := BoneL F ζ hζ q b
      map_mul' := fun x y => (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1 x y b }
  let BR : (LocalField F q)ˣ →* rootsOfUnity 3 F :=
    { toFun := KPHilbert.B3 F ζ hζ (Sum.inr q) a
      map_one' := BoneR F ζ hζ q a
      map_mul' := (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.1 a }
  change BL (a ^ n) (a ^ m) = 1
  rw [map_zpow]
  change (BR (a ^ n)) ^ m = 1
  rw [map_zpow]
  change (KPHilbert.B3 F ζ hζ (Sum.inr q) a a ^ n) ^ m = 1
  rw [(KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.2 a |>.1]
  simp
private lemma BnegL (a : (LocalField F q)ˣ) : KPHilbert.B3 F ζ hζ (Sum.inr q) (-1) a = 1 := by
  rw [(KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.1, BnegR]
  simp
private lemma sigdnw (v : (LocalField F q)ˣ) (s : LocalField F q) :
    KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q)
      (KubotaRankTwo.d (LocalField F q) (v ^ 2) 1 * KubotaRankTwo.n (LocalField F q) s)
      (KubotaRankTwo.w (LocalField F q))⁻¹ = 1 := by
  simp only [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, Xdnw, KubotaRankTwo.X_mul_n,
    KubotaRankTwo.X_d, Xwinv, map_mul, map_inv, KubotaRankTwo.det_n, KubotaRankTwo.det_w,
    KubotaRankTwo.det_d, inv_one, mul_one, div_one, one_mul, one_pow]
  rw [BnegL, BoneR]
  simp
private lemma Xscalar (K : Type*) [Field K] (v : Kˣ) :
    KubotaRankTwo.X K (Matrix.GeneralLinearGroup.scalar (Fin 2) v) = v := by
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, Matrix.scalar]
private lemma Xscalar_mul (K : Type*) [Field K] (v : Kˣ) (g : KubotaRankTwo.GL2 K) :
    KubotaRankTwo.X K (Matrix.GeneralLinearGroup.scalar (Fin 2) v * g) = v * KubotaRankTwo.X K g := by
  classical
  apply Units.ext
  simp only [KubotaRankTwo.X, Units.val_mk0, Units.val_mul]
  unfold KubotaRankTwo.x
  have he (i j : Fin 2) : (Matrix.GeneralLinearGroup.scalar (Fin 2) v * g) i j = (v : K) * g i j := by
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.scalar]
  rw [he 1 0, he 1 1]
  simp only [mul_eq_zero, v.ne_zero, false_or]
  split_ifs <;> rfl
private lemma sigscalar (v : (LocalField F q)ˣ) (s : LocalField F q) :
    KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q)
      (Matrix.GeneralLinearGroup.scalar (Fin 2) v⁻¹)
      (KubotaRankTwo.d (LocalField F q) (v ^ 2) 1 * KubotaRankTwo.n (LocalField F q) ((v⁻¹ : (LocalField F q)ˣ) : LocalField F q) *
        (KubotaRankTwo.w (LocalField F q))⁻¹ * KubotaRankTwo.n (LocalField F q) s) = 1 := by
  change KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q)
    ((Matrix.GeneralLinearGroup.scalar (Fin 2)) v⁻¹) _ = 1
  unfold KPLocalCover.sigmaTwo KubotaElementaryLastArgument.tau
  simp only [Xscalar_mul, Xscalar,
    KubotaRankTwo.X_mul_n, Xdnw,
    KubotaRankTwo.det,
    Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, inv_one, mul_one]
  have h1 : v⁻¹ * (-1) / v⁻¹ = -1 := by simp
  rw [h1, BnegL]
  have hB : KPHilbert.B3 F ζ hζ (Sum.inr q) (v⁻¹ ^ 2) (v ^ 2) = 1 := by
    convert Bselfpow F ζ hζ q v (-2) 2 using 1 <;> simp
  simp only [map_mul, map_inv, KubotaRankTwo.det_n, KubotaRankTwo.det_w,
    KubotaRankTwo.det_d, inv_one, mul_one, ← inv_pow, hB, one_pow]
theorem kappa_eq_one (v : (LocalField F q)ˣ) (s : LocalField F q) : kappa F ζ hζ q v s = 1 := by
  rw [kappa, bruhatLeft, bruhatRight, signedWeyl_eq_prescribed_signed]
  have he : ∀ x : (LocalField F q)ˣ,
      (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inr q) x).epsilon = 1 := fun _ => rfl
  have hg : ∀ x : (LocalField F q)ˣ,
      (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inr q) x).g = Matrix.GeneralLinearGroup.scalar (Fin 2) x := fun _ => rfl
  simp only [KPLocalCover.mul_epsilon, KPLocalCover.inv_epsilon, KPLocalCover.mul_g,
    KPLocalCover.inv_g, KPStandardLocalRootLifts.signedW, KPStandardLocalRootLifts.N,
    KPStandardLocalRootLifts.A, he, hg,
    KPLocalCover.sectionMap_epsilon, KPLocalCover.sectionMap_g]
  simp only [sigww F ζ hζ q, sigmanR F ζ hζ q, sigwnw F ζ hζ q,
    sigdnw F ζ hζ q, sigscalar F ζ hζ q, one_mul, mul_one,
    inv_one, div_one]

namespace WeylAux
local notation "K" => LocalField F q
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

private theorem signedW_conjugates_A (y : Kˣ) :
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

end WeylAux

variable {H D : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CommGroup D] [Finite D] [DecidableEq D]
variable (T : LocalHeisenbergData H D)
variable (A : LocalBorelData (K := LocalField F q) (G := Cover F ζ hζ q) T)
variable (P : Polarization T) (B : Binding F ζ hζ q A P)
local instance : (KPPGLLocalCover.scalarSubgroup F (Sum.inr q)).Normal :=
  KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr q)
include P B in
private lemma proj_eq (g : Cover F ζ hζ q) : A.projection g = KPLocalSmoothRepresentation.projection F ζ hζ q g := by
  induction g using QuotientGroup.induction_on with | _ g =>
    exact B.projection_eq g
private lemma pgl_inj : Function.Injective (KPLocalSmoothRepresentation.ordinaryPGLMap F q) := by
  letI := KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr q)
  intro a b
  induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
      intro h
      change Matrix.ProjGenLinGroup.mk a = Matrix.ProjGenLinGroup.mk b at h
      obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
      apply (QuotientGroup.mk'_eq_mk' _).mpr
      exact ⟨KPScalarSplitCentral.scalarMatrix F (Sum.inr q) u, ⟨u, rfl⟩, hu⟩
include P B in
private lemma fiber (x y : Cover F ζ hζ q) (he : A.projection x = A.projection y) :
    ∃ e, x = KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e * y := by
  have hp : KPPGLLocalCover.projection F ζ hζ (Sum.inr q) (x * y⁻¹) = 1 := by
    apply pgl_inj F q
    change KPLocalSmoothRepresentation.projection F ζ hζ q (x * y⁻¹) =
      KPLocalSmoothRepresentation.ordinaryPGLMap F q 1
    rw [← proj_eq F ζ hζ q T A P B, map_mul, map_inv, he, mul_inv_cancel, map_one]
  have hm : x * y⁻¹ ∈ (KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q)).range := by
    rw [KPPGLLocalCover.range_centralInjection_eq_ker_projection]
    exact hp
  obtain ⟨e, he⟩ := hm
  exact ⟨e, (eq_mul_inv_iff_mul_eq.mp he).symm⟩
include P B in
theorem cube_sheet (y : (LocalField F q)ˣ) :
    (A.torus (A.cubeLift y : H) : Cover F ζ hζ q) = KPPGLLocalCover.A F ζ hζ (Sum.inr q) (y ^ 3) := by
  let c := (A.torus (A.cubeLift y : H) : Cover F ζ hζ q)
  let d := KPPGLLocalCover.A F ζ hζ (Sum.inr q) (y ^ 3)
  have hp : A.projection c = A.projection d := by
    rw [A.torus_projection, A.cube_coordinate]
    change _ = A.projection (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) (y ^ 3)))
    rw [B.projection_eq]
    rfl
  obtain ⟨e, he⟩ := fiber F ζ hζ q T A P B c d hp
  have hi : d⁻¹ = KPPGLLocalCover.A F ζ hζ (Sum.inr q) (y⁻¹ ^ 3) := by
    apply inv_eq_of_mul_eq_one_right
    rw [KPPGLLocalCover.A_mul]
    have hB : KPHilbert.B3 F ζ hζ (Sum.inr q) (y ^ 3) (y⁻¹ ^ 3) = 1 := by
      rw [pow_succ, pow_succ, (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1,
        (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1]
      simp only [pow_one]
      rw [← pow_two, ← pow_succ]
      exact Subtype.ext (KPHilbert.B3 F ζ hζ (Sum.inr q) y (y⁻¹ ^ 3)).property
    simp only [hB, one_pow, map_one, one_mul]
    rw [← mul_pow, mul_inv_cancel, one_pow]
    change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) 1) = 1
    rw [KPStandardLocalRootLifts.A_one, map_one]
  have hw : A.liftedW = KPPGLLocalCover.signedW F ζ hζ (Sum.inr q) := by
    rw [B.weyl_eq]
    unfold signedWeyl
    rw [signedWeyl_eq_prescribed_signed]
    rfl
  have hc : A.liftedW⁻¹ * c * A.liftedW = c⁻¹ := by
    rw [← A.weyl_from_lift, ← A.weylCenter_coe, A.weyl_cube, map_inv,
      Subgroup.coe_inv, map_inv]
    rfl
  have hd : A.liftedW⁻¹ * d * A.liftedW = d⁻¹ := by
    rw [hw, WeylAux.signedW_conjugates_A, hi]
    simp
  let z := KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e
  have hz := Subgroup.mem_center_iff.mp
    (KPPGLLocalCover.centralInjection_range_le_center F ζ hζ (Sum.inr q) ⟨e, rfl⟩)
  have he2 : z = z⁻¹ := by
    rw [he] at hc
    change A.liftedW⁻¹ * (z * d) * A.liftedW = (z * d)⁻¹ at hc
    rw [← mul_assoc, hz A.liftedW⁻¹, mul_assoc z, mul_assoc z, hd,
      mul_inv_rev, ← hz d⁻¹] at hc
    exact mul_left_cancel hc
  have h2 : e ^ 2 = 1 := by
    apply KPPGLLocalCover.centralInjection_injective F ζ hζ (Sum.inr q)
    rw [map_pow, map_one]
    change z ^ 2 = 1
    rw [pow_two]
    conv_lhs => lhs; rw [he2]
    exact inv_mul_cancel _
  have h3 : e ^ 3 = 1 := Subtype.ext e.property
  have he1 : e = 1 := by
    simpa [pow_succ, h2] using h3
  simpa [he1] using he
theorem BcubeL (x y : (LocalField F q)ˣ) : KPHilbert.B3 F ζ hζ (Sum.inr q) (x ^ 3) y = 1 := by
  rw [pow_succ, pow_succ, (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1,
    (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1]
  simp only [pow_one]
  rw [← pow_two, ← pow_succ]
  exact Subtype.ext (KPHilbert.B3 F ζ hζ (Sum.inr q) x y).property

end
end SignedBlockAlgebra
end DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion.SmallTail

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.CubicHeisenbergInducingData
section






attribute [local instance 2000] DedekindZetaZeroFree.KPRankOneOpenCellKernel.coverTopology

open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel

namespace DedekindZetaZeroFree.KPExceptionalRaw

open KPLocalPrincipalSeries KPLocalStoneVonNeumann
open KPRankOneShellContinuation

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))

abbrev LocalField := q.adicCompletion F
abbrev ActualCover := KPRankOneOpenCellKernel.Cover F ζ hζ q

instance localValuativeRel : ValuativeRel (LocalField F q) :=
  ClassFieldTheory.finitePlaceCompletionValuativeRel F q
instance localNonarchimedean : IsNonarchimedeanLocalField (LocalField F q) :=
  ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F q
instance localMeasurableSpace : MeasurableSpace (LocalField F q) :=
  borel (LocalField F q)
instance localBorelSpace : BorelSpace (LocalField F q) := ⟨rfl⟩

abbrev actualTorus := KPLocalSmoothRepresentation.Torus F ζ hζ q
abbrev actualBorel := KPLocalSmoothRepresentation.Borel F ζ hζ q
abbrev actualCubeClasses := KPLocalTorus.CubeClasses (LocalField F q)ˣ

def ordinaryIota : rootsOfUnity 3 F →* ℂˣ :=
  (KPLocalCover.coefficientEmbedding F ζ hζ).comp (KPLocalCover.threeToSix F)

structure RawFiniteInducingData where
  D : Type
  [groupD : CommGroup D]
  [finiteD : Finite D]
  cubeClassEquiv : D ≃* actualCubeClasses F q
  heisenberg : LocalHeisenbergData (actualTorus F ζ hζ q) D
  borel : LocalBorelData (K := LocalField F q) (G := ActualCover F ζ hζ q) heisenberg
  borel_eq : borel.B = actualBorel F ζ hζ q
  torus_full : ∀ t : actualTorus F ζ hζ q,
    (borel.torus t : ActualCover F ζ hζ q) = (t : ActualCover F ζ hζ q)
  coordinate_lift : ∀ t : actualTorus F ζ hζ q, ∀ y : (LocalField F q)ˣ,
    (t : ActualCover F ζ hζ q) = KPPGLLocalCover.A F ζ hζ (Sum.inr q) y →
      borel.coordinate t = y
  cube_class : ∀ t : actualTorus F ζ hζ q,
    cubeClassEquiv (heisenberg.π t) =
      QuotientGroup.mk (borel.coordinate t)
  center_exact : heisenberg.C = Subgroup.center (actualTorus F ζ hζ q)
  cube_actual : ∀ y : (LocalField F q)ˣ,
    ((borel.cubeLift y : actualTorus F ζ hζ q) : ActualCover F ζ hζ q) =
      KPPGLLocalCover.A F ζ hζ (Sum.inr q) (y ^ 3)
  central : rootsOfUnity 3 F →* heisenberg.C
  central_actual : ∀ e,
    ((central e : actualTorus F ζ hζ q) : ActualCover F ζ hζ q) =
      KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e
  central_character : ∀ e, heisenberg.ω (central e) = ordinaryIota F ζ hζ e
  center_parameterization : ∀ c : heisenberg.C,
    ∃ (e : rootsOfUnity 3 F) (x y : (LocalField F q)ˣ),
      c = central e * borel.cubeLift (x / y)
  prescribed_center : ∀ (e : rootsOfUnity 3 F) (x y : (LocalField F q)ˣ),
    (heisenberg.ω (central e * borel.cubeLift (x / y)) : ℂ) =
      (ordinaryIota F ζ hζ e : ℂ) * normPower (LocalField F q) (x ^ 3 / y ^ 3) (1 / 6)
  split_scalars : ∀ z : (LocalField F q)ˣ,
    KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inr q) z) = 1
  polarization : Polarization heisenberg
  iwasawa : IwasawaData borel
  openCell : ∀ P : Polarization heisenberg,
    KPRankOneOpenCellKernel.Binding F ζ hζ q borel P
  openCell_ordinary : ∀ P : Polarization heisenberg,
    (openCell P).eta = ordinaryIota F ζ hζ

attribute [instance] RawFiniteInducingData.groupD RawFiniteInducingData.finiteD

end
end DedekindZetaZeroFree.KPExceptionalRaw

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.InducingDataConversions
section







open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPLocalExceptionalConstruction
open KPLocalPrincipalSeries KPLocalStoneVonNeumann
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))

def actualRawInducing (S : CanonicalFiniteInducingData F ζ hζ q) :
    KPExceptionalRaw.RawFiniteInducingData F ζ hζ q where
  D := S.D
  groupD := S.groupD
  finiteD := S.finiteD
  cubeClassEquiv := S.cubeClassEquiv
  heisenberg := S.heisenberg
  borel := S.borel
  borel_eq := S.borel_eq
  torus_full := S.torus_full
  coordinate_lift := S.coordinate_lift
  cube_class := S.cube_class
  center_exact := S.center_exact
  cube_actual := S.cube_actual
  central := S.central
  central_actual := S.central_actual
  central_character := S.central_character
  center_parameterization := S.center_parameterization
  prescribed_center := S.prescribed_center
  split_scalars := S.split_scalars
  polarization := S.polarization
  iwasawa := S.iwasawa
  openCell := S.openCell
  openCell_ordinary := S.openCell_ordinary

def actualCanonicalInducing (S : KPExceptionalRaw.RawFiniteInducingData F ζ hζ q) :
    CanonicalFiniteInducingData F ζ hζ q where
  D := S.D
  groupD := S.groupD
  finiteD := S.finiteD
  cubeClassEquiv := S.cubeClassEquiv
  heisenberg := S.heisenberg
  borel := S.borel
  borel_eq := S.borel_eq
  torus_full := S.torus_full
  coordinate_lift := S.coordinate_lift
  cube_class := S.cube_class
  center_exact := S.center_exact
  cube_actual := S.cube_actual
  central := S.central
  central_actual := S.central_actual
  central_character := S.central_character
  center_parameterization := S.center_parameterization
  prescribed_center := S.prescribed_center
  split_scalars := S.split_scalars
  polarization := S.polarization
  iwasawa := S.iwasawa
  openCell := S.openCell
  openCell_ordinary := S.openCell_ordinary

end
end DedekindZetaZeroFree.KPLocalExceptionalConstruction

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.PrincipalSeries.OpenBruhatCellTestVectors
section






noncomputable section
namespace DedekindZetaZeroFree.KPRankOneForwardTestVector.ActualSource
open scoped NumberField Valued Topology
open Classical NumberField IsDedekindDomain ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries

set_option autoImplicit false

theorem integer_open_cell_section
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (v : InducedModule P) :
    ∃ f : sectionSpace S.borel P .plus 0,
      KPRankOneOpenCellKernel.IsOpenCellSection F ζ hζ q S.borel P .plus 0 f ∧
      (∀ x : LocalField F q,
        f.val (S.borel.liftedW⁻¹ *
          (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q)) =
          if x ∈ (valuation (LocalField F q)).integer then v else 0) := by
  let U : AddSubgroup (LocalField F q) := (valuation (LocalField F q)).integer.toAddSubgroup
  have ho : IsClopen (U : Set (LocalField F q)) :=
    (valuation (LocalField F q)).isClopen_integer
  have hc : IsCompact (U : Set (LocalField F q)) :=
    IsNonarchimedeanLocalField.isCompact_closedBall (LocalField F q) 1
  let φ : LocalField F q → InducedModule P := (U : Set (LocalField F q)).indicator (fun _ => v)
  have hl : IsLocallyConstant φ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x ∈ U
    · filter_upwards [ho.isOpen.mem_nhds hx] with y hy
      simp [φ, hx, hy]
    · filter_upwards [ho.isClosed.isOpen_compl.mem_nhds hx] with y hy
      have hy' : y ∉ U := hy
      simp [φ, hx, hy']
  have hs : HasCompactSupport φ :=
    HasCompactSupport.intro hc (fun x hx => Set.indicator_of_notMem hx _)
  obtain ⟨f, hf, _⟩ := (KPRankOneOpenCellKernel.open_cell_correspondence
    F ζ hζ q S.borel P (S.openCell P) .plus 0).2 φ hl hs
  refine ⟨f, hf.1, ?_⟩
  intro x
  have he : S.borel.liftedW⁻¹ *
      (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) =
      KPRankOneOpenCellKernel.openCoordinate F ζ hζ q x := by
    simp only [KPRankOneOpenCellKernel.openCoordinate,
      (S.openCell P).weyl_eq, (S.openCell P).upper_eq]
  rw [he, hf.2 x]
  change (U : Set (LocalField F q)).indicator (fun _ => v) x = if x ∈ U then v else 0
  exact Set.indicator_apply _ _ _

end DedekindZetaZeroFree.KPRankOneForwardTestVector.ActualSource

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.Cubic.ArithmeticCentralEmbedding
section







noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair

open scoped NumberField
open NumberField IsDedekindDomain
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)

theorem canonicalProjection_eq (P : Polarization S.heisenberg) :
    S.borel.projection = KPLocalSmoothRepresentation.projection F ζ hζ q := by
  apply MonoidHom.ext
  intro g
  induction g using QuotientGroup.induction_on with
  | _ g => exact (S.openCell P).projection_eq g

theorem canonicalKernel_eq (P : Polarization S.heisenberg) :
    S.borel.projection.ker =
      (KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q)).range := by
  letI := KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr q)
  letI : Group (KPPGLLocalCover.LocalPGL2 F (Sum.inr q)) :=
    @QuotientGroup.Quotient.group _ _ (KPPGLLocalCover.scalarSubgroup F (Sum.inr q))
      (KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr q))
  rw [canonicalProjection_eq F ζ hζ q S P]
  rw [KPPGLLocalCover.range_centralInjection_eq_ker_projection]
  ext g
  change KPLocalSmoothRepresentation.ordinaryPGLMap F q
    (KPPGLLocalCover.projection F ζ hζ (Sum.inr q) g) = 1 ↔
      KPPGLLocalCover.projection F ζ hζ (Sum.inr q) g = 1
  exact (map_eq_one_iff _
    (KPWildCompactProjectorKirillov.ClopenGluing.ordinaryPGLMap_injective F q))

theorem canonicalKernel_le_center (P : Polarization S.heisenberg) :
    S.borel.projection.ker ≤ Subgroup.center (ActualCover F ζ hζ q) := by
  rw [canonicalKernel_eq F ζ hζ q S P]
  exact KPPGLLocalCover.centralInjection_range_le_center F ζ hζ (Sum.inr q)

theorem canonicalKernel_finite (P : Polarization S.heisenberg) :
    Finite S.borel.projection.ker := by
  classical
  let f : rootsOfUnity 3 F → S.borel.projection.ker := fun e =>
    ⟨KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e, by
      rw [canonicalKernel_eq F ζ hζ q S P]
      exact ⟨e, rfl⟩⟩
  apply Finite.of_surjective f
  intro g
  have hg : g.val ∈ (KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q)).range := by
    rw [← canonicalKernel_eq F ζ hζ q S P]
    exact g.property
  obtain ⟨e, he⟩ := hg
  exact ⟨e, Subtype.ext he⟩

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.ResidueSymbols.TameCubicHilbertDetection
section






noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeLowShellSupport

open scoped NumberField Classical ValuativeRel
open NumberField IsDedekindDomain ValuativeRel
open LocalFieldTheory.IsNonarchimedeanLocalField

theorem exists_tame_cubic_unit_detecting_exponent
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (π : (KPTameCompact.K F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (KPTameCompact.K F q)
      (valuation (KPTameCompact.K F q) (π : KPTameCompact.K F q)) =
        WithZero.exp (-1 : ℤ))
    (e : ℤ) (he : (e : ZMod 3) ≠ 0) :
    ∃ u : (KPTameCompact.O F q)ˣ,
      (((KPLocalCover.coefficientEmbedding F ζ hζ
        (KPLocalCover.threeToSix F
          (KPHilbert.B3 F ζ hζ (Sum.inr q) π
            (KPTameCompact.unitInclusion F q u)))) : ℂ) ^ e) ≠ 1 := by
  let K := KPTameCompact.K F q
  let p := ClassFieldTheory.powerClass K (3 : ℕ+)
  let B := KPHilbert.finiteThreePairing F ζ hζ q
  have hvπ : valuationMap K (Additive.ofMul π) = -1 := by
    change Multiplicative.toAdd (WithZero.unzero _) = -1
    rw [WithZero.toAdd_unzero_eq_log]
    change WithZero.log ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (KPTameCompact.K F q))
      (valuation (KPTameCompact.K F q) (π : KPTameCompact.K F q))) = -1
    rw [hπ, WithZero.log_exp]
  have hvπinv : valuationMap K (Additive.ofMul π⁻¹) = 1 := by
    rw [valuationMap_ofMul_inv, hvπ]
    norm_num
  by_contra hn
  push Not at hn
  have hu : ∀ u : (KPTameCompact.O F q)ˣ,
      B (p (π ^ e)) (p (KPTameCompact.unitInclusion F q u)) = 1 := by
    intro u
    have hc : KPLocalCover.coefficientEmbedding F ζ hζ
        (KPLocalCover.threeToSix F
          (KPHilbert.B3 F ζ hζ (Sum.inr q) π
            (KPTameCompact.unitInclusion F q u)) ^ e) = 1 := by
      apply Units.ext
      simpa only [map_zpow, Units.val_zpow_eq_zpow_val, Units.val_one] using hn u
    have h6 := KPLocalCover.coefficientEmbedding_injective F ζ hζ
      (hc.trans (map_one _).symm)
    have h3 : (KPHilbert.B3 F ζ hζ (Sum.inr q) π
        (KPTameCompact.unitInclusion F q u)) ^ e = 1 := by
      apply Subtype.ext
      exact congrArg (fun z : rootsOfUnity 6 F => (z : Fˣ))
        (by simpa only [← map_zpow, map_one] using h6)
    rw [KPHilbert.B3_canonical] at h3
    simpa only [p, B, map_zpow, MonoidHom.zpow_apply] using h3
  have hs : B (p π) (p π) = 1 := by
    simpa only [KPHilbert.B3_canonical] using
      ((KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.2 π).1
  have hall : ∀ x : Kˣ, B (p (π ^ e)) (p x) = 1 := by
    intro x
    obtain ⟨u, hx⟩ := exists_integerUnit_mul_uniformizer_zpow K π⁻¹ hvπinv x
    rw [← hx]
    simp only [map_mul, map_zpow, map_inv, MonoidHom.zpow_apply, MonoidHom.inv_apply]
    have huu := hu u
    simp only [map_zpow, MonoidHom.zpow_apply] at huu
    change B (p π) (p ((integerUnitsToFieldUnits K) u)) ^ e = 1 at huu
    rw [huu]
    simp [hs]
  have hclass : p (π ^ e) = 1 := by
    apply NormalizedSymbolTransport.inverseTransport_left_nondegenerate
      (KPHilbert.finiteRootsThree F ζ hζ q)
      (ClassFieldTheory.finitePlaceAdicHilbertPairingFamily F 3 (KPHilbert.rootsThree F ζ hζ) q)
      (ClassFieldTheory.finitePlaceAdicHilbertPairingFamily_isLocallyHilbert F 3
        (KPHilbert.rootsThree F ζ hζ) q).2.2.1.1
    intro b
    induction b using QuotientGroup.induction_on with
    | H x => exact hall x
  obtain ⟨t, ht⟩ := (ClassFieldTheory.powerClass_eq_one_iff K 3 (π ^ e)).mp hclass
  have hv := congrArg (fun x : Kˣ => valuationMap K (Additive.ofMul x)) ht
  change valuationMap K (Additive.ofMul (t ^ (3 : ℕ))) =
    valuationMap K (Additive.ofMul (π ^ e)) at hv
  rw [valuationMap_ofMul_pow, valuationMap_ofMul_zpow, hvπ] at hv
  apply he
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd e 3).mpr
  refine ⟨-valuationMap K (Additive.ofMul t), ?_⟩
  linarith

end DedekindZetaZeroFree.KPTameTransposeLowShellSupport

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.BorelAndSignedWeylLifts
section






noncomputable section
namespace DedekindZetaZeroFree.KPForwardHomRepair

open scoped NumberField
open NumberField IsDedekindDomain
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)

theorem canonicalUpperRoot_eq (P : Polarization S.heisenberg)
    (x : LocalField F q) :
    (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) =
      KPRankOneOpenCellKernel.nLift F ζ hζ q x :=
  (S.openCell P).upper_eq x

theorem canonicalSignedWeyl_eq (P : Polarization S.heisenberg) :
    S.borel.liftedW = KPRankOneOpenCellKernel.signedWeyl F ζ hζ q :=
  (S.openCell P).weyl_eq

end DedekindZetaZeroFree.KPForwardHomRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.TailBruhatIdentity
section






noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField
open NumberField IsDedekindDomain
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneOpenCellKernel
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)

def actualLowerRoot (v : KPLocalExceptionalConstruction.LocalField F q) : ActualCover F ζ hζ q :=
  (signedWeyl F ζ hζ q)⁻¹ * nLift F ζ hζ q v * signedWeyl F ζ hζ q

def actualTailPhase (v : (KPLocalExceptionalConstruction.LocalField F q)ˣ) : rootsOfUnity 3 F := kappa F ζ hζ q v 0

theorem actualSignedWeyl_inv :
    (signedWeyl F ζ hζ q)⁻¹ = signedWeyl F ζ hζ q := by
  have h : signedWeyl F ζ hζ q ^ 2 = 1 := by
    simpa only [signedWeyl, signedWeyl_eq_prescribed_signed, KPPGLLocalCover.signedW] using
      KPPGLLocalCover.signedW_sq F ζ hζ (Sum.inr q)
  exact inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using h)

theorem actualKernelW_eq (P : Polarization S.heisenberg) (ε : Sign) :
    kernelW (KPLocalExceptionalConstruction.LocalField F q) S.borel ε = (signedWeyl F ζ hζ q)⁻¹ := by
  cases ε <;> simp [kernelW, (S.openCell P).weyl_eq, actualSignedWeyl_inv]

theorem actualLowerRoot_eq (P : Polarization S.heisenberg) (v : KPLocalExceptionalConstruction.LocalField F q) :
    actualLowerRoot F ζ hζ q v = lowerRootCoordinate (KPLocalExceptionalConstruction.LocalField F q) S.borel v := by
  simp [actualLowerRoot, lowerRootCoordinate, (S.openCell P).weyl_eq, (S.openCell P).upper_eq]

theorem actual_tail_bruhat (P : Polarization S.heisenberg) (ε : Sign)
    (v : (KPLocalExceptionalConstruction.LocalField F q)ˣ) :
    kernelW (KPLocalExceptionalConstruction.LocalField F q) S.borel ε *
      (S.borel.upperRoot (Multiplicative.ofAdd (-((v⁻¹ : (KPLocalExceptionalConstruction.LocalField F q)ˣ) : KPLocalExceptionalConstruction.LocalField F q))) :
        ActualCover F ζ hζ q) =
    KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) (actualTailPhase F ζ hζ q v) *
      hLift F ζ hζ q v * nLift F ζ hζ q ((v⁻¹ : (KPLocalExceptionalConstruction.LocalField F q)ˣ) : KPLocalExceptionalConstruction.LocalField F q) *
      actualLowerRoot F ζ hζ q (v : KPLocalExceptionalConstruction.LocalField F q) := by
  rw [actualKernelW_eq F ζ hζ q S P ε, (S.openCell P).upper_eq]
  have hb := lifted_bruhat_identity F ζ hζ q v 0
  have h := congrArg (fun a => a * signedWeyl F ζ hζ q) hb
  have hn : nLift F ζ hζ q 0 = 1 := by
    rw [← (S.openCell P).upper_eq]
    exact congrArg Subtype.val S.borel.upperRoot.map_one
  rw [hn, mul_one, inv_mul_cancel_right] at h
  simpa [actualTailPhase, actualLowerRoot, mul_assoc] using h

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.CubicTailPhaseInvariance
section







noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField
open NumberField IsDedekindDomain KPLocalExceptionalConstruction
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))

theorem actual_tail_phase_cube (u v : (LocalField F q)ˣ) :
    actualTailPhase F ζ hζ q (u ^ 3 * v) = actualTailPhase F ζ hζ q v := by

  simp only [actualTailPhase,
    DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion.SmallTail.SignedBlockAlgebra.kappa_eq_one]

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.TailInducingActionAndCubeClasses
section






noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField
open NumberField IsDedekindDomain
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneRootParameter
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)

def actualRootAction (P : Polarization S.heisenberg) (ε : Sign) (s : ℂ)
    (v : (LocalField F q)ˣ) : InducedModule P →ₗ[ℂ] InducedModule P :=
  inducingAction S.borel P (sourceSign ε) (sourceParameter ε s)
    (S.borel.torus ((S.openCell P).rootTorus v))

theorem actual_tail_inducing (P : Polarization S.heisenberg) (ε : Sign) (s : ℂ)
    (f : sectionSpace S.borel P (sourceSign ε) (sourceParameter ε s))
    (v : (LocalField F q)ˣ) (g : ActualCover F ζ hζ q) :
    f.val (kernelW (LocalField F q) S.borel ε *
      (S.borel.upperRoot (Multiplicative.ofAdd (-((v⁻¹ : (LocalField F q)ˣ) : LocalField F q))) :
        ActualCover F ζ hζ q) * g) =
    (ordinaryIota F ζ hζ (actualTailPhase F ζ hζ q v) : ℂ) •
      actualRootAction F ζ hζ q S P ε s v
        (f.val (actualLowerRoot F ζ hζ q (v : LocalField F q) * g)) := by
  rw [actual_tail_bruhat F ζ hζ q S P ε v]
  rw [← (S.openCell P).central_eq, ← (S.openCell P).torus_eq,
    ← (S.openCell P).upper_eq]
  simp only [mul_assoc]
  rw [f.property.1, f.property.1, f.property.1, upperRoot_trivial]
  have hc : inducingAction S.borel P (sourceSign ε) (sourceParameter ε s)
      (S.borel.torus ((S.openCell P).centralTorus (actualTailPhase F ζ hζ q v))) =
      (ordinaryIota F ζ hζ (actualTailPhase F ζ hζ q v) : ℂ) • LinearMap.id := by
    apply LinearMap.ext
    intro V
    have he := (S.openCell P).genuine (sourceSign ε) (actualTailPhase F ζ hζ q v) V
    rw [S.openCell_ordinary P] at he
    simpa [inducingAction, inducingScalar, deltaHalf, S.borel.retract_torus,
      (S.openCell P).central_coordinate, normPower, localAbs_one] using he
  rw [hc]
  rfl

theorem actualRootAction_cube (P : Polarization S.heisenberg) (ε : Sign) (s : ℂ)
    (u : (LocalField F q)ˣ) (V : InducedModule P) :
    actualRootAction F ζ hζ q S P ε s (u ^ 3) V =
      (deltaHalf S.borel (rootCubeLift S.borel u) *
        rootCharacter S.borel (sourceSign ε) (sourceParameter ε s) u) • V := by
  have ht : S.borel.torus ((S.openCell P).rootTorus (u ^ 3)) = rootCubeLift S.borel u := by
    apply Subtype.ext
    rw [(S.openCell P).torus_eq]
    change KPRankOneOpenCellKernel.hLift F ζ hζ q (u ^ 3) =
      (S.borel.torus (S.borel.cubeLift (u ^ 2)) : ActualCover F ζ hζ q)
    rw [S.torus_full, S.cube_actual]
    simp only [KPRankOneOpenCellKernel.hLift, ← pow_mul]
  unfold actualRootAction
  rw [ht]
  exact rootCharacter_inducingAction S.borel P _ _ u V

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.CompactBorelHeisenbergAction
section







noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair.CompactBorel
open scoped NumberField Valued
open NumberField IsDedekindDomain ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)

include P in

theorem torus_root (t : actualTorus F ζ hζ q) (x : LocalField F q) :
    (S.borel.torus t : ActualCover F ζ hζ q) *
      (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) *
      (S.borel.torus t : ActualCover F ζ hζ q)⁻¹ =
      (S.borel.upperRoot (Multiplicative.ofAdd ((S.borel.coordinate t : LocalField F q) * x)) : ActualCover F ζ hζ q) := by
  letI := canonicalKernel_finite F ζ hζ q S P
  let n : Multiplicative (LocalField F q) →* ActualCover F ζ hζ q :=
    S.borel.B.subtype.comp S.borel.upperRoot
  have ht : S.borel.projection (S.borel.torus t : ActualCover F ζ hζ q) ∈
      KPRankOneInductionRaw.diagonalTorus F q := by
    refine ⟨KubotaRankTwo.d (LocalField F q) (S.borel.coordinate t) 1, ?_, ?_, ?_⟩
    · exact (S.borel.torus_projection t).symm
    · simp
    · simp
  have htB : S.borel.projection (S.borel.torus t : ActualCover F ζ hζ q) ∈
      KPRankOneInductionRaw.upperBorel F q :=
    ⟨KubotaRankTwo.d (LocalField F q) (S.borel.coordinate t) 1, (S.borel.torus_projection t).symm, by simp⟩
  have hr : KPRankOneInductionRaw.borelRatio F q
      ⟨S.borel.projection (S.borel.torus t : ActualCover F ζ hζ q), htB⟩ = S.borel.coordinate t := by
    apply Units.ext
    simpa using KPRankOneInductionRaw.borelRatio_eq F q _
      (KubotaRankTwo.d (LocalField F q) (S.borel.coordinate t) 1)
      (S.borel.torus_projection t).symm (by simp)
  have h := FiniteCentralBorel.torusLift_conjugates_root F q S.borel.projection
    (canonicalKernel_le_center F ζ hζ q S P) n
    (fun y => S.borel.upperRoot_projection y) (S.borel.torus t) ht htB x
  simpa [n, hr] using h

include P in

theorem weyl_involutive (t : actualTorus F ζ hζ q) : S.borel.weyl (S.borel.weyl t) = t := by
  apply S.borel.torus_injective
  apply Subtype.ext
  rw [S.borel.weyl_from_lift, S.borel.weyl_from_lift, (S.openCell P).weyl_eq]
  nth_rw 2 [← actualSignedWeyl_inv F ζ hζ q]
  simp [mul_assoc]
  nth_rw 1 [← actualSignedWeyl_inv F ζ hζ q]
  exact inv_mul_cancel _

include P in

theorem kernel_torus (ε : Sign) (t : actualTorus F ζ hζ q) :
    kernelW (LocalField F q) S.borel ε * (S.borel.torus t : ActualCover F ζ hζ q) =
      (S.borel.torus (S.borel.weyl t) : ActualCover F ζ hζ q) * kernelW (LocalField F q) S.borel ε := by
  rw [S.borel.weyl_from_lift, actualKernelW_eq F ζ hζ q S P ε, (S.openCell P).weyl_eq]
  simp [mul_assoc]

include P in

theorem root_torus (t : actualTorus F ζ hζ q) (x : LocalField F q) :
    (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) * S.borel.torus t =
      (S.borel.torus t : ActualCover F ζ hζ q) *
        S.borel.upperRoot (Multiplicative.ofAdd (((S.borel.coordinate t)⁻¹ : (LocalField F q)ˣ) * x)) := by
  have H := torus_root F ζ hζ q S P t⁻¹ x
  have H' := congrArg (fun z => (S.borel.torus t : ActualCover F ζ hζ q) * z) H
  simpa [map_inv, mul_assoc] using H'

include P in

theorem kernel_borel (ε : Sign) (b : S.borel.B) (t : Multiplicative (LocalField F q))
    (ht : b = S.borel.torus (S.borel.retract b) * S.borel.upperRoot t) (x : LocalField F q) :
    kernelW (LocalField F q) S.borel ε *
      (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) * b =
    (S.borel.torus (S.borel.weyl (S.borel.retract b)) : ActualCover F ζ hζ q) *
      (kernelW (LocalField F q) S.borel ε *
        S.borel.upperRoot (Multiplicative.ofAdd
          ((((S.borel.coordinate (S.borel.retract b))⁻¹ : (LocalField F q)ˣ) : LocalField F q) * x + Multiplicative.toAdd t))) := by
  have ht' := congrArg Subtype.val ht
  rw [ht']
  simp only [Subgroup.coe_mul]
  rw [← mul_assoc, mul_assoc (kernelW (LocalField F q) S.borel ε),
    root_torus F ζ hζ q S P, ← mul_assoc, kernel_torus F ζ hζ q S P]
  simp only [mul_assoc]
  rw [← Subgroup.coe_mul, ← map_mul]
  rfl

theorem source_weyl_action (ε : Sign) (s : ℂ) (b : S.borel.B)
    (hb : (b : ActualCover F ζ hζ q) ∈ S.iwasawa.compact.toOpenSubgroup)
    (v : InducedModule P) :
    inducingAction S.borel P (sourceSign ε) s
      (S.borel.torus (S.borel.weyl (S.borel.retract b))) v =
      inducingAction S.borel P (targetSign ε) 0 b v := by
  have hn := S.iwasawa.intersection_norm b hb
  have hi : localAbs (LocalField F q)
      ((S.borel.coordinate (S.borel.retract b))⁻¹) = 1 := by
    have HH := localAbs_mul (LocalField F q)
      (S.borel.coordinate (S.borel.retract b)) (S.borel.coordinate (S.borel.retract b))⁻¹
    simpa [hn, localAbs_one] using HH.symm
  cases ε <;>
    simp [inducingAction, inducingScalar, deltaHalf, normPower, S.borel.retract_torus,
      KPRankOneReversePairGeneric.GraphTwist.coordinate_weyl_inverse,
      hn, hi, borelAction, weylConjugate, sourceSign, targetSign,
      weyl_involutive F ζ hζ q S P]
  · rfl
  · change (tau P) (S.borel.weyl (S.borel.weyl (S.borel.retract b))) v = _
    rw [weyl_involutive F ζ hζ q S P]

end DedekindZetaZeroFree.KPRankOneShellRepair.CompactBorel

end

end
