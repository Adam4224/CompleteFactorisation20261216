-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0287
public import DZ436.P0279
public import DZ436.P0246
public import DZ436.P0253
public import DZ436.P0269
public import DZ436.P0254
public import DedekindZetaZeroFree.LFunctions.Hecke.PrimeArtinValues

@[expose] public section

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.CompactPicture.OpenCellLaurentProfiles
section






namespace DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion.FiniteAnnulusSteps

open scoped NumberField Valued ValuativeRel Topology
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalStoneVonNeumann KPLocalPrincipalSeries KPRankOneShellContinuation
open KPRankOneOpenCellKernel KPRankOneCenterInducedDiagonalComparison
open KPRankOneReverseRegulatorShellsRaw

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
variable [ValuativeRel (LocalField F q)] [IsNonarchimedeanLocalField (LocalField F q)]
variable {H₀ D : Type} [Group H₀] [TopologicalSpace H₀] [IsTopologicalGroup H₀]
  [CommGroup D] [Finite D] [DecidableEq D]
variable (T : LocalHeisenbergData H₀ D)
variable (A : LocalBorelData (K := LocalField F q) (G := Cover F ζ hζ q) T)
variable (P : Polarization T)
variable [MeasurableSpace (LocalField F q)] [BorelSpace (LocalField F q)]

private theorem norm_root (y : (LocalField F q)ˣ) (r : ℂˣ) :
    normPower (LocalField F q) y (additiveParameter F q r) =
    (r : ℂ) ^ (-(WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt
      (LocalField F q) (valuation (LocalField F q) (y : LocalField F q))) : ℤ)) := by
  have hq : 0 < (residueCardinality (LocalField F q) : ℝ) := by exact_mod_cast Nat.card_pos (α := IsLocalRing.ResidueField (Valuation.integer (valuation (LocalField F q))))
  have hq1 : 1 < residueCardinality (LocalField F q) := Finite.one_lt_card
  have hlog : (Real.log (residueCardinality (LocalField F q) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos (by exact_mod_cast hq1)).ne'
  rw [normPower, localAbs, Real.log_rpow hq]
  unfold additiveParameter
  rw [Complex.ofReal_mul]
  have he : -Complex.log (r : ℂ) / (Real.log (residueCardinality (LocalField F q) : ℝ) : ℂ) *
      (↑((WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
        (valuation (LocalField F q) (y : LocalField F q))) : ℤ) : ℝ) *
       (Real.log (residueCardinality (LocalField F q) : ℝ) : ℂ)) =
      (-(WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
        (valuation (LocalField F q) (y : LocalField F q))) : ℤ) : ℂ) * Complex.log (r : ℂ) := by
    simp only [Complex.ofReal_intCast, Int.cast_neg]
    field_simp [hlog]
  rw [he]
  simpa only [Int.cast_neg] using (Complex.exp_int_mul (Complex.log (r : ℂ))
    (-(WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (y : LocalField F q))) : ℤ))).trans (by rw [Complex.exp_log r.ne_zero])

private theorem pointwise_monomial
    (B : Binding F ζ hζ q A P) (rep : D → H₀) (hrep : ∀ d, T.π (rep d) = d) (d : D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (g : Cover F ζ hζ q) :
    ∃ n : ℤ, ∀ r : ℂˣ,
      (actualSection F ζ hζ q T A P B rep hrep d φ hφ hcφ r).val g =
        (r : ℂ)^n • (actualSection F ζ hζ q T A P B rep hrep d φ hφ hcφ 1).val g := by
  classical
  let f (r : ℂˣ) := actualSection F ζ hζ q T A P B rep hrep d φ hφ hcφ r
  have hf (r : ℂˣ) := (Classical.choose_spec (center_pure_coordinate_section F ζ hζ q T A P B rep hrep d
    (additiveParameter F q r) φ hφ hcφ)).1
  by_cases hg : ∃ (b : A.B) (x : LocalField F q), g = (b : Cover F ζ hζ q) * openCoordinate F ζ hζ q x
  · obtain ⟨b,x,rfl⟩ := hg
    let n : ℤ := -(WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt
      (LocalField F q) (valuation (LocalField F q) (A.coordinate (A.retract b) : LocalField F q))) : ℤ)
    refine ⟨n, ?_⟩
    intro r
    have hx : (f r).val (openCoordinate F ζ hζ q x) = (f 1).val (openCoordinate F ζ hζ q x) :=
      (centerCoordinates T rep hrep).injective ((hf r).1 x |>.trans ((hf 1).1 x).symm)
    change (f r).val _ = (r : ℂ)^n • (f 1).val _
    rw [(f r).property.1, (f 1).property.1, hx]
    change (inducingScalar A (additiveParameter F q r) b) •
      centerTorus F ζ hζ q T A .plus (A.retract b) ((f 1).val (openCoordinate F ζ hζ q x)) =
      (r : ℂ)^n • ((inducingScalar A (additiveParameter F q 1) b) •
      centerTorus F ζ hζ q T A .plus (A.retract b) ((f 1).val (openCoordinate F ζ hζ q x)))
    rw [smul_smul]
    congr 1
    simp only [inducingScalar, norm_root, Units.val_one, one_zpow, mul_one]
    exact mul_comm _ _
  · refine ⟨0, fun r => ?_⟩
    change (f r).val g = (r : ℂ)^0 • (f 1).val g
    have hr : (f r).val g = 0 := (hf r).2 g hg
    have h1 : (f 1).val g = 0 := (hf 1).2 g hg
    rw [hr,h1]; simp

private theorem two_smul_injective {V : Type*} [AddCommGroup V] [Module ℂ V]
    {v : V} (hv : v ≠ 0) {m n : ℤ} (h : (2 : ℂ)^m • v = (2 : ℂ)^n • v) : m = n := by
  have hs := smul_left_injective ℂ hv h
  have hr : (2 : ℝ)^m = (2 : ℝ)^n := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_zpow, Complex.ofReal_ofNat] using hs
  exact zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hr

private theorem lc_of_fixed {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    (f : G → V) (hf : SmoothVector vectorRightTranslation f) : IsLocallyConstant f := by
  obtain ⟨J,hJ⟩ := hf
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hc : Continuous (fun y : G => g⁻¹ * y) := continuous_const.mul continuous_id
  have hm : ∀ᶠ y in nhds g, g⁻¹ * y ∈ J :=
    hc.continuousAt.preimage_mem_nhds (by simpa using J.isOpen.mem_nhds J.one_mem)
  filter_upwards [hm] with y hy
  have he := congrFun (hJ (g⁻¹ * y) hy) g
  simpa [vectorRightTranslation] using he

private theorem reconstruction {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    (K : CompactOpenLevel G)
    (B : Subgroup G) (ρ : Representation ℂ B V)
    (family : ℂˣ → G → V)
    (hsm : ∀ r, SmoothVector vectorRightTranslation (family r))
    (hcov : ∀ r (b : B) (k k' : K.toOpenSubgroup),
      (k' : G) = (b : G) * (k : G) → family r k' = ρ b (family r k))
    (hmono : ∀ g, ∃ n : ℤ, ∀ r, family r g = (r : ℂ)^n • family 1 g) :
    ∃ (L : CompactOpenLevel G), (L.toOpenSubgroup : Subgroup G) ≤ K.toOpenSubgroup ∧
      ∃ (n : K.toOpenSubgroup → ℤ) (hn : (Set.range n).Finite),
      (∀ (r : ℂˣ) (k : K.toOpenSubgroup), family r k = (r : ℂ)^(n k) • family 1 k) ∧
      ∀ i : ℤ, let c := fun k : K.toOpenSubgroup => if n k = i then family 1 k else 0
      (∀ (b : B) (k k' : K.toOpenSubgroup), (k' : G) = (b : G) * (k : G) → c k' = ρ b (c k)) ∧
      SmoothVector (vectorRightTranslation (G := K.toOpenSubgroup)) c ∧
      (∀ (j : L.toOpenSubgroup) (k k' : K.toOpenSubgroup), (k' : G) = (k : G)*(j : G) → c k' = c k) := by
  classical
  let two : ℂˣ := Units.mk0 2 (by norm_num)
  let rawN (g : G) := Classical.choose (hmono g)
  have hraw (g : G) (r : ℂˣ) : family r g = (r : ℂ)^(rawN g) • family 1 g := Classical.choose_spec (hmono g) r
  let n (k : K.toOpenSubgroup) : ℤ := if family 1 k = 0 then 0 else rawN k
  have hnmono (k : K.toOpenSubgroup) (r : ℂˣ) : family r k = (r : ℂ)^(n k) • family 1 k := by
    dsimp [n]
    split_ifs with h
    · rw [hraw, h]; simp
    · exact hraw k r
  have ninv (k k' : K.toOpenSubgroup)
      (h1 : family 1 k' = family 1 k) (h2 : family two k' = family two k) : n k' = n k := by
    by_cases hz : family 1 k = 0
    · simp [n,h1,hz]
    · apply two_smul_injective hz
      rw [hnmono k' two, hnmono k two, h1] at h2
      exact h2
  obtain ⟨U,hU⟩ := hsm 1
  obtain ⟨W,hW⟩ := hsm two
  let L : CompactOpenLevel G :=
    ⟨K.toOpenSubgroup ⊓ U ⊓ W, (K.isCompact.inter_right U.isClosed).inter_right W.isClosed⟩
  have hL : (L.toOpenSubgroup : Subgroup G) ≤ K.toOpenSubgroup := fun g hg => hg.1.1
  have fixed (r : ℂˣ) (j : L.toOpenSubgroup) (k k' : K.toOpenSubgroup)
      (he : (k' : G) = (k : G)*(j : G)) : family r k' = family r k ∧ n k' = n k := by
    have h1 : family 1 k' = family 1 k := by
      have ht := congrFun (hU j j.property.1.2) k
      change family 1 ((k : G)*(j : G)) = family 1 k at ht
      rwa [← he] at ht
    have h2 : family two k' = family two k := by
      have ht := congrFun (hW j j.property.2) k
      change family two ((k : G)*(j : G)) = family two k at ht
      rwa [← he] at ht
    have hn := ninv k k' h1 h2
    exact ⟨by rw [hnmono k' r, hnmono k r, hn,h1],hn⟩
  have hnlc : IsLocallyConstant n := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro k
    have hl1 : IsLocallyConstant (fun k : K.toOpenSubgroup => family 1 k) := (lc_of_fixed (family 1) (hsm 1)).comp_continuous continuous_subtype_val
    have hl2 : IsLocallyConstant (fun k : K.toOpenSubgroup => family two k) := (lc_of_fixed (family two) (hsm two)).comp_continuous continuous_subtype_val
    have a := (IsLocallyConstant.iff_eventually_eq _).mp hl1 k
    have b := (IsLocallyConstant.iff_eventually_eq _).mp hl2 k
    filter_upwards [a,b] with k' h1 h2
    exact ninv k k' h1 h2
  letI : CompactSpace K.toOpenSubgroup := isCompact_iff_compactSpace.mp K.isCompact
  refine ⟨L,hL,n,hnlc.range_finite,(fun r k => hnmono k r),?_⟩
  intro i
  dsimp only
  have ccov (b : B) (k k' : K.toOpenSubgroup) (he : (k' : G) = (b : G)*(k : G)) :
      (if n k' = i then family 1 k' else 0) = ρ b (if n k = i then family 1 k else 0) := by
    have h1 := hcov 1 b k k' he
    by_cases hz : family 1 k = 0
    · have hz' : family 1 k' = 0 := by rw [h1,hz,map_zero]
      simp [hz,hz']
    · have hn : n k' = n k := by
        have hne : ρ b (family 1 k) ≠ 0 := by
          intro hh
          have ht := congrArg (ρ b⁻¹) hh
          apply hz
          simpa only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
            Module.End.one_apply, map_zero] using ht
        apply two_smul_injective hne
        have h2 := hcov two b k k' he
        rw [hnmono k' two, hnmono k two, h1, map_smul] at h2
        exact h2
      simp only [hn]
      split_ifs <;> simp [h1]
  have cfixed (j : L.toOpenSubgroup) (k k' : K.toOpenSubgroup)
      (he : (k' : G) = (k : G)*(j : G)) :
      (if n k' = i then family 1 k' else 0) = (if n k = i then family 1 k else 0) := by
    rw [(fixed 1 j k k' he).1, (fixed 1 j k k' he).2]
  refine ⟨ccov, ?_, cfixed⟩
  let LJ : OpenSubgroup K.toOpenSubgroup := L.toOpenSubgroup.comap K.toOpenSubgroup.toSubgroup.subtype continuous_subtype_val
  refine ⟨LJ, ?_⟩
  intro j hj
  funext k
  exact cfixed ⟨j,hj⟩ k (k*j) rfl

theorem compact_profile_uniform_laurent
    (I : IwasawaData A) (B : Binding F ζ hζ q A P)
    (rep : D → H₀) (hrep : ∀ d, T.π (rep d) = d) (d : D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ) :
    ∃ (L : CompactOpenLevel (Cover F ζ hζ q)),
      (L.toOpenSubgroup : Subgroup (Cover F ζ hζ q)) ≤ I.compact.toOpenSubgroup ∧
      ∃ ψ : ℤ →₀ centerCompactLevel F ζ hζ q T A I .plus L,
        ∀ r : ℂˣ,
          actualSection F ζ hζ q T A P B rep hrep d φ hφ hcφ r =
            centerCompactTrivialization F ζ hζ q T A I .plus (additiveParameter F q r)
              (ψ.sum (fun n f => (r : ℂ) ^ n • f)).val := by
  classical
  let family (r : ℂˣ) := (actualSection F ζ hζ q T A P B rep hrep d φ hφ hcφ r).val
  have hsm : ∀ r, SmoothVector vectorRightTranslation (family r) :=
    fun r => (actualSection F ζ hζ q T A P B rep hrep d φ hφ hcφ r).property.2
  have hcov (r : ℂˣ) (b : A.B) (k k' : I.compact.toOpenSubgroup)
      (he : (k' : Cover F ζ hζ q) = (b : Cover F ζ hζ q)*(k : Cover F ζ hζ q)) :
      family r k' = centerInducingAction F ζ hζ q T A .plus 0 b (family r k) := by
    have ht := (actualSection F ζ hζ q T A P B rep hrep d φ hφ hcφ r).property.1 b k
    have hb : (b : Cover F ζ hζ q) ∈ I.compact.toOpenSubgroup := by
      have he' : (b : Cover F ζ hζ q) = (k' : Cover F ζ hζ q)*(k : Cover F ζ hζ q)⁻¹ := by
        rw [he]; group
      rw [he']
      exact I.compact.toOpenSubgroup.mul_mem k'.property (I.compact.toOpenSubgroup.inv_mem k.property)
    have ha : centerInducingAction F ζ hζ q T A .plus (additiveParameter F q r) b =
        centerInducingAction F ζ hζ q T A .plus 0 b := by
      apply LinearMap.ext
      intro v
      change (inducingScalar A (additiveParameter F q r) b) •
        (centerTorus F ζ hζ q T A .plus (A.retract b) v) = (inducingScalar A 0 b) •
        (centerTorus F ζ hζ q T A .plus (A.retract b) v)
      simp [inducingScalar,normPower, I.intersection_norm b hb]
    change family r _ = _ at ht
    rw [← he,ha] at ht
    exact ht
  obtain ⟨L,hL,n,hn,hm,hc⟩ := reconstruction I.compact A.B
    (centerInducingAction F ζ hζ q T A .plus 0) family hsm hcov
    (pointwise_monomial F ζ hζ q T A P B rep hrep d φ hφ hcφ)
  let c (i : ℤ) : centerCompactLevel F ζ hζ q T A I .plus L :=
    ⟨⟨fun k => if n k = i then family 1 k else 0, (hc i).1, (hc i).2.1⟩, (hc i).2.2⟩
  have cs (i : ℤ) (hi : c i ≠ 0) : i ∈ hn.toFinset := by
    apply hn.mem_toFinset.mpr
    by_contra hni
    apply hi
    apply Subtype.ext
    apply Subtype.ext
    funext k
    have hne : n k ≠ i := fun h => hni ⟨k,h⟩
    simp [c,hne]
  let ψ : ℤ →₀ centerCompactLevel F ζ hζ q T A I .plus L := Finsupp.onFinset hn.toFinset c cs
  refine ⟨L,hL,ψ,?_⟩
  intro r
  apply (centerCompactTrivialization F ζ hζ q T A I .plus (additiveParameter F q r)).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  funext k
  change family r k = ((ψ.sum (fun i v => (r : ℂ)^i • v)).val).val k
  rw [hm r k]
  rw [show ψ.sum (fun i v => (r : ℂ)^i • v) = ∑ i ∈ hn.toFinset, (r : ℂ)^i • c i from
    Finsupp.sum_onFinset _ _ _ _ (by intros; simp)]
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply]
  change (r : ℂ)^n k • family 1 k = ∑ i ∈ hn.toFinset, (r : ℂ)^i • (if n k = i then family 1 k else 0)
  simp only [smul_ite, smul_zero]
  rw [Finset.sum_ite_eq, if_pos (hn.mem_toFinset.mpr ⟨k,rfl⟩)]

end
end DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion.FiniteAnnulusSteps

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.ReverseRegulatedFiniteAnnulus
section








namespace DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion

open scoped NumberField Valued ValuativeRel Topology
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalStoneVonNeumann KPLocalPrincipalSeries KPRankOneShellContinuation
open KPRankOneOpenCellKernel KPRankOneCenterInducedDiagonalComparison
open KPRankOneReverseRegulatorShellsRaw

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
variable [ValuativeRel (LocalField F q)] [IsNonarchimedeanLocalField (LocalField F q)]
variable {H₀ D : Type} [Group H₀] [TopologicalSpace H₀] [IsTopologicalGroup H₀]
  [CommGroup D] [Finite D] [DecidableEq D]
variable (T : LocalHeisenbergData H₀ D)
variable (A : LocalBorelData (K := LocalField F q) (G := Cover F ζ hζ q) T)
variable (P : Polarization T)
variable [MeasurableSpace (LocalField F q)] [BorelSpace (LocalField F q)]

variable {X : Type*} [MeasurableSpace X]

def integratedShellNumerator (ν : Measure X) (S : Finset (ℤ × ℤ))
    (c : (ℤ × ℤ) → X → ℂ) : ShellNumerator :=
  ∑ ij ∈ S, Finsupp.single ij (∫ x, c ij x ∂ν)

theorem evaluate_integratedShellNumerator (ν : Measure X) (S : Finset (ℤ × ℤ))
    (c : (ℤ × ℤ) → X → ℂ) (r Q : ℂ) :
    evaluateNumerator (integratedShellNumerator ν S c) r Q =
      ∑ ij ∈ S, (∫ x, c ij x ∂ν) * r ^ ij.1 * Q ^ ij.2 := by
  unfold integratedShellNumerator
  induction S using Finset.induction_on with
  | empty => simp [evaluateNumerator]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rw [evaluateNumerator, Finsupp.sum_add_index]
    · simp only [Finsupp.sum_single_index, mul_zero, zero_mul, add_zero]
      exact congrArg (_ + ·) ih
    · intro ij; simp
    · intro ij hij b d; ring

theorem integral_finite_shell_expansion (ν : Measure X) (S : Finset (ℤ × ℤ))
    (c : (ℤ × ℤ) → X → ℂ) (hc : ∀ ij ∈ S, Integrable (c ij) ν)
    (r Q den : ℂ) (f : X → ℂ)
    (hf : ∀ x, f x = (∑ ij ∈ S, c ij x * r ^ ij.1 * Q ^ ij.2) / den) :
    Integrable f ν ∧ (∫ x, f x ∂ν) =
      evaluateNumerator (integratedShellNumerator ν S c) r Q / den := by
  have hi : ∀ ij ∈ S, Integrable (fun x => c ij x * r ^ ij.1 * Q ^ ij.2) ν := by
    intro ij hij
    exact ((hc ij hij).mul_const _).mul_const _
  have hs := integrable_finsetSum S hi
  have hfun : f = fun x => (∑ ij ∈ S, c ij x * r ^ ij.1 * Q ^ ij.2) / den := funext hf
  rw [hfun]
  refine ⟨hs.div_const den, ?_⟩
  simp only [div_eq_mul_inv]
  rw [integral_mul_const, integral_finsetSum S hi, evaluate_integratedShellNumerator]
  congr 1
  apply Finset.sum_congr rfl
  intro ij hij
  rw [integral_mul_const, integral_mul_const]

theorem setIntegral_finite_shell_expansion (ν : Measure X) (E : Set X)
    (hE : MeasurableSet E) (S : Finset (ℤ × ℤ))
    (c : (ℤ × ℤ) → X → ℂ) (hc : ∀ ij ∈ S, IntegrableOn (c ij) E ν)
    (r Q den : ℂ) (f : X → ℂ)
    (hf : ∀ x ∈ E, f x = (∑ ij ∈ S, c ij x * r ^ ij.1 * Q ^ ij.2) / den) :
    IntegrableOn f E ν ∧ (∫ x in E, f x ∂ν) =
      evaluateNumerator (integratedShellNumerator (ν.restrict E) S c) r Q / den := by
  let g : X → ℂ := fun x => (∑ ij ∈ S, c ij x * r ^ ij.1 * Q ^ ij.2) / den
  obtain ⟨hi, he⟩ := integral_finite_shell_expansion (ν.restrict E) S c hc r Q den g
    (fun _ => rfl)
  exact ⟨IntegrableOn.congr_fun hi (fun x hx => (hf x hx).symm) hE,
    (setIntegral_congr_fun hE hf).trans he⟩

end
end DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.TranslatedBorelCellPartitions
section






open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel

namespace DedekindZetaZeroFree.KPActualResidueSources

open KPLocalStoneVonNeumann KPLocalPrincipalSeries KPRankOneOpenCellKernel
open KPActualScalarBinding

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
variable (S : ActualKPBinding F ζ hζ q)

open KPJacquetBruhatCharts KPLocalSmoothRepresentation

 abbrev K := LocalField F q
 abbrev G := Cover F ζ hζ q
 abbrev O : Set (K F q) := {s | valuation (K F q) s ≤ 1}
 abbrev M : Set (K F q) := {s | valuation (K F q) s < 1}
 def E0 : Set (G F ζ hζ q) :=
  {x | ∃ h : x ∈ omega F ζ hζ q, omegaCoordinate F ζ hζ q ⟨x,h⟩ ∈ O F q}
 def E1 : Set (G F ζ hζ q) :=
  {x | ∃ h : x ∈ delta F ζ hζ q, deltaCoordinate F ζ hζ q ⟨x,h⟩ ∈ M F q}

private theorem M_clopen : IsClopen (M F q) := by
  have hM : IsOpen (M F q) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rw [IsValuativeTopology.mem_nhds_iff]
    refine ⟨1, ?_⟩
    rintro y ⟨t,ht,rfl⟩
    change valuation (K F q) (x + t) < 1
    exact (valuation (K F q)).map_add x t |>.trans_lt (max_lt hx ht)
  exact ⟨AddSubgroup.isClosed_of_isOpen
    (Valuation.ltAddSubgroup (valuation (K F q)) 1) hM, hM⟩
private theorem O_clopen : IsClopen (O F q) := by
  have hO : IsOpen (O F q) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rw [IsValuativeTopology.mem_nhds_iff]
    refine ⟨1, ?_⟩
    rintro y ⟨t,ht,rfl⟩
    change valuation (K F q) (x + t) ≤ 1
    exact (valuation (K F q)).map_add x t |>.trans (max_le hx ht.le)
  exact ⟨AddSubgroup.isClosed_of_isOpen
    ((valuation (K F q)).leAddSubgroup 1) hO, hO⟩
private theorem O_compact : IsCompact (O F q) :=
  IsNonarchimedeanLocalField.isCompact_closedBall (K F q) 1
private theorem M_compact : IsCompact (M F q) :=
  (O_compact F q).of_isClosed_subset (M_clopen F q).isClosed (fun x h => show valuation (K F q) x ≤ 1 from le_of_lt h)
private theorem E0_open : IsOpen (E0 F ζ hζ q) := by
  let h := omegaHomeomorph F ζ hζ q (KPAdelicCoverRestrictedProduct.depth F ζ hζ q)
    (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)
  have hc : Continuous (omegaCoordinate F ζ hζ q) := by
    have he : Prod.snd ∘ h.symm = omegaCoordinate F ζ hζ q := rfl
    rw [← he]
    exact continuous_snd.comp h.symm.continuous
  have he : E0 F ζ hζ q = Subtype.val ''
      ((omegaCoordinate F ζ hζ q) ⁻¹' O F q) := by ext; simp [E0]
  rw [he]
  exact ((charts_open_and_borel_closed F ζ hζ q _
    (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).1.isOpenMap_subtype_val)
      _ ((O_clopen F q).isOpen.preimage hc)
private theorem E1_open : IsOpen (E1 F ζ hζ q) := by
  let h := deltaHomeomorph F ζ hζ q (KPAdelicCoverRestrictedProduct.depth F ζ hζ q)
    (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)
  have hc : Continuous (deltaCoordinate F ζ hζ q) := by
    have he : Prod.snd ∘ h.symm = deltaCoordinate F ζ hζ q := rfl
    rw [← he]
    exact continuous_snd.comp h.symm.continuous
  have he : E1 F ζ hζ q = Subtype.val ''
      ((deltaCoordinate F ζ hζ q) ⁻¹' M F q) := by ext; simp [E1]
  rw [he]
  exact ((charts_open_and_borel_closed F ζ hζ q _
    (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).2.1.isOpenMap_subtype_val)
      _ ((M_clopen F q).isOpen.preimage hc)

private theorem E_cover : E0 F ζ hζ q ∪ E1 F ζ hζ q = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases hx : x ∈ omega F ζ hζ q
  · let s := omegaCoordinate F ζ hζ q ⟨x,hx⟩
    by_cases hs : s ∈ O F q
    · exact Or.inl ⟨hx,hs⟩
    · obtain ⟨A,hA,hc⟩ := hx
      have hx : x ∈ omega F ζ hζ q := ⟨A,hA,hc⟩
      have hd : A 1 1 ≠ 0 := by
        intro hd
        have h0 : s = 0 := by simp [s, omegaCoordinate_eq F ζ hζ q ⟨x,hx⟩ A hA, hd]
        exact hs (by simp [h0, O])
      have hδ : x ∈ delta F ζ hζ q := ⟨A,hA,hd⟩
      refine Or.inr ⟨hδ, ?_⟩
      have ho := overlap_coordinates F ζ hζ q x hx hδ
      change valuation (K F q) (deltaCoordinate F ζ hζ q ⟨x,hδ⟩) < 1
      rw [← inv_eq_iff_eq_inv.mpr ho.1]
      exact (Valuation.val_le_one_or_val_inv_lt_one (valuation (K F q)) s).resolve_left hs
  · have hd : x ∈ delta F ζ hζ q := by
      have hc := charts_cover F ζ hζ q
      exact (show x ∈ omega F ζ hζ q ∪ delta F ζ hζ q by rw [hc]; trivial).resolve_left hx
    obtain ⟨A,hA,hd'⟩ := hd
    have hd : x ∈ delta F ζ hζ q := ⟨A,hA,hd'⟩
    have hc : A 1 0 = 0 := by
      by_contra hc
      exact hx ⟨A,hA,hc⟩
    refine Or.inr ⟨hd, ?_⟩
    simp [M, deltaCoordinate_eq F ζ hζ q ⟨x,hd⟩ A hA, hc]

private theorem E_disjoint : Disjoint (E0 F ζ hζ q) (E1 F ζ hζ q) := by
  rw [Set.disjoint_left]
  rintro x ⟨hx,h0⟩ ⟨hδ,h1⟩
  have ho := overlap_coordinates F ζ hζ q x hx hδ
  change valuation (K F q) (omegaCoordinate F ζ hζ q ⟨x,hx⟩) ≤ 1 at h0
  change valuation (K F q) (deltaCoordinate F ζ hζ q ⟨x,hδ⟩) < 1 at h1
  have hn := ho.2.1
  have hv : valuation (K F q) (omegaCoordinate F ζ hζ q ⟨x,hx⟩) ≠ 0 := by simpa
  have he : deltaCoordinate F ζ hζ q ⟨x,hδ⟩ =
      (omegaCoordinate F ζ hζ q ⟨x,hx⟩)⁻¹ := by rw [ho.1, inv_inv]
  rw [he, map_inv₀] at h1
  exact not_lt_of_ge (by simpa using (inv_le_inv₀ (show (0 : ValueGroupWithZero (K F q)) < 1 by simp) (zero_lt_iff.mpr hv)).mpr h0) h1
private theorem E0_rep (x : G F ζ hζ q) (A : KPRankOneInduction.GL2 F q)
    (ha : Matrix.ProjGenLinGroup.mk A = projection F ζ hζ q x) :
    x ∈ E0 F ζ hζ q ↔ A 1 0 ≠ 0 ∧ valuation (K F q) (A 1 1 / A 1 0) ≤ 1 := by
  constructor
  · rintro ⟨hx,hv⟩
    have hc : A 1 0 ≠ 0 := (mem_ordinaryOmega_iff F q A).mp (ha.symm ▸ hx)
    exact ⟨hc, by simpa [omegaCoordinate_eq F ζ hζ q ⟨x,hx⟩ A ha] using hv⟩
  · rintro ⟨hc,hv⟩
    have hx : x ∈ omega F ζ hζ q := ⟨A,ha,hc⟩
    exact ⟨hx, by simpa [omegaCoordinate_eq F ζ hζ q ⟨x,hx⟩ A ha] using hv⟩
private theorem E1_rep (x : G F ζ hζ q) (A : KPRankOneInduction.GL2 F q)
    (ha : Matrix.ProjGenLinGroup.mk A = projection F ζ hζ q x) :
    x ∈ E1 F ζ hζ q ↔ A 1 1 ≠ 0 ∧ valuation (K F q) (A 1 0 / A 1 1) < 1 := by
  constructor
  · rintro ⟨hx,hv⟩
    have hc : A 1 1 ≠ 0 := (mem_ordinaryDelta_iff F q A).mp (ha.symm ▸ hx)
    exact ⟨hc, by simpa [deltaCoordinate_eq F ζ hζ q ⟨x,hx⟩ A ha] using hv⟩
  · rintro ⟨hc,hv⟩
    have hx : x ∈ delta F ζ hζ q := ⟨A,ha,hc⟩
    exact ⟨hx, by simpa [deltaCoordinate_eq F ζ hζ q ⟨x,hx⟩ A ha] using hv⟩

private theorem bottom_mul (B A : KPRankOneInduction.GL2 F q) (hb : B 1 0 = 0)
    (j : Fin 2) : (B * A : KPRankOneInduction.GL2 F q) 1 j = B 1 1 * A 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, hb]
private theorem E0_left (b : Borel F ζ hζ q) (x : G F ζ hζ q) :
    b.val * x ∈ E0 F ζ hζ q ↔ x ∈ E0 F ζ hζ q := by
  obtain ⟨B,hB,hb⟩ := b.property
  obtain ⟨A,hA⟩ := Matrix.ProjGenLinGroup.mk_surjective (projection F ζ hζ q x)
  have hBA : Matrix.ProjGenLinGroup.mk (B*A) = projection F ζ hζ q (b.val*x) := by
    rw [map_mul, map_mul, hB, hA]
  rw [E0_rep F ζ hζ q _ (B*A) hBA, E0_rep F ζ hζ q _ A hA,
    bottom_mul F q B A hb 0, bottom_mul F q B A hb 1]
  have hn : B 1 1 ≠ 0 := by
    intro hn
    exact B.det_ne_zero (by simp [Matrix.det_fin_two, hb, hn])
  simp [hn, mul_div_mul_left]
private theorem E1_left (b : Borel F ζ hζ q) (x : G F ζ hζ q) :
    b.val * x ∈ E1 F ζ hζ q ↔ x ∈ E1 F ζ hζ q := by
  obtain ⟨B,hB,hb⟩ := b.property
  obtain ⟨A,hA⟩ := Matrix.ProjGenLinGroup.mk_surjective (projection F ζ hζ q x)
  have hBA : Matrix.ProjGenLinGroup.mk (B*A) = projection F ζ hζ q (b.val*x) := by
    rw [map_mul, map_mul, hB, hA]
  rw [E1_rep F ζ hζ q _ (B*A) hBA, E1_rep F ζ hζ q _ A hA,
    bottom_mul F q B A hb 0, bottom_mul F q B A hb 1]
  have hn : B 1 1 ≠ 0 := by
    intro hn
    exact B.det_ne_zero (by simp [Matrix.det_fin_two, hb, hn])
  simp [hn, mul_div_mul_left]

 def mu (s : K F q) : KPRankOneInduction.GL2 F q :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0,1;-1,-s] (by simp [Matrix.det_fin_two])
private theorem proj_mu (s : K F q) :
    projection F ζ hζ q (openCoordinate F ζ hζ q s) = Matrix.ProjGenLinGroup.mk (mu F q s) := by
  have hp : projection F ζ hζ q (signedWeyl F ζ hζ q) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.w (K F q)) := by
    change Matrix.ProjGenLinGroup.mk (signedWeylRaw F ζ hζ q).g = _
    rw [signedWeyl_matrix]
  have hn : projection F ζ hζ q (nLift F ζ hζ q s) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n (K F q) s) := rfl
  have hm : (KubotaRankTwo.w (K F q))⁻¹ * KubotaRankTwo.n (K F q) s = mu F q s := by
    apply inv_mul_eq_of_eq_mul
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KubotaRankTwo.coe_w, KubotaRankTwo.coe_n, mu, Matrix.mul_apply]
  rw [openCoordinate, map_mul, map_inv, hp, hn, ← map_inv, ← map_mul, hm]
private theorem proj_W : projection F ζ hζ q (KPPGLLocalCover.W F ζ hζ (Sum.inr q)) =
    Matrix.ProjGenLinGroup.mk (KPStandardLocalRootLifts.weylSwap (K F q)) := rfl
private theorem swap_inv : (KPStandardLocalRootLifts.weylSwap (K F q))⁻¹ =
    KPStandardLocalRootLifts.weylSwap (K F q) := by
  apply inv_eq_of_mul_eq_one_right
  ext i j
  fin_cases i <;> fin_cases j <;> simp [KPStandardLocalRootLifts.weylSwap, Matrix.mul_apply]
private theorem E0_pullback : {s : K F q | openCoordinate F ζ hζ q s ∈ E0 F ζ hζ q} = O F q := by
  ext s
  rw [Set.mem_ofPred_eq, E0_rep F ζ hζ q _ (mu F q s) (proj_mu F ζ hζ q s).symm]
  simp [mu, O]
private theorem E1_pullback : {s : K F q | openCoordinate F ζ hζ q s *
    (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹ ∈ E1 F ζ hζ q} = M F q := by
  ext s
  have hp : Matrix.ProjGenLinGroup.mk
      (mu F q s * KPStandardLocalRootLifts.weylSwap (K F q)) =
      projection F ζ hζ q (openCoordinate F ζ hζ q s *
        (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹) := by
    simp only [map_mul, map_inv, proj_mu, proj_W]
    rw [← map_inv, swap_inv]
  rw [Set.mem_ofPred_eq, E1_rep F ζ hζ q _ _ hp]
  simp [mu, KPStandardLocalRootLifts.weylSwap, Matrix.mul_apply, Fin.sum_univ_two, M]

private theorem omega_signed_factor (x : G F ζ hζ q) (hx : x ∈ omega F ζ hζ q) :
    ∃ b : Borel F ζ hζ q, x = b.val * openCoordinate F ζ hζ q
      (omegaCoordinate F ζ hζ q ⟨x,hx⟩) := by
  let s := omegaCoordinate F ζ hζ q ⟨x,hx⟩
  have hb : x * (openCoordinate F ζ hζ q s)⁻¹ ∈ Borel F ζ hζ q := by
    obtain ⟨A,hA,hc⟩ := hx
    have hs : s = A 1 1 / A 1 0 := omegaCoordinate_eq F ζ hζ q ⟨x,⟨A,hA,hc⟩⟩ A hA
    refine ⟨A * (mu F q s)⁻¹, ?_, ?_⟩
    · simp only [map_mul, map_inv, proj_mu, hA]
    · have hi : (mu F q s)⁻¹ = Matrix.GeneralLinearGroup.mkOfDetNeZero
          !![-s,-1;1,0] (by simp [Matrix.det_fin_two]) := by
        apply inv_eq_of_mul_eq_one_right
        ext i j
        fin_cases i <;> fin_cases j <;> simp [mu, Matrix.mul_apply]
      rw [hi]
      simp [Matrix.mul_apply, Fin.sum_univ_two, hs]
      field_simp
      ring
  exact ⟨⟨_,hb⟩, by simp [s, mul_assoc]⟩
private theorem delta_right_W_omega (x : G F ζ hζ q) (hx : x ∈ delta F ζ hζ q) :
    x * KPPGLLocalCover.W F ζ hζ (Sum.inr q) ∈ omega F ζ hζ q := by
  obtain ⟨A,hA,hd⟩ := hx
  refine ⟨A * KPStandardLocalRootLifts.weylSwap (K F q), ?_, ?_⟩
  · rw [map_mul, map_mul, proj_W, hA]
  · simpa [KPStandardLocalRootLifts.weylSwap, Matrix.mul_apply, Fin.sum_univ_two] using hd

private theorem E_compl : (E0 F ζ hζ q)ᶜ = E1 F ζ hζ q := by
  ext x
  have hc : x ∈ E0 F ζ hζ q ∨ x ∈ E1 F ζ hζ q := by
    have hc := E_cover F ζ hζ q
    exact show x ∈ E0 F ζ hζ q ∪ E1 F ζ hζ q by rw [hc]; trivial
  have hd := Set.disjoint_left.mp (E_disjoint F ζ hζ q)
  exact ⟨fun h => hc.resolve_left h, fun h h0 => hd h0 h⟩
private theorem E0_clopen : IsClopen (E0 F ζ hζ q) := by
  refine ⟨?_, E0_open F ζ hζ q⟩
  rw [← isOpen_compl_iff, E_compl]
  exact E1_open F ζ hζ q
private theorem E1_clopen : IsClopen (E1 F ζ hζ q) := by
  rw [← E_compl]
  exact (E0_clopen F ζ hζ q).compl

theorem actual_translated_cell_clopen_partition :
    ∃ (N : ℕ) (g : Fin N → Cover F ζ hζ q)
      (E : Fin N → Set (Cover F ζ hζ q)),
      (∀ i, IsClopen (E i)) ∧
      (∀ i (b : S.borel.B) (x : Cover F ζ hζ q),
        ((b : Cover F ζ hζ q) * x ∈ E i ↔ x ∈ E i)) ∧
      Pairwise (fun i j => Disjoint (E i) (E j)) ∧
      (⋃ i, E i) = Set.univ ∧
      (∀ i (x : Cover F ζ hζ q), x ∈ E i →
        ∃ (b : S.borel.B) (s : LocalField F q),
          x = (b : Cover F ζ hζ q) * openCoordinate F ζ hζ q s * (g i)⁻¹) ∧
      (∀ i, IsCompact {s : LocalField F q |
        openCoordinate F ζ hζ q s * (g i)⁻¹ ∈ E i}) := by
  classical
  let g : Fin 2 → G F ζ hζ q := ![1, KPPGLLocalCover.W F ζ hζ (Sum.inr q)]
  let E : Fin 2 → Set (G F ζ hζ q) := ![E0 F ζ hζ q, E1 F ζ hζ q]
  refine ⟨2,g,E,?_,?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact E0_clopen F ζ hζ q
    · exact E1_clopen F ζ hζ q
  · intro i b x
    let b' : Borel F ζ hζ q := ⟨b.val, by change b.val ∈ KPExceptionalRaw.actualBorel F ζ hζ q; rw [← S.borel_eq]; exact b.property⟩
    fin_cases i
    · exact E0_left F ζ hζ q b' x
    · exact E1_left F ζ hζ q b' x
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact E_disjoint F ζ hζ q
    · exact (E_disjoint F ζ hζ q).symm
    · exact (hij rfl).elim
  · apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ E0 F ζ hζ q ∪ E1 F ζ hζ q := by rw [E_cover]; trivial
    rcases hx with hx | hx
    · exact Set.mem_iUnion.mpr ⟨0,hx⟩
    · exact Set.mem_iUnion.mpr ⟨1,hx⟩
  · intro i x hx
    fin_cases i
    · obtain ⟨hΩ,hv⟩ := hx
      obtain ⟨b,hb⟩ := omega_signed_factor F ζ hζ q x hΩ
      refine ⟨⟨b.val, by rw [S.borel_eq]; exact b.property⟩,
        omegaCoordinate F ζ hζ q ⟨x,hΩ⟩, ?_⟩
      simpa [g] using hb
    · obtain ⟨hΔ,hv⟩ := hx
      obtain ⟨b,hb⟩ := omega_signed_factor F ζ hζ q
        (x * KPPGLLocalCover.W F ζ hζ (Sum.inr q))
        (delta_right_W_omega F ζ hζ q x hΔ)
      refine ⟨⟨b.val, by rw [S.borel_eq]; exact b.property⟩,
        omegaCoordinate F ζ hζ q ⟨x * KPPGLLocalCover.W F ζ hζ (Sum.inr q),
          delta_right_W_omega F ζ hζ q x hΔ⟩, ?_⟩
      have he := congrArg (fun a : G F ζ hζ q =>
        a * (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹) hb
      simpa [g, mul_assoc] using he
  · intro i
    fin_cases i
    · simpa [g,E] using (E0_pullback F ζ hζ q ▸ O_compact F q)
    · simpa [g,E] using (E1_pullback F ζ hζ q ▸ M_compact F q)

end
end DedekindZetaZeroFree.KPActualResidueSources

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.CyclicIrreducibleQuotients
section







namespace DedekindZetaZeroFree.KPCyclicQuotient

def cyclicSubmodule {G U : Type*} [Group G] [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ G U) (u : U) : Submodule ℂ U :=
  Submodule.span ℂ (Set.range fun g : G => ρ g u)

theorem cyclicSubmodule_stable {G U : Type*} [Group G]
    [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ G U) (u : U) :
    ∀ g : G, cyclicSubmodule ρ u ≤ (cyclicSubmodule ρ u).comap (ρ g) := by
  intro g
  refine Submodule.span_le.mpr ?_
  rintro x ⟨h, rfl⟩
  change ρ g (ρ h u) ∈ cyclicSubmodule ρ u
  rw [← Module.End.mul_apply, ← map_mul]
  exact Submodule.subset_span ⟨g * h, rfl⟩

def cyclicRepresentation {G U : Type*} [Group G] [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ G U) (u : U) :
    Representation ℂ G (cyclicSubmodule ρ u) :=
  ρ.subrepresentation (cyclicSubmodule ρ u) (cyclicSubmodule_stable ρ u)

def quotientMap {G U : Type*} [Group G] [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ G U) (M : Submodule ℂ U)
    (hM : ∀ g : G, M ≤ M.comap (ρ g)) :
    Representation.IntertwiningMap ρ (ρ.quotient M hM) where
  toLinearMap := M.mkQ
  isIntertwining' _ := rfl

theorem exists_maximal_cyclic_quotient {G U : Type*} [Group G]
    [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ G U)
    (u : U) (hu : u ≠ 0) :
    ∃ M : Submodule ℂ (cyclicSubmodule ρ u),
      ∃ hM : ∀ g : G, M ≤ M.comap (cyclicRepresentation ρ u g),
        M ≠ ⊤ ∧
        (∀ (L : Submodule ℂ (cyclicSubmodule ρ u)),
          (∀ g : G, L ≤ L.comap (cyclicRepresentation ρ u g)) →
          M ≤ L → L ≠ ⊤ → L = M) ∧
        Nontrivial ((cyclicSubmodule ρ u) ⧸ M) ∧
        Representation.IsIrreducible ((cyclicRepresentation ρ u).quotient M hM) ∧
        Function.Surjective (quotientMap (cyclicRepresentation ρ u) M hM) := by
  classical
  let C := cyclicSubmodule ρ u
  let τ := cyclicRepresentation ρ u
  have huC : u ∈ C := by
    apply Submodule.subset_span
    exact ⟨1, by simp⟩
  let v : C := ⟨u, huC⟩
  have generates : ∀ L : Submodule ℂ C,
      (∀ g : G, L ≤ L.comap (τ g)) → v ∈ L → L = ⊤ := by
    intro L hL hv
    apply top_unique
    intro x _
    have hx : (x : U) ∈ L.map C.subtype := by
      have hspan : C ≤ L.map C.subtype := by
        apply Submodule.span_le.mpr
        rintro _ ⟨g, rfl⟩
        exact ⟨τ g v, hL g hv, rfl⟩
      exact hspan x.property
    obtain ⟨y, hy, he⟩ := hx
    have : y = x := Subtype.ext he
    simpa [this] using hy
  let P : Set (Submodule ℂ C) :=
    {L | (∀ g : G, L ≤ L.comap (τ g)) ∧ v ∉ L}
  obtain ⟨M, hMmax⟩ := zorn_le₀ P (by
    intro c hc hchain
    by_cases hne : c.Nonempty
    · refine ⟨sSup c, ⟨?_, ?_⟩, fun L hL => le_sSup hL⟩
      · intro g x hx
        obtain ⟨L, hL, hxL⟩ := (Submodule.mem_sSup_of_directed hne hchain.directedOn).mp hx
        exact le_sSup hL ((hc hL).1 g hxL)
      · intro hv
        obtain ⟨L, hL, hvL⟩ := (Submodule.mem_sSup_of_directed hne hchain.directedOn).mp hv
        exact (hc hL).2 hvL
    · refine ⟨⊥, ⟨?_, ?_⟩, ?_⟩
      · intro g x hx
        change x = 0 at hx
        simpa [hx]
      · simpa [v, Submodule.mem_bot, Subtype.ext_iff] using hu
      · intro L hL
        exact False.elim (hne ⟨L, hL⟩))
  have hM : ∀ g : G, M ≤ M.comap (τ g) := hMmax.prop.1
  have hproper : M ≠ ⊤ := by
    intro he
    exact hMmax.prop.2 (he ▸ Submodule.mem_top)
  have hmax : ∀ L : Submodule ℂ C, (∀ g : G, L ≤ L.comap (τ g)) →
      M ≤ L → L ≠ ⊤ → L = M := by
    intro L hL hML hp
    exact le_antisymm (hMmax.2 ⟨hL, fun hv => hp (generates L hL hv)⟩ hML) hML
  have hn : Nontrivial (C ⧸ M) := Submodule.Quotient.nontrivial_iff.mpr hproper
  have hirr : Representation.IsIrreducible (τ.quotient M hM) := by
    letI := hn
    have hnt : Nontrivial (Subrepresentation (τ.quotient M hM)) := by
      refine ⟨⟨⊥, ⊤, ?_⟩⟩
      intro he
      obtain ⟨x, hx⟩ := exists_ne (0 : C ⧸ M)
      have : x ∈ (⊥ : Subrepresentation (τ.quotient M hM)) := he ▸ Submodule.mem_top
      exact hx this
    letI := hnt
    refine ⟨fun L => ?_⟩
    let D := L.toSubmodule.comap M.mkQ
    have hD : ∀ g : G, D ≤ D.comap (τ g) := by
      intro g x hx
      exact L.apply_mem_toSubmodule g hx
    have hMD : M ≤ D := by
      intro x hx
      change M.mkQ x ∈ L.toSubmodule
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M).mpr hx]
      exact L.toSubmodule.zero_mem
    by_cases hp : D = ⊤
    · right
      apply Subrepresentation.toSubmodule_injective
      apply (Submodule.comap_injective_of_surjective M.mkQ_surjective)
      change D = Submodule.comap M.mkQ ⊤
      simpa using hp
    · left
      have he : D = M := hmax D hD hMD hp
      apply Subrepresentation.toSubmodule_injective
      apply (Submodule.comap_injective_of_surjective M.mkQ_surjective)
      change D = Submodule.comap M.mkQ ⊥
      simpa using he
  exact ⟨M, hM, hproper, hmax, hn, hirr, M.mkQ_surjective⟩

theorem nonzero_representation_has_cyclic_quotient {G U : Type*} [Group G]
    [AddCommGroup U] [Module ℂ U] [Nontrivial U] (ρ : Representation ℂ G U) :
    ∃ u : U, u ≠ 0 ∧
      ∃ M : Submodule ℂ (cyclicSubmodule ρ u),
        ∃ hM : ∀ g : G, M ≤ M.comap (cyclicRepresentation ρ u g),
          M ≠ ⊤ ∧ Nontrivial ((cyclicSubmodule ρ u) ⧸ M) ∧
          Representation.IsIrreducible ((cyclicRepresentation ρ u).quotient M hM) ∧
          Function.Surjective (quotientMap (cyclicRepresentation ρ u) M hM) := by
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  obtain ⟨M, hM, hproper, _, hnonzero, hirr, hsurj⟩ :=
    exists_maximal_cyclic_quotient ρ u hu
  exact ⟨u, hu, M, hM, hproper, hnonzero, hirr, hsurj⟩

def inside {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A B : Submodule ℂ V) : Submodule ℂ A := B.comap A.subtype

theorem inside_stable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (A B : Submodule ℂ V)
    (hA : ∀ g : G, A ≤ A.comap (ρ g))
    (hB : ∀ g : G, B ≤ B.comap (ρ g)) :
    ∀ g : G, inside A B ≤ (inside A B).comap (ρ.subrepresentation A hA g) := by
  intro g x hx
  exact hB g hx

def subquotientRepresentation {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (A B : Submodule ℂ V) (hA : ∀ g : G, A ≤ A.comap (ρ g))
    (hB : ∀ g : G, B ≤ B.comap (ρ g)) : Representation ℂ G (A ⧸ inside A B) :=
  (ρ.subrepresentation A hA).quotient (inside A B) (inside_stable ρ A B hA hB)

def preimage {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A B : Submodule ℂ V) (C : Submodule ℂ (A ⧸ inside A B)) : Submodule ℂ A :=
  C.comap (inside A B).mkQ

theorem preimage_stable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (A B : Submodule ℂ V)
    (hA : ∀ g : G, A ≤ A.comap (ρ g)) (hB : ∀ g : G, B ≤ B.comap (ρ g))
    (C : Submodule ℂ (A ⧸ inside A B))
    (hC : ∀ g : G, C ≤ C.comap (subquotientRepresentation ρ A B hA hB g)) :
    ∀ g : G, preimage A B C ≤ (preimage A B C).comap (ρ.subrepresentation A hA g) := by
  intro g x hx
  exact hC g hx

def preimageRepresentation {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (A B : Submodule ℂ V) (hA : ∀ g : G, A ≤ A.comap (ρ g))
    (hB : ∀ g : G, B ≤ B.comap (ρ g))
    (C : Submodule ℂ (A ⧸ inside A B))
    (hC : ∀ g : G, C ≤ C.comap (subquotientRepresentation ρ A B hA hB g)) :
    Representation ℂ G (preimage A B C) :=
  (ρ.subrepresentation A hA).subrepresentation (preimage A B C)
    (preimage_stable ρ A B hA hB C hC)

def preimageMap {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (A B : Submodule ℂ V) (hA : ∀ g : G, A ≤ A.comap (ρ g))
    (hB : ∀ g : G, B ≤ B.comap (ρ g))
    (C : Submodule ℂ (A ⧸ inside A B))
    (hC : ∀ g : G, C ≤ C.comap (subquotientRepresentation ρ A B hA hB g)) :
    Representation.IntertwiningMap (preimageRepresentation ρ A B hA hB C hC)
      ((subquotientRepresentation ρ A B hA hB).subrepresentation C hC) where
  toLinearMap :=
    { toFun := fun d => ⟨(inside A B).mkQ d.val, d.property⟩
      map_add' := by intros; apply Subtype.ext; exact map_add _ _ _
      map_smul' := by intros; apply Subtype.ext; exact map_smul _ _ _ }
  isIntertwining' _ := rfl

abbrev ordinaryJacquet {K G U : Type*} [Field K] [Group G]
    [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ G U)
    (n : Multiplicative K →* G) := Representation.Coinvariants (ρ.comp n)

open scoped Topology
private theorem orbit_locallyConstant {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) {v : V} (hv : SmoothVector ρ v) :
    IsLocallyConstant (fun g : G => ρ g v) := by
  obtain ⟨J, hJ⟩ := hv
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro g
  refine ⟨{h : G | g⁻¹ * h ∈ J}, J.isOpen.preimage (continuous_const.mul continuous_id), ?_, ?_⟩
  · simpa using J.one_mem
  · intro h hh
    have he := hJ (g⁻¹ * h) hh
    have := congrArg (ρ g) he
    simpa [← Module.End.mul_apply, ← map_mul] using this
private theorem fixed_surjective {G V W : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (hρ : SmoothRepresentation ρ) (q : Representation.IntertwiningMap ρ σ)
    (hq : Function.Surjective q) (J : CompactOpenLevel G)
    (w : fixedSubmodule σ J.toOpenSubgroup.toSubgroup) :
    ∃ v : fixedSubmodule ρ J.toOpenSubgroup.toSubgroup, q v = w := by
  classical
  obtain ⟨v, hv⟩ := hq w
  letI : CompactSpace J.toOpenSubgroup := isCompact_iff_compactSpace.mp J.isCompact
  have hfin : (Set.range fun g : J.toOpenSubgroup => ρ (g : G) v).Finite :=
    ((orbit_locallyConstant ρ (hρ v)).comp_continuous continuous_subtype_val).range_finite
  let S := hfin.toFinset
  have hS : ∀ x, x ∈ S ↔ ∃ g : J.toOpenSubgroup, ρ (g : G) v = x := by
    intro x
    exact hfin.mem_toFinset
  have ha : ∀ (g : J.toOpenSubgroup) x, x ∈ S → ρ (g : G) x ∈ S := by
    intro g x hx
    obtain ⟨h, rfl⟩ := (hS x).mp hx
    apply (hS _).mpr
    exact ⟨g * h, by simp [← Module.End.mul_apply, ← map_mul]⟩
  have hi : ∀ g : G, Function.Injective (ρ g) := by
    intro g x y he
    have := congrArg (ρ g⁻¹) he
    simpa [← Module.End.mul_apply, ← map_mul] using this
  have hs : ∀ g : J.toOpenSubgroup, ρ (g : G) (∑ x ∈ S, x) = ∑ x ∈ S, x := by
    intro g
    rw [map_sum]
    apply Finset.sum_bij (fun x _ => ρ (g : G) x)
    · exact ha g
    · intro x hx y hy he
      exact hi g he
    · intro y hy
      refine ⟨ρ ((g⁻¹ : J.toOpenSubgroup) : G) y, ha g⁻¹ y hy, ?_⟩
      simp [← Module.End.mul_apply, ← map_mul]
    · intros; rfl
  have hne : S.Nonempty := ⟨v, (hS v).mpr ⟨1, by simp⟩⟩
  have hc : (S.card : ℂ) ≠ 0 := by exact_mod_cast hne.card_ne_zero
  refine ⟨⟨(S.card : ℂ)⁻¹ • ∑ x ∈ S, x, ?_⟩, ?_⟩
  · intro g
    simp [hs g]
  · change q ((S.card : ℂ)⁻¹ • ∑ x ∈ S, x) = w.val
    have hqx : ∀ x ∈ S, q x = w.val := by
      intro x hx
      obtain ⟨g, rfl⟩ := (hS x).mp hx
      rw [q.isIntertwining, hv]
      exact w.property g
    simp only [map_smul, map_sum, Finset.sum_congr rfl hqx, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]
private theorem admissible_sub {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (ha : Admissible ρ)
    (A : Submodule ℂ V) (hA : ∀ g, A ≤ A.comap (ρ g)) :
    Admissible (ρ.subrepresentation A hA) := by
  intro J
  let f : fixedSubmodule (ρ.subrepresentation A hA) J.toOpenSubgroup.toSubgroup →ₗ[ℂ]
      fixedSubmodule ρ J.toOpenSubgroup.toSubgroup :=
    (A.subtype.comp (fixedSubmodule (ρ.subrepresentation A hA) J.toOpenSubgroup.toSubgroup).subtype).codRestrict _
      (fun x => fun g => congrArg Subtype.val (x.property g))
  letI := ha J
  apply Module.Finite.of_injective f
  intro x y he
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : fixedSubmodule ρ J.toOpenSubgroup.toSubgroup => z.val) he
private theorem admissible_quot {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hs : SmoothRepresentation ρ) (ha : Admissible ρ)
    (M : Submodule ℂ V) (hM : ∀ g, M ≤ M.comap (ρ g)) :
    Admissible (ρ.quotient M hM) := by
  intro J
  let q := quotientMap ρ M hM
  let f : fixedSubmodule ρ J.toOpenSubgroup.toSubgroup →ₗ[ℂ]
      fixedSubmodule (ρ.quotient M hM) J.toOpenSubgroup.toSubgroup :=
    (q.toLinearMap.comp (fixedSubmodule ρ J.toOpenSubgroup.toSubgroup).subtype).codRestrict _
      (fun x => fun g => by
        change (ρ.quotient M hM) g (q x.val) = q x.val
        rw [← q.isIntertwining]
        exact congrArg q (x.property g))
  letI := ha J
  apply Module.Finite.of_surjective f
  intro w
  obtain ⟨v, hv⟩ := fixed_surjective ρ _ hs q M.mkQ_surjective J w
  exact ⟨v, Subtype.ext hv⟩
private theorem root_smooth {K G V : Type*} [Field K] [TopologicalSpace K]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hs : SmoothRepresentation ρ)
    (n : Multiplicative K →* G) (hn : Continuous n) : KPCoinvariants.IsSmooth (ρ.comp n) := by
  intro v
  exact ((orbit_locallyConstant ρ (hs v)).isOpen_fiber v).preimage (hn.comp continuous_ofAdd)

private theorem twisted_one {K V : Type*} [Field K] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Multiplicative K) V) :
    KPCoinvariants.twistedRepresentation ρ 1 = ρ := by
  ext g v
  simp [KPCoinvariants.twistedRepresentation]
private theorem jacquet_sub_zero {K G V : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (n : Multiplicative K →* G) (hn : Continuous n)
    (ρ : Representation ℂ G V) (hs : SmoothRepresentation ρ)
    (A : Submodule ℂ V) (hA : ∀ g, A ≤ A.comap (ρ g))
    (hz : Subsingleton (ordinaryJacquet ρ n)) :
    Subsingleton (ordinaryJacquet (ρ.subrepresentation A hA) n) := by
  let τ := ρ.subrepresentation A hA
  let σ := ρ.quotient A hA
  let i : Representation.IntertwiningMap (τ.comp n) (ρ.comp n) :=
    { toLinearMap := A.subtype, isIntertwining' _ := rfl }
  let p : Representation.IntertwiningMap (ρ.comp n) (σ.comp n) :=
    { toLinearMap := A.mkQ, isIntertwining' _ := rfl }
  have he : LinearMap.range i.toLinearMap = LinearMap.ker p.toLinearMap := by
    change A.subtype.range = A.mkQ.ker
    simp
  have hst := root_smooth τ (smoothRepresentation_subrepresentation ρ hs A hA) n hn
  have hsr := root_smooth ρ hs n hn
  have hss := root_smooth σ (smoothRepresentation_quotient ρ hs A hA) n hn
  have hi := (KPCoinvariants.exact (τ.comp n) (ρ.comp n) (σ.comp n)
    hst hsr hss 1 (by fun_prop) (IsLocallyConstant.of_constant _ (by intros; rfl))
    i p Subtype.val_injective A.mkQ_surjective he).1
  have hz' : Subsingleton (KPCoinvariants.Coinvariants (ρ.comp n) 1) := by
    simpa only [KPCoinvariants.Coinvariants, twisted_one] using hz
  have hz'' : Subsingleton (KPCoinvariants.Coinvariants (τ.comp n) 1) := by
    letI := hz'
    exact Function.Injective.subsingleton hi
  simpa only [KPCoinvariants.Coinvariants, twisted_one] using hz''
private theorem jacquet_quot_zero {K G V : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module ℂ V] (n : Multiplicative K →* G)
    (ρ : Representation ℂ G V) (A : Submodule ℂ V) (hA : ∀ g, A ≤ A.comap (ρ g))
    (hz : Subsingleton (ordinaryJacquet ρ n)) :
    Subsingleton (ordinaryJacquet (ρ.quotient A hA) n) := by
  let q : Representation.IntertwiningMap (ρ.comp n) ((ρ.quotient A hA).comp n) :=
    { toLinearMap := A.mkQ, isIntertwining' _ := rfl }
  let f := Representation.Coinvariants.map _ _ q
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨y, rfl⟩ := Representation.Coinvariants.mk_surjective ((ρ.quotient A hA).comp n) x
    obtain ⟨z, rfl⟩ := A.mkQ_surjective y
    exact ⟨Representation.Coinvariants.mk (ρ.comp n) z, Representation.Coinvariants.map_mk q z⟩
  letI := hz
  exact hf.subsingleton

theorem jacquet_zero_subquotient_cyclic_quotient
    {K G V : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    (n : Multiplicative K →* G) (hn : Continuous n)
    (ρ : Representation ℂ G V) (hsmooth : SmoothRepresentation ρ)
    (hadmissible : Admissible ρ) (A B : Submodule ℂ V)
    (hA : ∀ g : G, A ≤ A.comap (ρ g)) (hB : ∀ g : G, B ≤ B.comap (ρ g))
    (hBA : B ≤ A) (hne : B ≠ A)
    (hJacquet : Subsingleton (ordinaryJacquet (subquotientRepresentation ρ A B hA hB) n)) :
    let Q := subquotientRepresentation ρ A B hA hB
    ∃ u : A ⧸ inside A B, u ≠ 0 ∧
      ∃ M : Submodule ℂ (cyclicSubmodule Q u),
        ∃ hM : ∀ g : G, M ≤ M.comap (cyclicRepresentation Q u g),
          let C := cyclicSubmodule Q u
          let σ := (cyclicRepresentation Q u).quotient M hM
          SmoothRepresentation Q ∧ Admissible Q ∧
          SmoothRepresentation (cyclicRepresentation Q u) ∧
          Admissible (cyclicRepresentation Q u) ∧
          Subsingleton (ordinaryJacquet (cyclicRepresentation Q u) n) ∧
          Nontrivial (C ⧸ M) ∧ Representation.IsIrreducible σ ∧
          SmoothRepresentation σ ∧ Admissible σ ∧
          Subsingleton (ordinaryJacquet σ n) ∧
          Function.Surjective (quotientMap (cyclicRepresentation Q u) M hM) ∧
          SmoothRepresentation (preimageRepresentation ρ A B hA hB C
            (cyclicSubmodule_stable Q u)) ∧
          Function.Surjective (preimageMap ρ A B hA hB C (cyclicSubmodule_stable Q u)) ∧
          Function.Surjective ((quotientMap (cyclicRepresentation Q u) M hM).comp
            (preimageMap ρ A B hA hB C (cyclicSubmodule_stable Q u))) := by
  classical
  dsimp only
  let Q := subquotientRepresentation ρ A B hA hB
  have hQA : SmoothRepresentation (ρ.subrepresentation A hA) :=
    smoothRepresentation_subrepresentation ρ hsmooth A hA
  have hQs : SmoothRepresentation Q :=
    smoothRepresentation_quotient _ hQA (inside A B) (inside_stable ρ A B hA hB)
  have hQa : Admissible Q :=
    admissible_quot _ hQA (admissible_sub ρ hadmissible A hA)
      (inside A B) (inside_stable ρ A B hA hB)
  have hproper : inside A B ≠ ⊤ := by
    intro he
    apply hne
    apply le_antisymm hBA
    intro x hx
    have hm : (⟨x, hx⟩ : A) ∈ inside A B := he ▸ Submodule.mem_top
    exact hm
  letI : Nontrivial (A ⧸ inside A B) := Submodule.Quotient.nontrivial_iff.mpr hproper
  obtain ⟨u, hu, M, hM, _, hnon, hirr, hsurj⟩ := nonzero_representation_has_cyclic_quotient Q
  let C := cyclicSubmodule Q u
  let τ := cyclicRepresentation Q u
  have hCs : SmoothRepresentation τ :=
    smoothRepresentation_subrepresentation Q hQs C (cyclicSubmodule_stable Q u)
  have hCa : Admissible τ := admissible_sub Q hQa C (cyclicSubmodule_stable Q u)
  have hCj : Subsingleton (ordinaryJacquet τ n) :=
    jacquet_sub_zero n hn Q hQs C (cyclicSubmodule_stable Q u) hJacquet
  have hSs : SmoothRepresentation (τ.quotient M hM) :=
    smoothRepresentation_quotient τ hCs M hM
  have hSa : Admissible (τ.quotient M hM) := admissible_quot τ hCs hCa M hM
  have hSj : Subsingleton (ordinaryJacquet (τ.quotient M hM) n) :=
    jacquet_quot_zero n τ M hM hCj
  have hDs : SmoothRepresentation (preimageRepresentation ρ A B hA hB C
      (cyclicSubmodule_stable Q u)) :=
    smoothRepresentation_subrepresentation _ hQA _
      (preimage_stable ρ A B hA hB C (cyclicSubmodule_stable Q u))
  have hps : Function.Surjective (preimageMap ρ A B hA hB C (cyclicSubmodule_stable Q u)) := by
    intro c
    obtain ⟨a, ha⟩ := (inside A B).mkQ_surjective c.val
    refine ⟨⟨a, ?_⟩, ?_⟩
    · change (inside A B).mkQ a ∈ C
      rw [ha]
      exact c.property
    · exact Subtype.ext ha
  exact ⟨u, hu, M, hM, hQs, hQa, hCs, hCa, hCj, hnon, hirr,
    hSs, hSa, hSj, hsurj, hDs, hps, hsurj.comp hps⟩

end DedekindZetaZeroFree.KPCyclicQuotient

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.CuspidalSubquotientExclusion
section









noncomputable section

namespace DedekindZetaZeroFree.KPLocalPrincipalSeriesCuspidalExclusion

open scoped NumberField NNReal
open NumberField IsDedekindDomain Topology
open KPLocalSmoothRepresentation KPLocalInducedSmoothDual
open KPLocalStoneVonNeumann KPLocalInductionJacquetReciprocity

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (w : HeightOneSpectrum (RingOfIntegers F)) (m : ℕ)
  (hm : KPLocalChartTopology.MatrixChartDepth F w m)

def dualInducedAction {E : Type*} [AddCommGroup E] [Module ℂ E]
    (τ : Representation ℂ (Torus F ζ hζ w) E) :
    letI := finiteCoverTopology F ζ hζ w m
    letI : AddCommGroup (PrincipalSeries F ζ hζ w m (borelRetraction F ζ hζ w) τ) :=
      (PrincipalSeries F ζ hζ w m (borelRetraction F ζ hζ w) τ).addCommGroup
    Representation ℂ (FiniteCover F ζ hζ w)
      (SmoothDual (inducedAction F ζ hζ w m hm τ)) := by
  letI := finiteCoverTopology F ζ hζ w m
  letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
  letI : AddCommGroup (PrincipalSeries F ζ hζ w m (borelRetraction F ζ hζ w) τ) :=
    (PrincipalSeries F ζ hζ w m (borelRetraction F ζ hζ w) τ).addCommGroup
  exact smoothDualRepresentation (inducedAction F ζ hζ w m hm τ)

def JacquetDetectsSubquotients {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (FiniteCover F ζ hζ w) V) : Prop :=
  ∀ (A B : Submodule ℂ V)
    (hA : ∀ g, A ≤ A.comap (ρ g)) (hB : ∀ g, B ≤ B.comap (ρ g)),
    B ≤ A →
    Subsingleton (OrdinaryCoinvariants F ζ hζ w
      (KPCyclicQuotient.subquotientRepresentation ρ A B hA hB)) → A = B

include hm in
theorem actual_cover_compact_open_basis :
    letI := finiteCoverTopology F ζ hζ w m
    ∀ N ∈ nhds (1 : FiniteCover F ζ hζ w),
      ∃ J : CompactOpenLevel (FiniteCover F ζ hζ w), (J.toOpenSubgroup : Set _) ⊆ N := by
  letI := KPLocalChartTopology.translatedTopology F ζ hζ w m
  letI := (KPLocalChartTopology.finite_topological_group F ζ hζ w m hm).2.2
  letI : NonarchimedeanGroup (KPLocalCube.LocalGL2 F w) :=
    { is_nonarchimedean := fun U hU => by
        obtain ⟨r, hr, hsub⟩ := (KPLocalCube.Gamma_nhds_basis F w m hm.1).mem_iff.mp hU
        exact ⟨⟨KPLocalCube.Gamma F w r, (KPLocalCube.Gamma_compact_open F w r (hm.1.trans hr)).2⟩, hsub⟩ }
  letI : NonarchimedeanGroup (KPLocalCube.Gamma F w m) :=
    { is_nonarchimedean := fun U hU => by
        obtain ⟨V, hV, hsub⟩ := (mem_nhds_subtype _ _ _).mp hU
        obtain ⟨J, hJ⟩ := NonarchimedeanGroup.is_nonarchimedean V hV
        refine ⟨⟨J.toSubgroup.comap (KPLocalCube.Gamma F w m).subtype,
          J.isOpen.preimage continuous_subtype_val⟩, ?_⟩
        exact fun x hx => hsub (hJ hx) }
  letI : CompactSpace (KPLocalCube.Gamma F w m) :=
    isCompact_iff_compactSpace.mp (KPLocalCube.Gamma_compact_open F w m hm.1).1
  obtain ⟨s, hs, hi, hp⟩ := KPDeepRawSplitting.raw_section_splitting F ζ hζ w m
    (fun g hg h hh => KPDeepRawSplitting.sigmaTwo_eq_one_on_Gamma F ζ hζ w m hm.2 g h hg hh)
  have he : IsOpenEmbedding s := by
    have he := KPLocalChartTopology.translatedChart_isOpenEmbedding F ζ hζ w m hm 1
    have hse : (s : _ → _) = KPLocalChartTopology.translatedChart F ζ hζ w m 1 := by
      funext x; simp [hs, KPLocalChartTopology.translatedChart]
    rwa [← hse] at he
  let q := KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr w)
  letI := finiteCoverTopology F ζ hζ w m
  have hq : Continuous q := QuotientGroup.continuous_mk
  have hqo : IsOpenMap q := QuotientGroup.isOpenMap_coe
  intro N hN
  have hn : (q.comp s) ⁻¹' N ∈ nhds 1 := by
    have h := (hq.comp he.continuous).tendsto 1
    simpa only [Filter.mem_map, MonoidHom.coe_comp, Function.comp_apply, map_one] using h (by simpa only [Function.comp_apply, map_one] using hN)
  obtain ⟨U, hU⟩ := NonarchimedeanGroup.is_nonarchimedean _ hn
  let J : OpenSubgroup (FiniteCover F ζ hζ w) :=
    { Subgroup.map (q.comp s) U.toSubgroup with
      isOpen' := by
        change IsOpen ((q.comp s) '' (U : Set _))
        rw [MonoidHom.coe_comp, Set.image_comp]
        exact hqo _ (he.isOpenMap _ U.isOpen) }
  refine ⟨⟨J, ?_⟩, ?_⟩
  · exact (IsClosed.isCompact U.isClosed).image (hq.comp he.continuous)
  · exact Set.image_subset_iff.mpr hU

end DedekindZetaZeroFree.KPLocalPrincipalSeriesCuspidalExclusion

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.ExceptionalPlusSubmoduleMonotonicity
section









open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.ImagesIrreducibilitySteps.PlusLengthSteps
open KPLocalPrincipalSeries KPLocalStoneVonNeumann KPLocalJacquetImage
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

section Maps
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
variable {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
variable {T : LocalHeisenbergData H D}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def subrepresentationInclusion {ρ : Representation ℂ G V}
    (N : Subrepresentation ρ) : N.toRepresentation.IntertwiningMap ρ where
  toLinearMap := N.toSubmodule.subtype
  isIntertwining' g := by rfl

def jacquetSubmoduleImage (A : LocalBorelData (K := K) (G := G) T)
    (ρ : Representation ℂ G V) :
    Submodule (MonoidAlgebra ℂ G) ρ.asModule →
      Submodule (MonoidAlgebra ℂ H) (jacquetRepresentation A ρ).asModule :=
  fun N => (jacquetMap A (subrepresentationInclusion
    (Subrepresentation.subrepresentationSubmoduleOrderIso.symm N))).range.asSubmodule

end Maps

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))
variable (S : RawFiniteInducingData F ζ hζ q)

 def rawSectionEquiv (P : Polarization S.heisenberg) :
    (IPlus S.borel P).Equiv
      (smoothIndRepresentation S.borel.B (inducingAction S.borel P .plus 0) 1) := by
  let fwd : sectionSpace S.borel P .plus 0 →ₗ[ℂ]
      SmoothInd S.borel.B (inducingAction S.borel P .plus 0) 1 :=
    { toFun := fun f => ⟨⟨f.val, by
        intro b g
        simpa [normalizedSectionRepresentation_apply] using f.property.1 b g⟩, by
        rw [SmoothInd, mem_smoothSubmodule]
        obtain ⟨J, hJ⟩ := f.property.2
        exact ⟨J, fun j hj => Subtype.ext (hJ j hj)⟩⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let rev : SmoothInd S.borel.B (inducingAction S.borel P .plus 0) 1 →ₗ[ℂ]
      sectionSpace S.borel P .plus 0 :=
    { toFun := fun f => ⟨f.val.val, by
        constructor
        · intro b g
          simpa [normalizedSectionRepresentation_apply] using f.val.property b g
        · obtain ⟨J, hJ⟩ := (mem_smoothSubmodule _ _).mp f.property
          exact ⟨J, fun j hj => congrArg Subtype.val (hJ j hj)⟩⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact Representation.Equiv.mk
    { toLinearMap := fwd
      invFun := rev
      left_inv := by intro f; rfl
      right_inv := by intro f; rfl }
    (by intro g; ext f x; rfl)
private theorem rawAdmissible (P : Polarization S.heisenberg) : by
    letI : AddCommGroup (sectionSpace S.borel P .plus 0) := inferInstance
    exact Admissible (IPlus S.borel P) := by
  let m := KPAdelicCoverRestrictedProduct.depth F ζ hζ q
  have hm := KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q
  let ht := KPPGLLocalCover.finite_topological_cover F ζ hζ q m hm
  letI := ht.1
  letI : Module.Finite ℂ (InducedModule P) := tau_moduleFinite S.heisenberg P
  have hc : Continuous (KPLocalSmoothRepresentation.projection F ζ hζ q) :=
    (by
      letI := KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr q)
      apply (QuotientGroup.isQuotientMap_mk
        (KPPGLLocalCover.scalarSubgroup F (Sum.inr q))).continuous_iff.mpr
      exact QuotientGroup.continuous_mk : Continuous (KPLocalSmoothRepresentation.ordinaryPGLMap F q)).comp ht.2.2.2.1.continuous
  have ho : IsOpenMap (KPLocalSmoothRepresentation.projection F ζ hζ q) :=
    (by
      letI := KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr q)
      apply IsOpenMap.of_comp
        (QuotientGroup.continuous_mk (N := KPPGLLocalCover.scalarSubgroup F (Sum.inr q)))
        (QuotientGroup.mk'_surjective _)
      exact QuotientGroup.isOpenMap_coe : IsOpenMap (KPLocalSmoothRepresentation.ordinaryPGLMap F q)).comp ht.2.2.2.1.isOpenMap
  have hs : Function.Surjective (KPLocalSmoothRepresentation.projection F ζ hζ q) := by
    intro g
    obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
    obtain ⟨b, hb⟩ := KPPGLLocalCover.projection_surjective F ζ hζ (Sum.inr q)
      (KPPGLLocalCover.baseQuotient F (Sum.inr q) A)
    exact ⟨b, congrArg (KPLocalSmoothRepresentation.ordinaryPGLMap F q) hb⟩
  have ha := smoothInd_admissible_of_compact_quotient S.borel.B
    (inducingAction S.borel P .plus 0) 1
    (by rw [S.borel_eq]; exact KPRankOneInduction.coveredBorel_closed F q _ hc)
    (by rw [S.borel_eq]; exact KPRankOneInduction.coveredFlag_compact F q _ hc ho hs)
  letI : AddCommGroup (sectionSpace S.borel P .plus 0) := inferInstance
  letI : AddCommGroup (EqSections S.borel.B (inducingAction S.borel P .plus 0) 1) :=
    (EqSections S.borel.B (inducingAction S.borel P .plus 0) 1).addCommGroup
  letI : AddCommGroup (SmoothInd S.borel.B (inducingAction S.borel P .plus 0) 1) :=
    (SmoothInd S.borel.B (inducingAction S.borel P .plus 0) 1).addCommGroup
  let e := rawSectionEquiv F ζ hζ q S P
  intro J
  let f : fixedSubmodule (IPlus S.borel P) J.toOpenSubgroup.toSubgroup →ₗ[ℂ]
      fixedSubmodule (smoothIndRepresentation S.borel.B (inducingAction S.borel P .plus 0) 1)
        J.toOpenSubgroup.toSubgroup :=
    (e.toLinearMap.comp (fixedSubmodule (IPlus S.borel P) J.toOpenSubgroup.toSubgroup).subtype).codRestrict _
      (fun x => fun g => by
        exact (Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g.val x.val).symm.trans
          (congrArg e (x.property g)))
  letI := ha J
  apply Module.Finite.of_injective f
  intro x y hxy
  apply Subtype.ext
  exact e.injective (congrArg Subtype.val hxy)
private theorem rawRoot_eq (P : Polarization S.heisenberg) :
    KPLocalJacquetImage.root S.borel = KPLocalSmoothRepresentation.upperRoot F ζ hζ q := by
  ext x
  exact (S.openCell P).upper_eq x

private theorem rawMap_zero {V : Type} [AddCommGroup V] [Module ℂ V]
    (P : Polarization S.heisenberg)
    (σ : Representation ℂ (ActualCover F ζ hζ q) V)
    [Subsingleton (KPLocalSmoothRepresentation.OrdinaryCoinvariants F ζ hζ q σ)]
    (f : σ.IntertwiningMap (IPlus S.borel P)) : f = 0 := by
  let ev : V →ₗ[ℂ] InducedModule P :=
    { toFun := fun v => (f v).val 1
      map_add' := by intros; simp only [map_add]; rfl
      map_smul' := by intros; simp only [map_smul]; rfl }
  have hk : jacquetRelations S.borel σ ≤ LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x, v⟩, rfl⟩
    change ev (σ (KPLocalJacquetImage.root S.borel x) v - v) = 0
    rw [map_sub]
    change (f (σ (KPLocalJacquetImage.root S.borel x) v)).val 1 - (f v).val 1 = 0
    rw [f.isIntertwining]
    change (f v).val (1 * KPLocalJacquetImage.root S.borel x) - (f v).val 1 = 0
    rw [one_mul]
    have hc := (f v).property.1 (S.borel.upperRoot x) 1
    simp only [mul_one] at hc
    change (f v).val (S.borel.upperRoot x : ActualCover F ζ hζ q) - (f v).val 1 = 0
    rw [hc, upperRoot_trivial, sub_self]
  have hz : Subsingleton (Jacquet S.borel σ) := by
    simpa only [Jacquet, rawRoot_eq F ζ hζ q S P,
      KPLocalSmoothRepresentation.OrdinaryCoinvariants, rootCoinvariants_trivial] using
      (inferInstance : Subsingleton (KPLocalSmoothRepresentation.OrdinaryCoinvariants F ζ hζ q σ))
  let evq := (jacquetRelations S.borel σ).liftQ ev hk
  have he : ∀ v, ev v = 0 := by
    intro v
    have h : (jacquetRelations S.borel σ).mkQ v = 0 := @Subsingleton.elim _ hz _ _
    have hh := congrArg evq h
    change ev v = evq 0 at hh
    simpa using hh
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  funext g
  have h := he (σ g v)
  change (f (σ g v)).val 1 = 0 at h
  rw [f.isIntertwining] at h
  change (f v).val (1 * g) = 0 at h
  change (f v).val g = 0
  simpa only [one_mul] using h

private theorem rawDetection (P : Polarization S.heisenberg) : by
    letI : AddCommGroup (sectionSpace S.borel P .plus 0) := inferInstance
    exact KPLocalPrincipalSeriesCuspidalExclusion.JacquetDetectsSubquotients F ζ hζ q
      (IPlus S.borel P) := by
  letI : AddCommGroup (sectionSpace S.borel P .plus 0) := inferInstance
  let m := KPAdelicCoverRestrictedProduct.depth F ζ hζ q
  have hm := KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q
  letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ q m hm).1
  let hs := principalSeries_smooth S.borel P .plus 0
  let ha := rawAdmissible F ζ hζ q S P
  let hb := KPLocalPrincipalSeriesCuspidalExclusion.actual_cover_compact_open_basis F ζ hζ q m hm
  intro A B hA hB hBA hJ
  by_contra hne
  have hJ' : Subsingleton (KPCyclicQuotient.ordinaryJacquet
      (KPCyclicQuotient.subquotientRepresentation (IPlus S.borel P) A B hA hB)
      (KPLocalSmoothRepresentation.upperRoot F ζ hζ q)) := by
    simpa only [KPLocalSmoothRepresentation.OrdinaryCoinvariants, rootCoinvariants_trivial] using hJ
  obtain ⟨u, hu, M, hM, hQs, hQa, hCs, hCa, hCj, hnS, hiS, hsS, haS, hjS,
      hqS, hsD, hp, hsurj⟩ := KPCyclicQuotient.jacquet_zero_subquotient_cyclic_quotient
    (KPLocalSmoothRepresentation.upperRoot F ζ hζ q)
    (KPLocalSmoothRepresentation.continuousUpperRoot F ζ hζ q m hm).continuous
    (IPlus S.borel P) hs ha A B hA hB hBA (Ne.symm hne) hJ'
  let Q := KPCyclicQuotient.subquotientRepresentation (IPlus S.borel P) A B hA hB
  let C := KPCyclicQuotient.cyclicSubmodule Q u
  let σ := (KPCyclicQuotient.cyclicRepresentation Q u).quotient M hM
  let δ := KPCyclicQuotient.preimageRepresentation (IPlus S.borel P) A B hA hB C
    (KPCyclicQuotient.cyclicSubmodule_stable Q u)
  let qmap := (KPCyclicQuotient.quotientMap (KPCyclicQuotient.cyclicRepresentation Q u) M hM).comp
    (KPCyclicQuotient.preimageMap (IPlus S.borel P) A B hA hB C (KPCyclicQuotient.cyclicSubmodule_stable Q u))
  letI := hnS
  letI := hiS
  have hj : Subsingleton (KPLocalSmoothRepresentation.OrdinaryCoinvariants F ζ hζ q σ) := by
    simpa only [KPLocalSmoothRepresentation.OrdinaryCoinvariants, rootCoinvariants_trivial] using hjS
  have hc : CuspidalProjectiveRetract.CompactSmoothCoefficients σ := by
    intro L hL v
    apply (KPRankOneJacquetZeroCompactCoefficients.coefficient_compact_support
      F ζ hζ q σ m hm hsS _ L hL v).2
    have hn : KPRankOneJacquetZeroCompactCoefficients.upperRoot F ζ hζ q =
        KPLocalSmoothRepresentation.upperRoot F ζ hζ q := by ext t; rfl
    simpa only [KPRankOneJacquetZeroCompactCoefficients.UpperJacquet, hn,
      KPLocalSmoothRepresentation.OrdinaryCoinvariants] using hj
  obtain ⟨s, hsplit⟩ := CuspidalProjectiveRetract.lift_equivariant_surjection
    hb σ hsS haS hc (X := KPCyclicQuotient.preimage A B C) (Y := C ⧸ M)
      δ σ hsD hsS qmap hsurj (Representation.IntertwiningMap.id σ)
  let j : δ.IntertwiningMap (IPlus S.borel P) :=
    { toLinearMap := A.subtype.comp (KPCyclicQuotient.preimage A B C).subtype
      isIntertwining' := fun g => by ext x; rfl }
  letI := hj
  have hz := rawMap_zero F ζ hζ q S P σ (j.comp s)
  have hs0 : ∀ x, s x = 0 := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun f : σ.IntertwiningMap (IPlus S.borel P) => f x) hz
  have hzero : ∀ x : C ⧸ M, x = 0 := by
    intro x
    have hx := congrArg (fun f : σ.IntertwiningMap σ => f x) hsplit
    change qmap (s x) = x at hx
    exact hx.symm.trans ((congrArg qmap (hs0 x)).trans qmap.map_zero)
  obtain ⟨x, hx⟩ := exists_ne (0 : C ⧸ M)
  exact hx (hzero x)

section Generic
variable {K G H D V W : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
  {T : LocalHeisenbergData H D} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
private theorem oneTwist {K U : Type*} [Field K] [AddCommGroup U] [Module ℂ U]
    (υ : Representation ℂ (Multiplicative K) U) : KPCoinvariants.twistedRepresentation υ 1 = υ := by
  ext g v
  simp [KPCoinvariants.twistedRepresentation]
private theorem rootSmooth {K G V : Type*} [Field K] [TopologicalSpace K]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hs : SmoothRepresentation ρ)
    (n : Multiplicative K →* G) (hn : Continuous n) : KPCoinvariants.IsSmooth (ρ.comp n) := by
  intro v
  have hl : IsLocallyConstant (fun g : G => ρ g v) := by
    obtain ⟨J, hJ⟩ := hs v
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro g
    refine ⟨{h : G | g⁻¹ * h ∈ J}, J.isOpen.preimage (continuous_const.mul continuous_id), ?_, ?_⟩
    · simpa using J.one_mem
    · intro h hh
      have he := hJ (g⁻¹ * h) hh
      have := congrArg (ρ g) he
      simpa [← Module.End.mul_apply, ← map_mul] using this
  exact (hl.isOpen_fiber v).preimage (hn.comp continuous_ofAdd)

private theorem raw_jacquet_inclusion_injective (A : LocalBorelData (K := K) (G := G) T)
    (ρ : Representation ℂ G V) (hρ : SmoothRepresentation ρ) (N : Subrepresentation ρ) :
    Function.Injective (jacquetMap A (subrepresentationInclusion N)) := by
  let τ := N.toRepresentation
  let σ := ρ.quotient N.toSubmodule (fun g => N.apply_mem_toSubmodule g)
  let n := KPLocalJacquetImage.root A
  have hn : Continuous n := continuous_subtype_val.comp A.upperRoot_continuous
  let i : Representation.IntertwiningMap (τ.comp n) (ρ.comp n) :=
    { toLinearMap := N.toSubmodule.subtype, isIntertwining' _ := rfl }
  let p : Representation.IntertwiningMap (ρ.comp n) (σ.comp n) :=
    { toLinearMap := N.toSubmodule.mkQ, isIntertwining' _ := rfl }
  change Function.Injective (Representation.Coinvariants.map (τ.comp n) (ρ.comp n) i)
  apply KPCoinvariants.TransversalAverages.coinvariants_map_injective_of_annihilating_averages
    (τ.comp n) (ρ.comp n) i Subtype.val_injective
  intro v hv
  have hv' : v ∈ Representation.Coinvariants.ker (KPCoinvariants.twistedRepresentation (ρ.comp n) 1) := by
    simpa only [oneTwist] using hv
  obtain ⟨J, L, R, hJo, hJc, hLo, hLc, hJL, hR, hRne, hψJ, hfix, hkill⟩ :=
    KPCoinvariants.killsRelation (ρ.comp n) (rootSmooth ρ hρ n hn) 1
      (by fun_prop) (IsLocallyConstant.of_constant _ (by intros; rfl)) v hv'
  refine ⟨R, hRne, ?_⟩
  simpa only [KPCoinvariants.psiAverage, MonoidHom.one_apply, Units.val_one, inv_one, one_smul] using hkill

private theorem jacquet_range_eq_map (A : LocalBorelData (K := K) (G := G) T)
    (ρ : Representation ℂ G V) (N : Subrepresentation ρ) :
    (jacquetMap A (subrepresentationInclusion N)).range.toSubmodule =
      N.toSubmodule.map (Representation.Coinvariants.mk (ρ.comp (KPLocalJacquetImage.root A))) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨v, rfl⟩ := Representation.Coinvariants.mk_surjective _ y
    exact ⟨v.val, v.property, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨Representation.Coinvariants.mk _ ⟨v, hv⟩, rfl⟩

private theorem image_mono (A : LocalBorelData (K := K) (G := G) T)
    (ρ : Representation ℂ G V) : Monotone (jacquetSubmoduleImage A ρ) := by
  intro N M hNM
  change (jacquetMap A (subrepresentationInclusion
    (Subrepresentation.subrepresentationSubmoduleOrderIso.symm N))).range.asSubmodule ≤ _
  intro x hx
  change x ∈ (jacquetMap A (subrepresentationInclusion
    (Subrepresentation.subrepresentationSubmoduleOrderIso.symm M))).range.toSubmodule
  change x ∈ (jacquetMap A (subrepresentationInclusion
    (Subrepresentation.subrepresentationSubmoduleOrderIso.symm N))).range.toSubmodule at hx
  rw [jacquet_range_eq_map] at hx ⊢
  apply Submodule.map_mono _ hx
  exact hNM
end Generic

theorem independent_plus_jacquet_strictMono (P : Polarization S.heisenberg) : by
    letI : AddCommGroup (sectionSpace S.borel P .plus 0) := inferInstance
    exact StrictMono (jacquetSubmoduleImage S.borel (IPlus S.borel P)) := by
  letI : AddCommGroup (sectionSpace S.borel P .plus 0) := inferInstance
  let ρ := IPlus S.borel P
  intro M N hMN
  apply lt_of_le_of_ne (image_mono S.borel ρ hMN.le)
  intro heq
  have comparable : ∀ (B A : Subrepresentation ρ), B ≤ A →
      (jacquetMap S.borel (subrepresentationInclusion B)).range.toSubmodule =
        (jacquetMap S.borel (subrepresentationInclusion A)).range.toSubmodule → B = A := by
    intro B A hBA him
    have hi := raw_jacquet_inclusion_injective S.borel ρ (principalSeries_smooth S.borel P .plus 0) A
    let hA : ∀ g, A.toSubmodule ≤ A.toSubmodule.comap (ρ g) := fun g => A.apply_mem_toSubmodule g
    let hB : ∀ g, B.toSubmodule ≤ B.toSubmodule.comap (ρ g) := fun g => B.apply_mem_toSubmodule g
    let Q := KPCyclicQuotient.subquotientRepresentation ρ A.toSubmodule B.toSubmodule hA hB
    let p : A.toRepresentation.IntertwiningMap Q :=
      { toLinearMap := (KPCyclicQuotient.inside A.toSubmodule B.toSubmodule).mkQ
        isIntertwining' _ := rfl }
    have hz : ∀ v : A.toSubmodule, Representation.Coinvariants.mk (Q.comp (KPLocalJacquetImage.root S.borel)) (p v) = 0 := by
      intro v
      have hv : Representation.Coinvariants.mk (ρ.comp (KPLocalJacquetImage.root S.borel)) v.val ∈
          (jacquetMap S.borel (subrepresentationInclusion A)).range.toSubmodule :=
        ⟨Representation.Coinvariants.mk _ v, rfl⟩
      have hvB : Representation.Coinvariants.mk (ρ.comp (KPLocalJacquetImage.root S.borel)) v.val ∈
          (jacquetMap S.borel (subrepresentationInclusion B)).range.toSubmodule := him.symm ▸ hv
      rw [jacquet_range_eq_map] at hvB
      obtain ⟨bval, hbmem, hbq⟩ := hvB
      let b : B.toSubmodule := ⟨bval, hbmem⟩
      let ba : A.toSubmodule := ⟨b.val, hBA b.property⟩
      have he : Representation.Coinvariants.mk (A.toRepresentation.comp (KPLocalJacquetImage.root S.borel)) ba =
          Representation.Coinvariants.mk (A.toRepresentation.comp (KPLocalJacquetImage.root S.borel)) v := by
        apply hi
        exact hbq
      have hp := congrArg (jacquetLinearMap S.borel p) he
      change Representation.Coinvariants.mk (Q.comp (KPLocalJacquetImage.root S.borel)) (p ba) =
        Representation.Coinvariants.mk (Q.comp (KPLocalJacquetImage.root S.borel)) (p v) at hp
      have hb : p ba = 0 := by
        exact (Submodule.Quotient.mk_eq_zero (KPCyclicQuotient.inside A.toSubmodule B.toSubmodule)).mpr b.property
      exact hp.symm.trans ((congrArg (Representation.Coinvariants.mk (Q.comp (KPLocalJacquetImage.root S.borel))) hb).trans (map_zero _))
    have hzero : Subsingleton (Jacquet S.borel Q) := by
      apply subsingleton_of_forall_eq 0
      intro x
      obtain ⟨v, hv⟩ := Representation.Coinvariants.mk_surjective (Q.comp (KPLocalJacquetImage.root S.borel)) x
      obtain ⟨a, ha⟩ := (KPCyclicQuotient.inside A.toSubmodule B.toSubmodule).mkQ_surjective v
      have he := congrArg (Representation.Coinvariants.mk (Q.comp (KPLocalJacquetImage.root S.borel))) ha
      exact hv.symm.trans (he.symm.trans (hz a))
    have hj : Subsingleton (KPLocalSmoothRepresentation.OrdinaryCoinvariants F ζ hζ q Q) := by
      simpa only [KPLocalSmoothRepresentation.OrdinaryCoinvariants, rootCoinvariants_trivial,
        Jacquet, rawRoot_eq F ζ hζ q S P] using hzero
    apply Subrepresentation.toSubmodule_injective
    exact (rawDetection F ζ hζ q S P A.toSubmodule B.toSubmodule hA hB hBA hj).symm
  let B := Subrepresentation.subrepresentationSubmoduleOrderIso.symm M
  let A := Subrepresentation.subrepresentationSubmoduleOrderIso.symm N
  have hBA : B ≤ A := Subrepresentation.subrepresentationSubmoduleOrderIso.symm.monotone hMN.le
  have him : (jacquetMap S.borel (subrepresentationInclusion B)).range.toSubmodule =
      (jacquetMap S.borel (subrepresentationInclusion A)).range.toSubmodule := by
    apply Submodule.ext
    intro x
    have hx := congrArg (fun U : Submodule (MonoidAlgebra ℂ (actualTorus F ζ hζ q))
      (jacquetRepresentation S.borel ρ).asModule => x ∈ U) heq
    exact Iff.of_eq hx
  have hAB := comparable B A hBA him
  apply hMN.ne
  exact Subrepresentation.subrepresentationSubmoduleOrderIso.symm.injective hAB

end
end DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.ImagesIrreducibilitySteps.PlusLengthSteps

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.ExceptionalMinusBruhatExactSequence
section






open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.ImagesIrreducibilitySteps.MinusLengthSteps
open KPLocalPrincipalSeries KPLocalStoneVonNeumann KPLocalJacquetImage
open KPJacquetExceptionalFactorSeparation
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
open KPLocalSmoothRepresentation
open PlusLengthSteps
open scoped NNReal

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))
variable (S : RawFiniteInducingData F ζ hζ q)

private theorem minus_smooth (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F q m) (P : Polarization S.heisenberg) :
    let ρ := weylConjugate P S.borel.weyl
    letI := finiteCoverTopology F ζ hζ q m
    SmoothRepresentation ρ := by
  have ht := KPPGLLocalCover.finiteTopology_independent F ζ hζ q m
    (KPAdelicCoverRestrictedProduct.depth F ζ hζ q) hm
    (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)
  change @SmoothRepresentation _ _ _
    (@instTopologicalSpaceSubtype _ _ (KPPGLLocalCover.finiteTopology F ζ hζ q m)) _ _ _
  rw [ht]
  exact (weyl_conjugate_properties S.heisenberg P S.borel.weyl
    S.borel.weylCenter S.borel.weylCenter_coe).2.1

private theorem minus_scalar_weight (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F q m) (h : Torus F ζ hζ q) :
    (Real.sqrt (KPJacquetOpenCell.d F ζ hζ q m hm h) : ℂ) =
      inducingScalar S.borel 0 (S.borel.torus h) := by
  simp only [inducingScalar, normPower, zero_mul, Complex.exp_zero, mul_one]
  rw [← raw_modulus_binding F ζ hζ q m hm S]
  change _ = (((KPRankOneInduction.halfModulus (deltaB F ζ hζ q)
    (KPLocalInductionJacquetReciprocity.torusToBorel F ζ hζ q m hm h) : ℝ≥0) : ℝ) : ℂ)
  rw [KPRankOneInduction.halfModulus_eq]
  rfl

private theorem minus_weyl_twice (h : Torus F ζ hζ q) :
    S.borel.weyl (KPJacquetOpenCell.alpha F ζ hζ q h) = h := by
  rw [← raw_alpha_binding F ζ hζ q S]
  apply Subtype.ext
  change _ * (_ * h.val * _) * _ = h.val
  have hw : (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹ =
      KPPGLLocalCover.W F ζ hζ (Sum.inr q) :=
    inv_eq_of_mul_eq_one_left (by simpa [pow_two] using KPPGLLocalCover.W_sq F ζ hζ (Sum.inr q))
  simp only [hw, ← mul_assoc]
  rw [show KPPGLLocalCover.W F ζ hζ (Sum.inr q) * KPPGLLocalCover.W F ζ hζ (Sum.inr q) = 1 by simpa [pow_two] using KPPGLLocalCover.W_sq F ζ hζ (Sum.inr q)]
  simp only [one_mul]
  rw [mul_assoc, show KPPGLLocalCover.W F ζ hζ (Sum.inr q) * KPPGLLocalCover.W F ζ hζ (Sum.inr q) = 1 by simpa [pow_two] using KPPGLLocalCover.W_sq F ζ hζ (Sum.inr q), mul_one]

set_option synthInstance.maxHeartbeats 100000 in
theorem independent_minus_jacquet_short_exact (P : Polarization S.heisenberg) : by
    letI : AddCommGroup (sectionSpace S.borel P .minus 0) := inferInstance
    exact ∃ (i : (factorPlus S.borel P).IntertwiningMap
        (jacquetRepresentation S.borel (IMinus S.borel P)))
      (p : (jacquetRepresentation S.borel (IMinus S.borel P)).IntertwiningMap
        (factorMinus S.borel P)),
      Function.Injective i ∧ Function.Surjective p ∧ Function.Exact i p := by
  letI : FiniteDimensional ℂ (InducedModule P) := tau_moduleFinite S.heisenberg P
  let eb := (Module.finBasis ℂ (InducedModule P)).equivFun
  letI : NormedAddCommGroup (InducedModule P) :=
    NormedAddCommGroup.induced _ _ eb eb.injective
  letI : NormedSpace ℂ (InducedModule P) := NormedSpace.induced ℂ _ _ eb
  let m := KPAdelicCoverRestrictedProduct.depth F ζ hζ q
  have hm : KPLocalChartTopology.MatrixChartDepth F q m :=
    KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q
  have hs := minus_smooth F ζ hζ q S m hm P
  let μ : Measure (LocalField F q) := Measure.addHaar
  obtain ⟨e⟩ := raw_principal_series_equiv_core F ζ hζ q m hm S P .minus
  let E := raw_jacquet_equiv F ζ hζ q S
    (V := sectionSpace S.borel P .minus 0)
    (W := KPLocalSmoothRepresentation.PrincipalSeries F ζ hζ q m
      (KPLocalInductionJacquetReciprocity.borelRetraction F ζ hζ q) (weylConjugate P S.borel.weyl))
    (ρ := IMinus S.borel P)
    (σ := KPLocalInductionJacquetReciprocity.inducedAction F ζ hζ q m hm (weylConjugate P S.borel.weyl)) e
  let O : (KPJacquetOrdinaryCell.openWeight F ζ hζ q m hm (weylConjugate P S.borel.weyl)).Equiv
      (factorPlus S.borel P) := by
    refine Representation.Equiv.mk (LinearEquiv.refl ℂ _) ?_
    intro h
    apply LinearMap.ext
    intro v
    change (Real.sqrt (KPJacquetOpenCell.d F ζ hζ q m hm h) : ℂ) •
      tau P (S.borel.weyl (KPJacquetOpenCell.alpha F ζ hζ q h)) v =
      inducingScalar S.borel 0 (S.borel.torus h) • tau P (S.borel.retract (S.borel.torus h)) v
    rw [minus_scalar_weight F ζ hζ q S m hm, minus_weyl_twice F ζ hζ q S,
      S.borel.retract_torus]
  let C : (KPJacquetOrdinaryCell.closedWeight F ζ hζ q m hm (weylConjugate P S.borel.weyl)).Equiv
      (factorMinus S.borel P) := by
    refine Representation.Equiv.mk (LinearEquiv.refl ℂ _) ?_
    intro h
    apply LinearMap.ext
    intro v
    change (Real.sqrt (KPJacquetOpenCell.d F ζ hζ q m hm h) : ℂ) •
      tau P (S.borel.weyl h) v = inducingScalar S.borel 0 (S.borel.torus h) •
        tau P (S.borel.weyl (S.borel.retract (S.borel.torus h))) v
    rw [minus_scalar_weight F ζ hζ q S m hm, S.borel.retract_torus]
  let i₀ : (KPJacquetOrdinaryCell.openWeight F ζ hζ q m hm (weylConjugate P S.borel.weyl)).IntertwiningMap
      (KPJacquetOrdinaryCell.torusAction F ζ hζ q m hm (weylConjugate P S.borel.weyl)) :=
    { toLinearMap := KPJacquetOrdinaryCell.openInjection F ζ hζ q m hm (weylConjugate P S.borel.weyl) hs μ
      isIntertwining' := by
        intro h
        apply LinearMap.ext
        intro v
        exact (KPJacquetOrdinaryCell.ordinary_cell_short_exact F ζ hζ q m hm (weylConjugate P S.borel.weyl) hs μ).2.2.2.1 h v }
  let p₀ : (KPJacquetOrdinaryCell.torusAction F ζ hζ q m hm (weylConjugate P S.borel.weyl)).IntertwiningMap
      (KPJacquetOrdinaryCell.closedWeight F ζ hζ q m hm (weylConjugate P S.borel.weyl)) :=
    { toLinearMap := KPJacquetOrdinaryCell.closedProjection F ζ hζ q m hm (weylConjugate P S.borel.weyl)
      isIntertwining' := by
        intro h
        apply LinearMap.ext
        intro v
        exact (KPJacquetOrdinaryCell.ordinary_cell_short_exact F ζ hζ q m hm (weylConjugate P S.borel.weyl) hs μ).2.2.2.2 h v }
  let i := E.symm.toIntertwiningMap.comp (i₀.comp O.symm.toIntertwiningMap)
  let p := C.toIntertwiningMap.comp (p₀.comp E.toIntertwiningMap)
  obtain ⟨hi, hex, hp, _, _⟩ :=
    KPJacquetOrdinaryCell.ordinary_cell_short_exact F ζ hζ q m hm (weylConjugate P S.borel.weyl) hs μ
  refine ⟨i, p, ?_, ?_, ?_⟩
  · exact E.symm.injective.comp (hi.comp O.symm.injective)
  · exact C.surjective.comp (hp.comp E.surjective)
  · intro x
    change C (p₀ (E x)) = 0 ↔ ∃ v, E.symm (i₀ (O.symm v)) = x
    constructor
    · intro hx
      have hx₀ : p₀ (E x) = 0 := C.injective (by simpa using hx)
      have hmem : E x ∈ LinearMap.range i₀.toLinearMap := by
        rw [hex]
        exact hx₀
      obtain ⟨v, hv⟩ := hmem
      refine ⟨O v, ?_⟩
      rw [O.symm_apply_apply]
      exact (congrArg E.symm hv).trans (E.symm_apply_apply x)
    · rintro ⟨v, rfl⟩
      have hmem : i₀ (O.symm v) ∈ LinearMap.ker p₀.toLinearMap := by
        rw [← hex]
        exact ⟨O.symm v, rfl⟩
      change p₀ (i₀ (O.symm v)) = 0 at hmem
      simp only [E.apply_symm_apply, hmem, map_zero]

end
end DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.ImagesIrreducibilitySteps.MinusLengthSteps

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.FiniteAbelian.CharacterEvaluationFibers
section






namespace DedekindZetaZeroFree.AbelianQuotient

theorem dualEvaluation_orderOf_pos
    {G : Type*} [CommGroup G] [Finite G] (g : G) :
    0 < orderOf g := by
  exact orderOf_pos g

theorem dualEvaluation_pow_orderOf
    {G : Type*} [CommGroup G] [Finite G] (g : G) (ρ : ComplexDual G) :
    (ρ g) ^ orderOf g = 1 := by
  rw [← map_pow, pow_orderOf_eq_one, map_one]

theorem dualEvaluationFibers
    {G : Type*} [CommGroup G] [Finite G] (g : G)
    (ζ : ℂˣ) (hζ : ζ ^ orderOf g = 1) :
    Nat.card {ρ : ComplexDual G // ρ g = ζ} = Nat.card G / orderOf g := by
  classical
  let H := Subgroup.zpowers g
  let x : H := ⟨g, Subgroup.mem_zpowers g⟩
  have hx : ∀ y : H, y ∈ Subgroup.zpowers x := by
    intro y
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp y.property
    exact Subgroup.mem_zpowers_iff.mpr ⟨n, Subtype.ext hn⟩
  have horder : orderOf ζ ∣ orderOf x := by
    rw [Subgroup.orderOf_mk]
    exact orderOf_dvd_iff_pow_eq_one.mpr hζ
  let φ : H →* ℂˣ := monoidHomOfForallMemZpowers hx horder
  have hφ : φ x = ζ := monoidHomOfForallMemZpowers_apply_gen hx horder
  obtain ⟨ρ₀, hρ₀⟩ := MonoidHom.domRestrict_surjective (M := ℂ) H φ
  have hvalue : ρ₀ g = ζ := by
    exact (DFunLike.congr_fun hρ₀ x).trans hφ
  let ev : ComplexDual G →* ℂˣ :=
    { toFun := fun ρ => ρ g
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hker : ev.ker = (MonoidHom.domRestrictHom H ℂˣ).ker := by
    ext ρ
    change ρ g = 1 ↔ ρ.domRestrict H = 1
    rw [MonoidHom.eq_iff_eq_on_generator hx]
    rfl
  have hfiber : Nat.card {ρ : ComplexDual G // ρ g = ζ} = Nat.card ev.ker := by
    rw [← hvalue]
    exact Nat.card_congr (ev.fiberEquivKer ρ₀)
  rw [hfiber, hker, CommGroup.card_domRestrictHom_ker (M := ℂ)]
  rw [H.card_eq_card_quotient_mul_card_subgroup, Nat.card_zpowers]
  exact (Nat.mul_div_cancel _ (dualEvaluation_orderOf_pos g)).symm

end DedekindZetaZeroFree.AbelianQuotient

end
