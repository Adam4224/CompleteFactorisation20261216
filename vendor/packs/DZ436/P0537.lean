-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0484
public import DZ436.P0499
public import DZ436.P0526
public import DZ436.P0468
public import DZ436.P0506
public import DZ436.P0352
public import DZ436.P0548
public import DZ436.P0507
public import DZ436.P0534
public import DZ436.P0535
public import DZ436.P0283
public import DZ436.P0244
public import DZ436.P0530
public import DZ436.P0386

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Analysis.OperatorTheory.Resolvents.IsolatedLaurentExpansion
section







namespace DedekindZetaZeroFree.KPIsolatedLaurent

noncomputable section

open Filter Topology

def poleLocation (β : ℝ) : ℝ := β⁻¹ - 1

def complementProjection
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H) (β : ℝ) : H →L[ℂ] H :=
  1 - KPIsolatedProjection.projection B β

def correctedPencil
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H) (β : ℝ) (z : ℂ) : H →L[ℂ] H :=
  KPResolventPencil.shiftedPencil B z + KPIsolatedProjection.projection B β

def holomorphicComplement
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H) (β : ℝ) (z : ℂ) : H →L[ℂ] H :=
  B * complementProjection B β * Ring.inverse (correctedPencil B β z) *
    complementProjection B β

private lemma pencil_decomposition
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H) (β : ℝ) (hβ : β ≠ 0) (z : ℂ)
    (hz : z ≠ (poleLocation β : ℂ))
    (hPP : KPIsolatedProjection.projection B β * KPIsolatedProjection.projection B β =
      KPIsolatedProjection.projection B β)
    (hBP : B * KPIsolatedProjection.projection B β =
      (β : ℂ) • KPIsolatedProjection.projection B β)
    (hPB : KPIsolatedProjection.projection B β * B =
      (β : ℂ) • KPIsolatedProjection.projection B β)
    (ht : IsUnit (correctedPencil B β z)) :
    IsUnit (KPResolventPencil.shiftedPencil B z) ∧
      KPResolventPencil.shiftedResolvent B z =
        ((poleLocation β : ℂ) - z)⁻¹ • KPIsolatedProjection.projection B β +
          holomorphicComplement B β z := by
  let P := KPIsolatedProjection.projection B β
  let Q := complementProjection B β
  let A := KPResolventPencil.shiftedPencil B z
  let T := correctedPencil B β z
  let V := Ring.inverse T
  let a : ℂ := 1 - (z + 1) * (β : ℂ)
  have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
  have haform : a = (β : ℂ) * ((poleLocation β : ℂ) - z) := by
    dsimp [a, poleLocation]
    push_cast
    field_simp
    <;> ring
  have ha : a ≠ 0 := by
    rw [haform]
    exact mul_ne_zero hβc (sub_ne_zero.mpr hz.symm)
  have hQQ : Q * Q = Q := by
    dsimp [Q, complementProjection]
    noncomm_ring [hPP]
  have hPQ : P * Q = 0 := by
    dsimp [P, Q, complementProjection]
    rw [mul_sub, mul_one, hPP, sub_self]
  have hQP : Q * P = 0 := by
    dsimp [P, Q, complementProjection]
    rw [sub_mul, one_mul, hPP, sub_self]
  have hAP : A * P = a • P := by
    dsimp [A, P, a, KPResolventPencil.shiftedPencil]
    rw [sub_mul, one_mul, smul_mul_assoc, hBP, smul_smul]
    first | module
  have hPA : P * A = a • P := by
    dsimp [A, P, a, KPResolventPencil.shiftedPencil]
    rw [mul_sub, mul_one, mul_smul_comm, hPB, smul_smul]
    first | module
  have hT : T = A + P := rfl
  have hTV : T * V = 1 := Ring.mul_inverse_cancel T ht
  have hVT : V * T = 1 := Ring.inverse_mul_cancel T ht
  have hTQ : T * Q = Q * T := by
    dsimp [Q, complementProjection]
    change T * (1 - P) = (1 - P) * T
    rw [mul_sub, sub_mul, mul_one, one_mul, hT, add_mul, mul_add, hAP, hPA]
  have hQV : Q * V = V * Q := by
    calc
      Q * V = (V * T) * Q * V := by rw [hVT, one_mul]
      _ = V * (T * Q) * V := by simp only [mul_assoc]
      _ = V * (Q * T) * V := by rw [hTQ]
      _ = V * Q := by rw [mul_assoc, mul_assoc, hTV, mul_one]
  have hAQ : A * Q = T * Q := by rw [hT, add_mul, hPQ, add_zero]
  have hQA : Q * A = Q * T := by rw [hT, mul_add, hQP, add_zero]
  have hAC : A * (Q * V * Q) = Q := by
    calc
      A * (Q * V * Q) = (A * Q) * V * Q := by simp only [mul_assoc]
      _ = (T * Q) * V * Q := by rw [hAQ]
      _ = (Q * T) * V * Q := by rw [hTQ]
      _ = Q * Q := by rw [mul_assoc Q T V, hTV, mul_one]
      _ = Q := hQQ
  have hCA : (Q * V * Q) * A = Q := by
    calc
      (Q * V * Q) * A = Q * V * (Q * A) := by simp only [mul_assoc]
      _ = Q * V * (Q * T) := by rw [hQA]
      _ = Q * V * (T * Q) := by rw [hTQ]
      _ = Q * Q := by rw [mul_assoc Q V (T * Q), ← mul_assoc V T Q, hVT, one_mul]
      _ = Q := hQQ
  let C := a⁻¹ • P + Q * V * Q
  have hAC' : A * C = 1 := by
    dsimp [C]
    rw [mul_add, mul_smul_comm, hAP, smul_smul, inv_mul_cancel₀ ha, one_smul, hAC]
    dsimp [P, Q, complementProjection]
    abel
  have hCA' : C * A = 1 := by
    dsimp [C]
    rw [add_mul, smul_mul_assoc, hPA, smul_smul, inv_mul_cancel₀ ha, one_smul, hCA]
    dsimp [P, Q, complementProjection]
    abel
  have hu : IsUnit A := isUnit_iff_exists.mpr ⟨C, hAC', hCA'⟩
  have hi : Ring.inverse A = C := by
    calc
      Ring.inverse A = Ring.inverse A * (A * C) := by rw [hAC', mul_one]
      _ = C := by rw [← mul_assoc, Ring.inverse_mul_cancel A hu, one_mul]
  have hs : a⁻¹ * (β : ℂ) = ((poleLocation β : ℂ) - z)⁻¹ := by
    rw [haform, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hβc, mul_one]
  refine ⟨hu, ?_⟩
  change B * Ring.inverse A = _
  rw [hi]
  dsimp [C]
  rw [mul_add, mul_smul_comm, hBP, smul_smul, hs]
  rfl

theorem exists_laurent_disk
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (β : ℝ) (hβ : β ≠ 0)
    (hiso : KPIsolatedProjection.IsIsolatedSpectralPoint B β) :
    ∃ r : ℝ, 0 < r ∧
      (∀ z : ℂ, ‖z - (poleLocation β : ℂ)‖ < r →
        IsUnit (correctedPencil B β z)) ∧
      AnalyticOnNhd ℂ (holomorphicComplement B β)
        (Metric.ball (poleLocation β : ℂ) r) ∧
      (∀ z : ℂ, 0 < ‖z - (poleLocation β : ℂ)‖ →
        ‖z - (poleLocation β : ℂ)‖ < r →
        IsUnit (KPResolventPencil.shiftedPencil B z) ∧
        KPResolventPencil.shiftedResolvent B z =
          ((poleLocation β : ℂ) - z)⁻¹ • KPIsolatedProjection.projection B β +
            holomorphicComplement B β z) := by
  have hμ : IsUnit (correctedPencil B β (poleLocation β : ℂ)) := by
    simpa [correctedPencil, KPResolventPencil.shiftedPencil, poleLocation] using
      KPIsolatedProjection.isUnit_gap_add_projection B hB β hβ hiso
  have hopen : IsOpen {z : ℂ | IsUnit (correctedPencil B β z)} := by
    apply Units.isOpen.preimage
    unfold correctedPencil KPResolventPencil.shiftedPencil
    fun_prop
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (poleLocation β : ℂ) hμ
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · intro z hz
    exact hball (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
  · intro z hz
    have hT : AnalyticAt ℂ (correctedPencil B β) z := by
      unfold correctedPencil KPResolventPencil.shiftedPencil
      exact (analyticAt_const.sub
        ((analyticAt_id.add analyticAt_const).smul analyticAt_const)).add analyticAt_const
    have hi := analyticOnNhd_inverse (𝕜 := ℂ) _ (hball hz)
    exact (analyticAt_const.mul (hi.comp hT)).mul analyticAt_const
  · intro z hz hzr
    obtain ⟨_, _, hPP, _, hBP, hPB⟩ := KPIsolatedProjection.projection_spec B hB β hβ hiso
    exact pencil_decomposition B β hβ z (sub_ne_zero.mp (norm_pos_iff.mp hz)) hPP hBP hPB
      (hball (by simpa [Metric.mem_ball, dist_eq_norm] using hzr))

theorem simplePole
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (β : ℝ) (hβ : β ≠ 0)
    (hiso : KPIsolatedProjection.IsIsolatedSpectralPoint B β) :
    KPIsolatedProjection.projection B β ≠ 0 ∧
      MeromorphicAt (KPResolventPencil.shiftedResolvent B) (poleLocation β : ℂ) ∧
      meromorphicOrderAt (KPResolventPencil.shiftedResolvent B) (poleLocation β : ℂ) =
        ((-1 : ℤ) : WithTop ℤ) ∧
      Tendsto
        (fun z : ℂ => (z - (poleLocation β : ℂ)) •
          KPResolventPencil.shiftedResolvent B z)
        (𝓝[≠] (poleLocation β : ℂ)) (𝓝 (-KPIsolatedProjection.projection B β)) ∧
      (¬ ∃ G : ℂ → (H →L[ℂ] H),
        ContinuousAt G (poleLocation β : ℂ) ∧
        G =ᶠ[𝓝[≠] (poleLocation β : ℂ)] KPResolventPencil.shiftedResolvent B) ∧
      (FiniteDimensional ℂ (KPIsolatedProjection.eigenspace B β) →
        FiniteDimensional ℂ (KPIsolatedProjection.projection B β).range) := by
  let μ : ℂ := (poleLocation β : ℂ)
  let P := KPIsolatedProjection.projection B β
  let F := holomorphicComplement B β
  let R := KPResolventPencil.shiftedResolvent B
  obtain ⟨hP, _, _, _, _, _⟩ := KPIsolatedProjection.projection_spec B hB β hβ hiso
  obtain ⟨r, hr, _, hF, hR⟩ := exists_laurent_disk B hB β hβ hiso
  have hFan : AnalyticAt ℂ F μ := hF μ (Metric.mem_ball_self hr)
  let g : ℂ → (H →L[ℂ] H) := fun z => -P + (z - μ) • F z
  have hgan : AnalyticAt ℂ g μ :=
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).smul hFan)
  have hg0 : g μ = -P := by simp [g]
  have hgneq : g μ ≠ 0 := by simpa [hg0] using neg_ne_zero.mpr hP
  have hev : ∀ᶠ z in 𝓝[≠] μ,
      R z = (z - μ) ^ (-1 : ℤ) • g z := by
    have hb : ∀ᶠ z in 𝓝[≠] μ, z ∈ Metric.ball μ r :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds μ hr)
    filter_upwards [hb, self_mem_nhdsWithin] with z hz hzne
    have hz0 : z - μ ≠ 0 := sub_ne_zero.mpr (by simpa using hzne)
    have he := (hR z (norm_pos_iff.mpr hz0)
      (by simpa [Metric.mem_ball, dist_eq_norm] using hz)).2
    change R z = (μ - z)⁻¹ • P + F z at he
    rw [he]
    dsimp [g]
    rw [zpow_neg_one, smul_add, smul_neg, smul_smul, inv_mul_cancel₀ hz0, one_smul]
    congr 1
    rw [← neg_smul, ← inv_neg, neg_sub]
  have hm : MeromorphicAt R μ :=
    MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr ⟨-1, g, hgan, hev⟩
  have ho : meromorphicOrderAt R μ = ((-1 : ℤ) : WithTop ℤ) :=
    (meromorphicOrderAt_eq_int_iff hm).mpr ⟨g, hgan, hgneq, hev⟩
  have hscale : (fun z => (z - μ) • R z) =ᶠ[𝓝[≠] μ] g := by
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hzne
    have hz0 : z - μ ≠ 0 := sub_ne_zero.mpr (by simpa using hzne)
    rw [hz, zpow_neg_one, smul_smul, mul_inv_cancel₀ hz0, one_smul]
  have ht : Tendsto (fun z => (z - μ) • R z) (𝓝[≠] μ) (𝓝 (-P)) := by
    rw [← hg0]
    exact hgan.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.congr' hscale.symm
  refine ⟨hP, hm, ho, ht, ?_, ?_⟩
  · rintro ⟨G, hG, heq⟩
    have hlim : Tendsto R (𝓝[≠] μ) (𝓝 (G μ)) :=
      (hG.tendsto.mono_left nhdsWithin_le_nhds).congr' heq
    have hnonneg := (tendsto_nhds_iff_meromorphicOrderAt_nonneg hm).mp ⟨G μ, hlim⟩
    rw [ho] at hnonneg
    have hlt : (((-1 : ℤ) : WithTop ℤ)) < 0 := by
      exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
    exact (not_le_of_gt hlt) hnonneg
  · intro hfin
    letI := hfin
    exact KPIsolatedProjection.projection_finiteRank B β

end
end DedekindZetaZeroFree.KPIsolatedLaurent

end

-- Begin source: DedekindZetaZeroFree.Analysis.SpectralTheory.Resolvents.BelowThresholdMeromorphy
section







namespace DedekindZetaZeroFree

namespace KPBelowThresholdResolvent

def domain (d : ℝ) : Set ℂ :=
  (Complex.ofReal '' Set.Ici d)ᶜ

def poleSet
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Δ : H →ₗ.[ℂ] H) (d : ℝ) : Set ℂ :=
  {z | ∃ μ : ℝ, μ < d ∧ KPBelowThreshold.eigenspace Δ μ ≠ ⊥ ∧ z = (μ : ℂ)}

noncomputable def poleProjection
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H) (μ : ℝ) : H →L[ℂ] H :=
  KPIsolatedProjection.projection B ((1 + μ)⁻¹)

private theorem isOpen_domain (d : ℝ) : IsOpen (domain d) := by
  have he : Complex.ofReal '' Set.Ici d = {z : ℂ | z.im = 0 ∧ d ≤ z.re} := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      simpa using ht
    · rintro ⟨hi, hr⟩
      exact ⟨z.re, hr, Complex.ext (by simp) (by simpa using hi.symm)⟩
  rw [domain, he]
  exact ((isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_re)).isOpen_compl

 theorem eigen_nonneg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Δ : H →ₗ.[ℂ] H)
    (hpos : ∀ v : Δ.domain, 0 ≤ (inner ℂ (v : H) (Δ v)).re)
    (μ : ℝ) (he : KPBelowThreshold.eigenspace Δ μ ≠ ⊥) : 0 ≤ μ := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  obtain ⟨v, hv, rfl⟩ := (Submodule.mem_map).mp hx
  have hev : Δ v = (μ : ℂ) • (v : H) := sub_eq_zero.mp hv
  have hp := hpos v
  rw [hev, inner_smul_right, Complex.mul_re] at hp
  have hn : 0 < ‖(v : H)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
  have hinner : (inner ℂ (v : H) (v : H)).re = ‖(v : H)‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (v : H)
  have hp' : 0 ≤ μ * ‖(v : H)‖ ^ 2 := by
    simpa only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hinner] using hp
  nlinarith

private theorem eigen_not_resolvent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Δ : H →ₗ.[ℂ] H) (μ : ℝ)
    (he : KPBelowThreshold.eigenspace Δ μ ≠ ⊥) :
    (μ : ℂ) ∉ KPResolventPencil.resolventSet Δ := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  obtain ⟨v, hv, rfl⟩ := (Submodule.mem_map).mp hx
  intro hres
  obtain ⟨R, hR⟩ := hres
  have h := hR.2.2 v
  have hz : Δ v - (μ : ℂ) • (v : H) = 0 := hv
  rw [hz, map_zero] at h
  exact hx0 h.symm

private theorem nonresolvent_mem_poleSet
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Δ : H →ₗ.[ℂ] H) (hDense : Dense (Δ.domain : Set H))
    (B : H →L[ℂ] H) (hbase : KPResolventPencil.GenuineInverse Δ (-1) B)
    (d : ℝ) (hB : IsSelfAdjoint B)
    (hspec : spectrum ℂ B ⊆ Complex.ofReal '' Set.Icc (0 : ℝ) 1)
    (htransfer : ∀ μ : ℝ, 0 ≤ μ → μ < d →
      ((μ : ℂ) ∉ KPResolventPencil.resolventSet Δ ↔
        KPBelowThreshold.IsIsolatedFiniteEigenvalue Δ B μ))
    (z : ℂ) (hz : z ∈ domain d) (hres : z ∉ KPResolventPencil.resolventSet Δ) :
    z ∈ poleSet Δ d := by
  classical
  have he : cfc (fun w : ℂ => 1 - (z + 1) * w) B =
      KPResolventPencil.shiftedPencil B z := by
    rw [cfc_sub (fun _ : ℂ => 1) (fun w : ℂ => (z + 1) * w) B
      continuousOn_const (by fun_prop), cfc_const_one ℂ B hB.isStarNormal]
    change 1 - cfc (fun w : ℂ => (z + 1) • w) B = _
    rw [cfc_smul_id (z + 1) B hB.isStarNormal]
    rfl
  have hu : ¬ IsUnit (cfc (fun w : ℂ => 1 - (z + 1) * w) B) := by
    rw [he, KPResolventPencil.isUnit_shiftedPencil_iff Δ hDense B hbase]
    exact hres
  rw [isUnit_cfc_iff _ B (by fun_prop) hB.isStarNormal] at hu
  push_neg at hu
  obtain ⟨w, hw, hwzero⟩ := hu
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hspec hw
  have hmul : (z + 1) * (t : ℂ) = 1 := (sub_eq_zero.mp hwzero).symm
  have ht : t ≠ 0 := by
    intro ht
    simp [ht] at hmul
  have hreal : (z.re + 1) * t = 1 := by
    simpa using congrArg Complex.re hmul
  have him : z.im * t = 0 := by
    simpa using congrArg Complex.im hmul
  have hzreal : z = (z.re : ℂ) := Complex.ext (by simp) (by
    simpa using (mul_eq_zero.mp him).resolve_right ht)
  have hz0 : 0 ≤ z.re := by
    have hzt : 0 ≤ z.re * t := by nlinarith
    exact (mul_nonneg_iff_of_pos_right (lt_of_le_of_ne ht0 (Ne.symm ht))).mp hzt
  have hzd : z.re < d := by
    by_contra h
    apply hz
    exact ⟨z.re, le_of_not_gt h, hzreal.symm⟩
  have hzr : (z.re : ℂ) ∉ KPResolventPencil.resolventSet Δ := by
    rwa [← hzreal]
  exact ⟨z.re, hzd, ((htransfer z.re hz0 hzd).mp hzr).1, hzreal⟩

end KPBelowThresholdResolvent

open KPBelowThresholdResolvent Filter Topology

theorem kp_cont_below_threshold_resolvent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Δ : H →ₗ.[ℂ] H) (hDense : Dense (Δ.domain : Set H))
    (B : H →L[ℂ] H) (d : ℝ) (hd : 0 < d)
    (hΔ : IsSelfAdjoint Δ)
    (hpos : ∀ v : Δ.domain, 0 ≤ (inner ℂ (v : H) (Δ v)).re)
    (hbase : KPResolventPencil.GenuineInverse Δ (-1) B)
    (hcoercivity : ∀ ε : ℝ, 0 < ε →
      ∃ K : H →L[ℂ] H, IsCompactOperator K ∧
        ∀ u : H, (d - ε) * ‖B u‖ ^ 2 ≤
          (inner ℂ (B u) (u - B u)).re + ‖K u‖ ^ 2) :
    (-1 : ℂ) ∈ KPResolventPencil.resolventSet Δ ∧
    KPResolventPencil.shiftedResolvent B (-1) = B ∧
    B.IsPositive ∧ IsSelfAdjoint B ∧ ‖B‖ ≤ 1 ∧
    MeromorphicOn (KPResolventPencil.shiftedResolvent B) (domain d) ∧
    KPResolventPencil.resolventSet Δ ∩ domain d = domain d \ poleSet Δ d ∧
    AnalyticOnNhd ℂ (KPResolventPencil.shiftedResolvent B)
      (domain d \ poleSet Δ d) ∧
    (∀ z ∈ domain d \ poleSet Δ d,
      KPResolventPencil.GenuineInverse Δ z (KPResolventPencil.shiftedResolvent B z) ∧
      (∀ x : H, KPResolventPencil.shiftedResolvent B z x ∈ Δ.domain) ∧
      ∀ R : H →L[ℂ] H, KPResolventPencil.GenuineInverse Δ z R →
        R = KPResolventPencil.shiftedResolvent B z) ∧
    (∀ z ∈ domain d,
      (z ∈ poleSet Δ d ↔
        meromorphicOrderAt (KPResolventPencil.shiftedResolvent B) z =
          ((-1 : ℤ) : WithTop ℤ))) ∧
    (∀ μ : ℝ, μ < d → KPBelowThreshold.eigenspace Δ μ ≠ ⊥ →
      0 ≤ μ ∧
      poleProjection B μ ≠ 0 ∧
      IsSelfAdjoint (poleProjection B μ) ∧
      poleProjection B μ * poleProjection B μ = poleProjection B μ ∧
      (poleProjection B μ).range = KPBelowThreshold.eigenspace Δ μ ∧
      FiniteDimensional ℂ (poleProjection B μ).range ∧
      Tendsto (fun z : ℂ => (z - (μ : ℂ)) • KPResolventPencil.shiftedResolvent B z)
        (𝓝[≠] (μ : ℂ)) (𝓝 (-poleProjection B μ)) ∧
      (¬ ∃ G : ℂ → (H →L[ℂ] H),
        ContinuousAt G (μ : ℂ) ∧
        G =ᶠ[𝓝[≠] (μ : ℂ)] KPResolventPencil.shiftedResolvent B) ∧
      ∃ r : ℝ, 0 < r ∧ Metric.ball (μ : ℂ) r ⊆ domain d ∧
        AnalyticOnNhd ℂ (KPIsolatedLaurent.holomorphicComplement B ((1 + μ)⁻¹))
          (Metric.ball (μ : ℂ) r) ∧
        ∀ z : ℂ, 0 < ‖z - (μ : ℂ)‖ → ‖z - (μ : ℂ)‖ < r →
          z ∈ KPResolventPencil.resolventSet Δ ∧
          KPResolventPencil.shiftedResolvent B z =
            ((μ : ℂ) - z)⁻¹ • poleProjection B μ +
              KPIsolatedLaurent.holomorphicComplement B ((1 + μ)⁻¹) z) := by
  classical
  obtain ⟨hBpos, hB, hnorm, hspec, hspecpoints, hrecip, hreal,
    heigen, hfinite, hisolated, hwindows, hacc⟩ :=
    kp_cont_resolvent_spectrum_transfer Δ hDense B d hd hΔ hpos hbase hcoercivity
  have hset : KPResolventPencil.resolventSet Δ ∩ domain d = domain d \ poleSet Δ d := by
    ext z
    constructor
    · rintro ⟨hr, hz⟩
      refine ⟨hz, ?_⟩
      rintro ⟨μ, hμd, he, rfl⟩
      exact eigen_not_resolvent Δ μ he hr
    · rintro ⟨hz, hnp⟩
      refine ⟨?_, hz⟩
      by_contra hr
      exact hnp (nonresolvent_mem_poleSet Δ hDense B hbase d hB hspec hfinite z hz hr)
  have hsubset : domain d \ poleSet Δ d ⊆ KPResolventPencil.resolventSet Δ := by
    intro z hz
    rw [← hset] at hz
    exact hz.1
  have hanalytic := (KPResolventPencil.analyticOnNhd_shiftedResolvent Δ hDense B hbase).mono hsubset
  have hiso (μ : ℝ) (hμd : μ < d) (he : KPBelowThreshold.eigenspace Δ μ ≠ ⊥) :=
    hisolated μ (eigen_nonneg Δ hpos μ he) hμd (eigen_not_resolvent Δ μ he)
  have hβne (μ : ℝ) (he : KPBelowThreshold.eigenspace Δ μ ≠ ⊥) : (1 + μ)⁻¹ ≠ 0 :=
    inv_ne_zero (by have := eigen_nonneg Δ hpos μ he; positivity)
  have hloc (μ : ℝ) (he : KPBelowThreshold.eigenspace Δ μ ≠ ⊥) :
      KPIsolatedLaurent.poleLocation ((1 + μ)⁻¹) = μ := by
    simp [KPIsolatedLaurent.poleLocation]
  have hsimple (μ : ℝ) (hμd : μ < d) (he : KPBelowThreshold.eigenspace Δ μ ≠ ⊥) :=
    KPIsolatedLaurent.simplePole B hB ((1 + μ)⁻¹) (hβne μ he) (hiso μ hμd he).1
  refine ⟨⟨B, hbase⟩, KPResolventPencil.shiftedResolvent_neg_one B,
    hBpos, hB, hnorm, ?_, hset, hanalytic, ?_, ?_, ?_⟩
  · intro z hz
    by_cases hp : z ∈ poleSet Δ d
    · obtain ⟨μ, hμd, he, rfl⟩ := hp
      simpa only [hloc μ he] using (hsimple μ hμd he).2.1
    · exact (hanalytic z ⟨hz, hp⟩).meromorphicAt
  · intro z hz
    obtain ⟨hgenuine, hunique⟩ := KPResolventPencil.shiftedResolvent_genuine_unique
      Δ hDense B hbase z
      ((KPResolventPencil.isUnit_shiftedPencil_iff Δ hDense B hbase z).mpr (hsubset hz))
    exact ⟨hgenuine, hgenuine.1, hunique⟩
  · intro z hz
    constructor
    · rintro ⟨μ, hμd, he, rfl⟩
      simpa only [hloc μ he] using (hsimple μ hμd he).2.2.1
    · intro ho
      by_contra hp
      have hn := (hanalytic z ⟨hz, hp⟩).meromorphicOrderAt_nonneg
      rw [ho] at hn
      exact (not_le_of_gt (show ((-1 : ℤ) : WithTop ℤ) < 0 from by
        exact_mod_cast (show (-1 : ℤ) < 0 by norm_num))) hn
  · intro μ hμd he
    have hμ := eigen_nonneg Δ hpos μ he
    obtain ⟨hi, heB, hfB⟩ := hiso μ hμd he
    obtain ⟨hPne, hPsa, hPP, hPrange, hBP, hPB⟩ :=
      KPIsolatedProjection.projection_spec B hB ((1 + μ)⁻¹) (hβne μ he) hi
    obtain ⟨hPne', hmero, horder, htendsto, hnonrem, hfrank⟩ := hsimple μ hμd he
    have hrange : (poleProjection B μ).range = KPBelowThreshold.eigenspace Δ μ := by
      rw [heigen μ hμ]
      exact hPrange
    have hfd : FiniteDimensional ℂ (poleProjection B μ).range := by
      rw [hrange, heigen μ hμ]
      exact hfB
    refine ⟨hμ, hPne, hPsa, hPP, hrange, hfd, ?_, ?_, ?_⟩
    · simpa only [hloc μ he, poleProjection] using htendsto
    · simpa only [hloc μ he, poleProjection] using hnonrem
    · obtain ⟨r, hr, hcorrect, hhol, hlaurent⟩ :=
        KPIsolatedLaurent.exists_laurent_disk B hB ((1 + μ)⁻¹) (hβne μ he) hi
      rw [hloc μ he] at hhol hlaurent
      have hμdomain : (μ : ℂ) ∈ domain d := by
        rintro ⟨t, ht, heq⟩
        have htμ : t = μ := by exact_mod_cast heq
        subst t
        exact (not_le_of_gt hμd) ht
      obtain ⟨s, hs, hsball⟩ := Metric.isOpen_iff.mp (isOpen_domain d) (μ : ℂ) hμdomain
      refine ⟨min r s, lt_min hr hs, ?_, ?_, ?_⟩
      · exact (Metric.ball_subset_ball (min_le_right r s)).trans hsball
      · exact hhol.mono (Metric.ball_subset_ball (min_le_left r s))
      · intro z hz0 hzr
        obtain ⟨hunit, hformula⟩ := hlaurent z hz0 (lt_of_lt_of_le hzr (min_le_left r s))
        exact ⟨(KPResolventPencil.isUnit_shiftedPencil_iff Δ hDense B hbase z).mp hunit,
          hformula⟩

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.SphericalL2ResolventFormula
section







noncomputable section
namespace DedekindZetaZeroFree.KPSphericalL2Formula

open MeasureTheory Filter Topology

def ClearedHilbertGerm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (v : ℂ → H) (Ω : Set ℂ) (s₀ : ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Metric.ball s₀ r ⊆ Ω ∧
    ∃ w : ℂ → H, DifferentiableOn ℂ w (Metric.ball s₀ r) ∧
      ∀ s ∈ Metric.ball s₀ r, s ≠ s₀ → w s = (s - s₀) • v s

section Formula
variable {X A H S : Type*} [MeasurableSpace X] [Fintype A]
    [AddCommGroup H] [Module ℂ H] [AddCommGroup S] [Module ℂ S]

end Formula

def ClearedSmoothGerm {X I : Type*}
    (n : I → ℕ) (balls : ∀ i, KPContLocalNorm.LocalBall (n i))
    (pullback : ∀ i, (X → ℂ) →ₗ[ℂ] (KPContLocalNorm.Space (n i) → ℂ))
    (automorphic : Submodule ℂ (X → ℂ))
    (E : ℂ → X → ℂ) (Ω : Set ℂ) (s₀ : ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Metric.ball s₀ r ⊆ Ω ∧
    ∃ w : ℂ → X → ℂ,
      (∀ s ∈ Metric.ball s₀ r, w s ∈ automorphic) ∧
      (∀ i, KPCutoffSource.ChartSmoothHolomorphicOn (balls i)
        (fun s => pullback i (w s)) (Metric.ball s₀ r)) ∧
      ∀ s ∈ Metric.ball s₀ r, s ≠ s₀ → w s = (s - s₀) • E s

end DedekindZetaZeroFree.KPSphericalL2Formula

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Eigenfunctions.GraphProjection
section






noncomputable section
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

theorem graph_eigen_projection_fixed
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (D : E →ₗ.[ℂ] E) (B : E →L[ℂ] E)
    (hB : KPResolventPencil.GenuineInverse D (-1) B)
    (μ : ℝ) (hμ : 0 ≤ μ) (t : E) (ht : (t, (μ : ℂ) • t) ∈ D.graph) :
    KPBelowThresholdResolvent.poleProjection B μ t = t := by
  obtain ⟨td, htval, hteq⟩ := D.mem_graph_iff.mp ht
  obtain ⟨_, _, hleft⟩ := hB
  have hi := hleft td
  rw [htval, hteq] at hi
  have he : (1 + (μ : ℂ)) • B t = t := by
    simpa only [neg_smul, one_smul, sub_neg_eq_add, add_smul, map_add, map_smul,
      add_comm] using hi
  have hn : (1 + (μ : ℂ)) ≠ 0 := by
    have hp : (0 : ℝ) < 1 + μ := by linarith
    exact_mod_cast ne_of_gt hp
  have hbt : B t = (1 + (μ : ℂ))⁻¹ • t := by
    calc
      B t = (1 + (μ : ℂ))⁻¹ • ((1 + (μ : ℂ)) • B t) := by
        rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
      _ = _ := by rw [he]
  apply Submodule.starProjection_eq_self_iff.mpr
  change B t - (((1 + μ)⁻¹ : ℝ) : ℂ) • t = 0
  rw [hbt]
  simp

theorem projected_source_orthogonal_eigentest
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (D : E →ₗ.[ℂ] E) (B : E →L[ℂ] E)
    (hB : KPResolventPencil.GenuineInverse D (-1) B)
    (μ : ℝ) (hμ : 0 ≤ μ) (t h z : E) (a : ℂ)
    (ht : (t, (μ : ℂ) • t) ∈ D.graph)
    (hz : z = a • KPBelowThresholdResolvent.poleProjection B μ h)
    (hpair : inner ℂ t h = 0) : inner ℂ t z = 0 := by
  have hfix := graph_eigen_projection_fixed D B hB μ hμ t ht
  have hs := (isSelfAdjoint_starProjection (KPIsolatedProjection.eigenspace B ((1 + μ)⁻¹))).isSymmetric t h
  change inner ℂ (KPBelowThresholdResolvent.poleProjection B μ t) h =
    inner ℂ t (KPBelowThresholdResolvent.poleProjection B μ h) at hs
  rw [hfix, hpair] at hs
  rw [hz, inner_smul_right, ← hs, mul_zero]

end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.PoleClearedSmoothResolvent
section








noncomputable section
namespace DedekindZetaZeroFree.KPClearedResolvent

open MeasureTheory
open KPContLocalNorm

def GraphHolomorphicOn {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Δ : H →ₗ.[ℂ] H) (w F : ℂ → H) (O : Set ℂ) : Prop :=
  ∃ g : ℂ → Δ.graph, DifferentiableOn ℂ g O ∧
    ∀ s ∈ O, (g s : H × H) = (w s, F s)

def parameterPoleSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Δ : H →ₗ.[ℂ] H) (d : ℕ) : Set ℂ :=
  {s | KPContinuation.spectralCoordinate (d : ℤ) s ∈
    KPBelowThresholdResolvent.poleSet Δ (d : ℝ)}

def correction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (d : ℕ) (baseInverse : H →L[ℂ] H) (h : ℂ → H) (s : ℂ) : H :=
  KPResolventPencil.shiftedResolvent baseInverse
    (KPContinuation.spectralCoordinate (d : ℤ) s) (h s)

def RightSmoothHolomorphicOn {m b : ℕ} (T : LocalBall m)
    (fields : Fin b → Space m → Space m) (u : ℂ → Space m → ℂ)
    (O : Set ℂ) : Prop :=
  (∀ s ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (u s) T.carrier) ∧
    ∀ (K : Set (Space m)) (hK : IsCompact K), K ⊆ T.carrier →
      ∀ terms : List (ℂ × List (Fin b)),
        letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
        ∃ j : ℂ → C(K, ℂ), DifferentiableOn ℂ j O ∧
          ∀ s ∈ O, ∀ x : K,
            j s x = KPContRightJets.rightCombination fields terms (u s) x

end KPClearedResolvent

private lemma cleared_graph_projection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (Δ : H →ₗ.[ℂ] H) (hc : Δ.IsClosed) :
    ∃ P : (H × H) →L[ℂ] Δ.graph, ∀ x : Δ.graph, P x = x := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ H H
  let K := Δ.graph.comap e.toLinearEquiv.toLinearMap
  have hK : IsClosed (K : Set (WithLp 2 (H × H))) := hc.preimage e.continuous
  letI : IsClosed (K : Set (WithLp 2 (H × H))) := hK
  letI : CompleteSpace K := IsClosed.completeSpace_coe
  let L : K →L[ℂ] Δ.graph :=
    (e.toContinuousLinearMap.comp K.subtypeL).codRestrict Δ.graph (fun x => x.property)
  refine ⟨(L.comp K.orthogonalProjectionOnto).comp e.symm.toContinuousLinearMap, ?_⟩
  intro x
  have hx : e.symm (x : H × H) ∈ K := by
    change e (e.symm (x : H × H)) ∈ Δ.graph
    simpa using x.property
  have hp := K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨e.symm x, hx⟩
  change L (K.orthogonalProjectionOnto (e.symm x)) = x
  rw [hp]
  apply Subtype.ext
  exact e.apply_symm_apply x

theorem kp_cont_local_cleared_resolvent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Δ : H →ₗ.[ℂ] H) (hclosed : Δ.IsClosed)
    (d : ℕ) (hd : 0 < d) (baseInverse : H →L[ℂ] H)
    (s₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (hΩ : Metric.ball s₀ r ⊆ KPContinuation.spectralDomain)
    (hdiscrete : IsDiscrete
      (Metric.ball s₀ r ∩ KPClearedResolvent.parameterPoleSet Δ d))
    (hR : ∀ s ∈ Metric.ball s₀ r \ KPClearedResolvent.parameterPoleSet Δ d,
      KPResolventPencil.GenuineInverse Δ
        (KPContinuation.spectralCoordinate (d : ℤ) s)
        (KPResolventPencil.shiftedResolvent baseInverse
          (KPContinuation.spectralCoordinate (d : ℤ) s)))
    (h w : ℂ → H) (q : ℂ → ℂ)
    (hh : DifferentiableOn ℂ h (Metric.ball s₀ r))
    (hq : DifferentiableOn ℂ q (Metric.ball s₀ r))
    (hqne : ∃ s ∈ Metric.ball s₀ r, q s ≠ 0)
    (hw : DifferentiableOn ℂ w (Metric.ball s₀ r))
    (hclears : ∀ s ∈ Metric.ball s₀ r \ KPClearedResolvent.parameterPoleSet Δ d,
      w s = q s • KPClearedResolvent.correction d baseInverse h s) :
    (∀ s ∈ Metric.ball s₀ r, ∃ hs : w s ∈ Δ.domain,
      Δ ⟨w s, hs⟩ = KPContinuation.spectralCoordinate (d : ℤ) s • w s + q s • h s) ∧
    KPClearedResolvent.GraphHolomorphicOn Δ w
      (fun s => KPContinuation.spectralCoordinate (d : ℤ) s • w s + q s • h s)
      (Metric.ball s₀ r) := by
  let O := Metric.ball s₀ r
  let S := KPClearedResolvent.parameterPoleSet Δ d
  let a := KPContinuation.spectralCoordinate (d : ℤ)
  let F : ℂ → H := fun s => a s • w s + q s • h s
  let p : ℂ → H × H := fun s => (w s, F s)
  have ha : Differentiable ℂ a := by
    change Differentiable ℂ (fun s : ℂ => (d : ℂ) * (1 - ((1 : ℂ) / 3 + 2 * s) ^ 2))
    fun_prop
  have hF : DifferentiableOn ℂ F O := (ha.differentiableOn.smul hw).add (hq.smul hh)
  have hp : DifferentiableOn ℂ p O := hw.prodMk hF
  have hoff : Set.MapsTo p (O \ S) Δ.graph := by
    intro s hs
    rcases hR s hs with ⟨hdom, heq, _⟩
    let v := KPClearedResolvent.correction d baseInverse h s
    have hv : v ∈ Δ.domain := hdom (h s)
    have hvEq : Δ ⟨v, hv⟩ = a s • v + h s := by
      have he := heq (h s)
      change Δ ⟨v, hv⟩ - a s • v = h s at he
      simpa only [add_comm] using (sub_eq_iff_eq_add.mp he)
    have hweq : w s = q s • v := hclears s hs
    have hwdom : w s ∈ Δ.domain := hweq ▸ Δ.domain.smul_mem (q s) hv
    apply Δ.mem_graph_iff'.mpr
    refine ⟨⟨w s, hwdom⟩, ?_⟩
    apply Prod.ext
    · rfl
    · change Δ ⟨w s, hwdom⟩ = F s
      have hsub : (⟨w s, hwdom⟩ : Δ.domain) = q s • ⟨v, hv⟩ := Subtype.ext hweq
      rw [hsub, Δ.map_smul, hvEq]
      dsimp [F]
      rw [hweq, smul_add]
      congr 1
      exact smul_comm (q s) (a s) v
  have hc : (O ∩ S).Countable := IsLindelof.of_coe.countable_of_isDiscrete hdiscrete
  have hdense : Dense (O ∩ S)ᶜ := hc.dense_compl ℂ
  have hmem : ∀ s ∈ O, p s ∈ Δ.graph := by
    intro s hs
    have hcl : s ∈ closure (O \ S) := by
      have ht := Metric.isOpen_ball.inter_closure ⟨hs, hdense s⟩
      apply closure_mono _ ht
      intro t ht
      exact ⟨ht.1, fun hS => ht.2 ⟨ht.1, hS⟩⟩
    have hcp : ContinuousWithinAt p (O \ S) s :=
      (hp.continuousOn s hs).mono Set.diff_subset
    have ht := hcp.mem_closure hcl hoff
    rwa [hclosed.closure_eq] at ht
  constructor
  · intro s hs
    rcases Δ.mem_graph_iff.mp (hmem s hs) with ⟨v, hv, heq⟩
    change (v : H) = w s at hv
    have hws : w s ∈ Δ.domain := hv ▸ v.property
    refine ⟨hws, ?_⟩
    have hvs : v = ⟨w s, hws⟩ := Subtype.ext hv
    simpa only [hvs] using heq
  · rcases cleared_graph_projection Δ hclosed with ⟨P, hP⟩
    refine ⟨fun s => P (p s), P.differentiable.comp_differentiableOn hp, ?_⟩
    intro s hs
    have he := hP ⟨p s, hmem s hs⟩
    exact congrArg Subtype.val he

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.SmoothResolventHolomorphy
section







noncomputable section
namespace DedekindZetaZeroFree.KPContSmoothPromotion

open MeasureTheory
open KPContLocalNorm KPContLocalOrbifold

section SameOperator
variable {X S T V I : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (μ : Measure X)
    (ι : S →ₗ[ℂ] Lp ℂ 2 μ) (hι : Function.Injective ι)
    (j : T →ₗ[ℂ] V) (hj : Function.Injective j)
    (A : S →ₗ[ℂ] T) (B : T →ₗ[ℂ] S)
    (hscalar : DenseRange ι) (hcotangent : DenseRange j)
    (hgreen : ∀ f : S, ∀ w : T,
      inner ℂ (j (A f)) (j w) = inner ℂ (ι f) (ι (B w)))

local notation "Δ" => KPTestFriedrichs.laplacian ι hι j hj A B hscalar hcotangent hgreen

structure OperatorAtlas (n : ℕ) where
  chart : I → LineChart n
  smooth : Submodule ℂ (X → ℂ)
  pullback : I → (X → ℂ) →ₗ[ℂ] (Space n → ℂ)
  restriction : ∀ i, Lp ℂ 2 μ →L[ℂ] BallL2 (chart i).outer
  chartProjection : I → Space n → X
  chartProjection_continuous : ∀ i, ContinuousOn (chartProjection i) (chart i).outer.carrier
  chartImage : I → Set X
  chartImage_eq : ∀ i, chartImage i = chartProjection i '' (chart i).outer.carrier
  chartImage_open : ∀ i, IsOpen (chartImage i)
  chart_cover : (⋃ i, chartImage i) = Set.univ

  measure_comparison : ∀ i (f : X → ℂ), f ∈ smooth → MemLp f 2 μ →
    chartL2Norm (chart i) (chart i).outer (pullback i f) ≤
      Real.sqrt (∫ x in chartImage i, ‖f x‖ ^ 2 ∂μ)
  smooth_iff : ∀ f : X → ℂ, f ∈ smooth ↔
    ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (pullback i f) (chart i).outer.carrier ∧
      Equivariant (chart i) (chart i).outer.carrier (pullback i f)
  restriction_represents : ∀ (f : X → ℂ), f ∈ smooth →
    ∀ (u : Lp ℂ 2 μ), (f =ᵐ[μ] (fun x => u x)) →
      ∀ i, (pullback i f) =ᵐ[volume.restrict (chart i).outer.carrier]
        (fun x => restriction i u x)

  testRepresentative : S →ₗ[ℂ] smooth
  test_represents : ∀ s, (testRepresentative s : X → ℂ) =ᵐ[μ]
    (fun x => ι s x)

  domain_weak_equation : ∀ u : (Δ).domain, ∀ i,
    ∃ w : IntegerSobolev (chart i).outer 1,
      KPContLocalEnergy.Represents w (fun x => restriction i (u : Lp ℂ 2 μ) x) ∧
      AEEquivariant (chart i) (chart i).outer (fun x => KPContLocalEnergy.value w x) ∧
      KPContLocalEnergy.WeakEquation (chart i).coefficients 0 w
        (restriction i (Δ u))

  smooth_descent : ∀ (u : Lp ℂ 2 μ) (f : I → Space n → ℂ),
    (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (f i) (chart i).outer.carrier) →
    (∀ i, Equivariant (chart i) (chart i).outer.carrier (f i)) →
    (∀ i, f i =ᵐ[volume.restrict (chart i).outer.carrier]
      (fun x => restriction i u x)) →
    ∃ W : X → ℂ, W ∈ smooth ∧ (W =ᵐ[μ] (fun x => u x)) ∧
      (∀ i, Set.EqOn (pullback i W) (f i) (chart i).outer.carrier) ∧
      (∀ W' : X → ℂ, W' ∈ smooth → (W' =ᵐ[μ] (fun x => u x)) → W' = W)

end SameOperator

private theorem polynomial_limit_holomorphic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (z₀ : ℂ) (r : ℝ)
    (a : ℕ → E) (f : ℂ → E)
    (hc : ∀ ε > 0, ∃ N : ℕ, ∀ M ≥ N, ∀ z ∈ Metric.closedBall z₀ r,
      ‖(∑ q ∈ Finset.range M, (z - z₀) ^ q • a q) - f z‖ < ε) :
    DifferentiableOn ℂ f (Metric.ball z₀ r) := by
  have ht : TendstoUniformlyOn
      (fun M z => ∑ q ∈ Finset.range M, (z - z₀) ^ q • a q) f
      Filter.atTop (Metric.ball z₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    exact Filter.eventually_atTop.mpr ⟨N, fun M hM z hz => by
      rw [dist_eq_norm, norm_sub_rev]
      exact hN M hM z (Metric.ball_subset_closedBall hz)⟩
  apply ht.tendstoLocallyUniformlyOn.differentiableOn _ Metric.isOpen_ball
  apply Filter.Eventually.of_forall
  intro M
  exact DifferentiableOn.fun_sum (fun q _ =>
    ((differentiableOn_id.sub_const z₀).pow q).smul_const (a q))

theorem power_series_jet_holomorphy {n : ℕ} (B : LocalBall n)
    (O : Set ℂ) (hO : IsOpen O) (u : ℂ → Space n → ℂ)
    (hu : SmoothCompactOpenHolomorphicOn B u O) :
    KPCutoffSource.ChartSmoothHolomorphicOn B u O := by
  classical
  have hs : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (u z) B.carrier :=
    fun z hz => KPContLocalHolomorphyUpgrade.smooth_forcing_at hu hz
  refine ⟨hs, ?_⟩
  intro K hK hKB m
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let j : ℂ → CompactJets K m := fun z =>
    if hz : z ∈ O then compactJet B K hKB (u z) (hs z hz) else 0
  have hj : ∀ z ∈ O, ∀ α, ∀ x : K,
      j z α x = coordinateDerivative α (u z) x := by
    intro z hz α x
    dsimp [j]
    rw [dif_pos hz]
    rfl
  refine ⟨j, ?_, hj⟩
  intro z₀ hz₀
  obtain ⟨ρ, hρ, hball, a, ha⟩ := hu z₀ hz₀
  let aj : ℕ → CompactJets K m := fun q => compactJet B K hKB (a q) (ha.1 q)
  have hhalf : 0 < ρ / 2 := by positivity
  have hconv : ∀ ε > 0, ∃ N : ℕ, ∀ M ≥ N, ∀ z ∈ Metric.closedBall z₀ (ρ / 2),
      ‖(∑ q ∈ Finset.range M, (z - z₀) ^ q • aj q) - j z‖ < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := ha.2.2 K hK hKB m (ρ / 2) hhalf.le
      (by linarith) (ε / 2) (by positivity)
    refine ⟨N, fun M hM z hz => ?_⟩
    have hzρ : z ∈ Metric.ball z₀ ρ := Metric.closedBall_subset_ball (by linarith) hz
    have hzO := hball hzρ
    apply lt_of_le_of_lt _ (show ε / 2 < ε by linarith)
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro α
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro x
    have hb := hN M hM z hz α x
    have he := KPContLocalHolomorphyUpgrade.CauchyAssembly.coordinate_derivative_taylor_remainder
      B a ha.1 (u z) (ha.2.1 z hzρ) (z - z₀) M α (hKB x.property)
    rw [he] at hb
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      ContinuousMap.sub_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul, hj z hzO]
    change ‖(∑ q ∈ Finset.range M, (z - z₀) ^ q * coordinateDerivative α (a q) x) -
      coordinateDerivative α (u z) x‖ ≤ ε / 2
    exact hb.le
  exact (polynomial_limit_holomorphic z₀ (ρ / 2) aj j hconv).differentiableAt
    (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball] using hhalf)) |>.differentiableWithinAt

end DedekindZetaZeroFree.KPContSmoothPromotion

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Sobolev.Cubes.GraphRellichCompactness
section






namespace DedekindZetaZeroFree
namespace KPCubeGraphRellich

open KPCubeAverage

noncomputable abbrev GradientSpace (n : ℕ) (a : ℝ) :=
  PiLp 2 (fun _ : Fin n => CubeLp n a)

noncomputable abbrev ProductSpace (n : ℕ) (a : ℝ) :=
  WithLp 2 (CubeLp n a × GradientSpace n a)

theorem smooth_coordinate_memLp (n : ℕ) (a : ℝ) (f : Space n → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (j : Fin n) :
    MeasureTheory.MemLp (coordinateDerivative n f j) 2 (cubeMeasure n a) := by
  exact smooth_memLp n a (coordinateDerivative n f j)
    ((hf.fderiv_right (by simp)).clm_apply contDiff_const)

noncomputable def smoothJet (n : ℕ) (a : ℝ) (f : Space n → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ProductSpace n a :=
  WithLp.toLp 2
    ((smooth_memLp n a f hf).toLp f,
      WithLp.toLp 2 (fun j : Fin n =>
        (smooth_coordinate_memLp n a f hf j).toLp (coordinateDerivative n f j)))

noncomputable def smoothSubspace (n : ℕ) (a : ℝ) : Submodule ℂ (ProductSpace n a) :=
  Submodule.span ℂ {u | ∃ (f : Space n → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f),
    u = smoothJet n a f hf}

private theorem coordinateDerivative_add (n : ℕ) (f g : Space n → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (j : Fin n) :
    coordinateDerivative n (f + g) j =
      coordinateDerivative n f j + coordinateDerivative n g j := by
  funext x
  simp only [coordinateDerivative, Pi.add_apply]
  rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    ContinuousLinearMap.add_apply]

private theorem coordinateDerivative_smul (n : ℕ) (f : Space n → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c : ℂ) (j : Fin n) :
    coordinateDerivative n (c • f) j = c • coordinateDerivative n f j := by
  funext x
  simp only [coordinateDerivative, Pi.smul_apply]
  rw [fderiv_const_smul (hf.differentiable (by simp) x) c, ContinuousLinearMap.smul_apply]

private theorem smoothJet_zero (n : ℕ) (a : ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) (0 : Space n → ℂ)) :
    smoothJet n a (0 : Space n → ℂ) hf = 0 := by
  rw [smoothJet, WithLp.toLp_eq_zero, Prod.mk_eq_zero]
  refine ⟨MeasureTheory.MemLp.toLp_zero _, ?_⟩
  rw [WithLp.toLp_eq_zero]
  funext j
  have h0 : coordinateDerivative n (0 : Space n → ℂ) j = 0 := by
    funext x
    simp [coordinateDerivative, fderiv_zero]
  rw [MeasureTheory.MemLp.toLp_congr (smooth_coordinate_memLp n a 0 hf j)
    (smooth_memLp n a 0 hf) (Filter.EventuallyEq.of_eq h0)]
  exact MeasureTheory.MemLp.toLp_zero _

private theorem smoothJet_add (n : ℕ) (a : ℝ) (f g : Space n → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    smoothJet n a (f + g) (hf.add hg) = smoothJet n a f hf + smoothJet n a g hg := by
  rw [smoothJet, smoothJet, smoothJet, WithLp.ext_iff]
  simp only [WithLp.ofLp_toLp, WithLp.ofLp_add, Prod.mk_add_mk]
  refine Prod.ext ?_ ?_
  · rw [← MeasureTheory.MemLp.toLp_add (smooth_memLp n a f hf) (smooth_memLp n a g hg)]
  · rw [← WithLp.toLp_add, WithLp.ext_iff, WithLp.ofLp_toLp]
    funext j
    simp only [Pi.add_apply]
    rw [← MeasureTheory.MemLp.toLp_add (smooth_coordinate_memLp n a f hf j)
      (smooth_coordinate_memLp n a g hg j)]
    exact MeasureTheory.MemLp.toLp_congr _ _
      (Filter.EventuallyEq.of_eq (coordinateDerivative_add n f g hf hg j))

private theorem smoothJet_smul (n : ℕ) (a : ℝ) (f : Space n → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c : ℂ) :
    smoothJet n a (c • f) (hf.const_smul c) = c • smoothJet n a f hf := by
  rw [smoothJet, smoothJet, WithLp.ext_iff]
  simp only [WithLp.ofLp_toLp, WithLp.ofLp_smul, Prod.smul_mk]
  refine Prod.ext ?_ ?_
  · rw [← MeasureTheory.MemLp.toLp_const_smul c (smooth_memLp n a f hf)]
  · rw [← WithLp.toLp_smul, WithLp.ext_iff, WithLp.ofLp_toLp]
    funext j
    simp only [Pi.smul_apply]
    rw [← MeasureTheory.MemLp.toLp_const_smul c (smooth_coordinate_memLp n a f hf j)]
    exact MeasureTheory.MemLp.toLp_congr _ _
      (Filter.EventuallyEq.of_eq (coordinateDerivative_smul n f hf c j))

theorem mem_smoothSubspace_iff (n : ℕ) (a : ℝ) (u : ProductSpace n a) :
    u ∈ smoothSubspace n a ↔
      ∃ (f : Space n → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f), u = smoothJet n a f hf := by
  constructor
  · intro hu
    rw [smoothSubspace] at hu
    refine Submodule.span_induction
      (p := fun x _ => ∃ (f : Space n → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f),
        x = smoothJet n a f hf) ?_ ?_ ?_ ?_ hu
    · rintro v ⟨f, hf, rfl⟩
      exact ⟨f, hf, rfl⟩
    · exact ⟨0, contDiff_zero_fun, (smoothJet_zero n a contDiff_zero_fun).symm⟩
    · rintro v w _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
      exact ⟨f + g, hf.add hg, (smoothJet_add n a f g hf hg).symm⟩
    · rintro c v _ ⟨f, hf, rfl⟩
      exact ⟨c • f, hf.const_smul c, (smoothJet_smul n a f hf c).symm⟩
  · rintro ⟨f, hf, rfl⟩
    rw [smoothSubspace]
    exact Submodule.subset_span ⟨f, hf, rfl⟩

noncomputable def graphSubspace (n : ℕ) (a : ℝ) : Submodule ℂ (ProductSpace n a) :=
  (smoothSubspace n a).topologicalClosure

noncomputable abbrev GraphSpace (n : ℕ) (a : ℝ) := graphSubspace n a

instance graphSpace_completeSpace (n : ℕ) (a : ℝ) : CompleteSpace (GraphSpace n a) :=
  inferInstanceAs (CompleteSpace (smoothSubspace n a).topologicalClosure)

noncomputable def projection (n : ℕ) (a : ℝ) : GraphSpace n a →L[ℂ] CubeLp n a :=
  (WithLp.fstL 2 ℂ (CubeLp n a) (GradientSpace n a)).comp (graphSubspace n a).subtypeL

private theorem norm_toLp_sq (n : ℕ) (a : ℝ) (f : Space n → ℂ)
    (hf : MeasureTheory.MemLp f 2 (cubeMeasure n a)) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂(cubeMeasure n a) := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), MeasureTheory.L2.inner_def]
  rw [← integral_re
    (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hf.toLp f))]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp [hx, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

theorem smoothJet_gradient_norm_sq (n : ℕ) (a : ℝ) (f : Space n → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ‖(smoothJet n a f hf).snd‖ ^ 2 =
      ∫ x, gradientEnergy n f x ∂(cubeMeasure n a) := by
  classical
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ j : Fin n, ‖(smooth_coordinate_memLp n a f hf j).toLp
    (coordinateDerivative n f j)‖ ^ 2) = _
  simp_rw [norm_toLp_sq]
  unfold gradientEnergy
  rw [MeasureTheory.integral_finsetSum]
  intro j hj
  exact ((smooth_coordinate_memLp n a f hf j).norm).integrable_sq

theorem smoothJet_average_error_sq (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (ha : 0 < a)
    (m : ℕ) (hm : 1 ≤ m) (f : Space n → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ‖(smoothJet n a f hf).fst - average n a m (smoothJet n a f hf).fst‖ ^ 2 ≤
      (((n : ℝ) + 1) * side a m) ^ 2 * ‖smoothJet n a f hf‖ ^ 2 := by
  have h := smooth_error_bound n hn a ha m hm f hf
  change ‖(smoothJet n a f hf).fst - average n a m (smoothJet n a f hf).fst‖ ^ 2 ≤
    ((n : ℝ) + 1) ^ 2 * side a m ^ 2 *
      (∫ x, gradientEnergy n f x ∂(cubeMeasure n a)) at h
  rw [← smoothJet_gradient_norm_sq n a f hf] at h
  have hp := WithLp.prod_norm_sq_eq_of_L2 (smoothJet n a f hf)
  have hg : ‖(smoothJet n a f hf).snd‖ ^ 2 ≤ ‖smoothJet n a f hf‖ ^ 2 := by
    nlinarith [sq_nonneg ‖(smoothJet n a f hf).fst‖]
  calc
    _ ≤ ((n : ℝ) + 1) ^ 2 * side a m ^ 2 * ‖(smoothJet n a f hf).snd‖ ^ 2 := h
    _ ≤ ((n : ℝ) + 1) ^ 2 * side a m ^ 2 * ‖smoothJet n a f hf‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by ring

theorem projection_average_error (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (ha : 0 < a)
    (m : ℕ) (hm : 1 ≤ m) :
    ‖projection n a - (average n a m).comp (projection n a)‖ ≤
      ((n : ℝ) + 1) * (2 * a / (m : ℝ)) := by
  let C : ℝ := ((n : ℝ) + 1) * (2 * a / (m : ℝ))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let T : ProductSpace n a →L[ℂ] CubeLp n a :=
    WithLp.fstL 2 ℂ (CubeLp n a) (GradientSpace n a) -
      (average n a m).comp (WithLp.fstL 2 ℂ (CubeLp n a) (GradientSpace n a))
  have hclosed : IsClosed {u : ProductSpace n a | ‖T u‖ ^ 2 ≤ C ^ 2 * ‖u‖ ^ 2} :=
    isClosed_le (T.continuous.norm.pow 2) (continuous_const.mul (continuous_norm.pow 2))
  have hs : (smoothSubspace n a : Set (ProductSpace n a)) ⊆
      {u | ‖T u‖ ^ 2 ≤ C ^ 2 * ‖u‖ ^ 2} := by
    intro u hu
    obtain ⟨f, hf, rfl⟩ := (mem_smoothSubspace_iff n a u).mp hu
    exact smoothJet_average_error_sq n hn a ha m hm f hf
  have hclosure := closure_minimal hs hclosed
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  have hu : ‖T (u : ProductSpace n a)‖ ^ 2 ≤ C ^ 2 * ‖(u : ProductSpace n a)‖ ^ 2 :=
    hclosure u.property
  change ‖T (u : ProductSpace n a)‖ ≤ C * ‖(u : ProductSpace n a)‖
  nlinarith [norm_nonneg (T (u : ProductSpace n a)),
    mul_nonneg hC (norm_nonneg (u : ProductSpace n a))]

set_option backward.isDefEq.respectTransparency.types false in

theorem projection_isCompactOperator (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (ha : 0 < a) :
    IsCompactOperator (projection n a) := by
  classical
  have hcompact (m : ℕ) : IsCompactOperator (average n a m) := by
    let V := Submodule.span ℂ (Set.range (cellIndicator n a m))
    letI : FiniteDimensional ℂ V := cell_span_finiteDimensional n a m
    let A := (average n a m).codRestrict V (fun x =>
      average_range n a m ⟨x, rfl⟩)
    exact (isCompactOperator_of_locallyCompactSpace_dom A).clm_comp V.subtypeL
  apply isCompactOperator_of_tendsto
    (F := fun m : ℕ => (average n a m).comp (projection n a)) (l := Filter.atTop)
  · change Filter.Tendsto _ _ (@nhds _ (inferInstance : NormedAddCommGroup
      (GraphSpace n a →L[ℂ] CubeLp n a)).toUniformSpace.toTopologicalSpace _)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (f := fun m : ℕ => ‖(average n a m).comp (projection n a) - projection n a‖)
      (g := fun m : ℕ => ((n : ℝ) + 1) * (2 * a / (m : ℝ)))
      (Filter.Eventually.of_forall (fun m => ContinuousLinearMap.opNorm_nonneg _))
      (Filter.eventually_atTop.2 ⟨1, fun m hm => ?_⟩) ?_
    · have hrev : ‖(average n a m).comp (projection n a) - projection n a‖ =
          ‖projection n a - (average n a m).comp (projection n a)‖ := by
        rw [← ContinuousLinearMap.opNorm_neg]
        congr 1
        abel
      rw [hrev]
      exact projection_average_error n hn a ha m hm
    · simpa using ((tendsto_const_div_atTop_nhds_zero_nat (2 * a)).const_mul ((n : ℝ) + 1))
  · exact Filter.Eventually.of_forall (fun m =>
      (hcompact m).comp_clm (projection n a))

end KPCubeGraphRellich
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.GradientForms.CutoffJetBounds
section








noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology
namespace DedekindZetaZeroFree.KPContActualFormLocalRestrictionCompact
attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU
open KPContActualFixedHaarCoreLocalizers KPContSectorLineL2Isometry
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
variable (hR : R.adelicHaar = μG)
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
variable (K : Set (X_U F ζ hζ U)) (hK : IsCompact K)

theorem actual_cutoff_value_bound (A : Localizers F ζ hζ U R P H K hK) (i : Fin A.count) (x : KPCoreChartLocalizers.E (A.chart i).n) :
    ‖A.cutoff i x‖ ≤ A.derivativeBound i 0 := by
  by_cases hx : x ∈ tsupport (A.cutoff i)
  · simpa only [norm_iteratedFDeriv_zero] using A.derivative_bounds i 0 x hx
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact A.nonnegative_derivativeBound i 0

theorem actual_cutoff_firstDerivative_bound (A : Localizers F ζ hζ U R P H K hK) (i : Fin A.count) (r : Fin (A.chart i).n)
    (x : KPCoreChartLocalizers.E (A.chart i).n) :
    ‖fderiv ℝ (A.cutoff i) x (EuclideanSpace.basisFun (Fin (A.chart i).n) ℝ r)‖ ≤
      A.derivativeBound i 1 := by
  by_cases hx : x ∈ tsupport (A.cutoff i)
  · have hb : ‖fderiv ℝ (A.cutoff i) x‖ ≤ A.derivativeBound i 1 := by
      simpa only [norm_iteratedFDeriv_one] using A.derivative_bounds i 1 x hx
    calc
      _ ≤ ‖fderiv ℝ (A.cutoff i) x‖ *
          ‖EuclideanSpace.basisFun (Fin (A.chart i).n) ℝ r‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (A.cutoff i) x‖ := by
        rw [(EuclideanSpace.basisFun (Fin (A.chart i).n) ℝ).orthonormal.norm_eq_one r,
          mul_one]
      _ ≤ _ := hb
  · simp only [fderiv_of_notMem_tsupport ℝ hx, zero_apply, norm_zero]
    exact A.nonnegative_derivativeBound i 1

include μG hμG hR realization in

theorem actual_coefficient_coordinateDerivative (A : Localizers F ζ hζ U R P H K hK) (i : Fin A.count)
    (f : KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H)
    (r : Fin (A.chart i).n) (x : KPCoreChartLocalizers.E (A.chart i).n) :
    KPCubeAverage.coordinateDerivative (A.chart i).n
      (actualLocalCoefficient F ζ hζ U R P H K hK A i f) r x =
      (A.cutoff i x : ℂ) * KPCubeAverage.coordinateDerivative (A.chart i).n
        (fun y => (KPContActualSectorSmoothTestModules.scalarSections f (A.chart i).component).val ((A.chart i).coordinates y))
        r x + (KPContActualSectorSmoothTestModules.scalarSections f (A.chart i).component).val ((A.chart i).coordinates x) *
          (fderiv ℝ (A.cutoff i) x
            (EuclideanSpace.basisFun (Fin (A.chart i).n) ℝ r) : ℂ) := by
  have hs := (kp_cont_actual_sector_smooth_test_modules F ζ hζ μG hμG U R hR P H realization).scalar_smooth f
  have hc := (A.smooth_cutoff i).differentiable (by simp)
  have hcast : fderiv ℝ (fun y => (A.cutoff i y : ℂ)) x =
      Complex.ofRealCLM.comp (fderiv ℝ (A.cutoff i) x) := by
    simpa only [ContinuousLinearMap.fderiv, Function.comp_def, Complex.ofRealCLM_apply] using
      fderiv_comp x Complex.ofRealCLM.differentiableAt (hc x)
  by_cases hx : x ∈ tsupport (A.cutoff i)
  · have he : x ∈ (A.chart i).extendedDomain :=
      (A.chart i).closed_ball_in_extension (subset_closure (A.support_cutoff i hx))
    have hcoord := (A.chart i).smooth_coordinates.contDiffAt
      ((A.chart i).open_extendedDomain.mem_nhds he)
    have hs' := (hs (A.chart i).component).contDiffAt.comp x hcoord
    unfold KPCubeAverage.coordinateDerivative actualLocalCoefficient
    have hc' : DifferentiableAt ℝ (fun y => (A.cutoff i y : ℂ)) x := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
        (Complex.ofRealCLM.differentiable.comp hc) x
    have hs'' : DifferentiableAt ℝ
        (fun y => (KPContActualSectorSmoothTestModules.scalarSections f (A.chart i).component).val ((A.chart i).coordinates y)) x := by
      simpa only [Function.comp_def] using hs'.differentiableAt (by simp)
    have hfun : ((fun y => (A.cutoff i y : ℂ)) *
        (fun y => (KPContActualSectorSmoothTestModules.scalarSections f (A.chart i).component).val ((A.chart i).coordinates y))) =
        (fun y => (A.cutoff i y : ℂ) * (KPContActualSectorSmoothTestModules.scalarSections f (A.chart i).component).val ((A.chart i).coordinates y)) := by
      funext y
      rfl
    have hp := congrArg (fun L => L (EuclideanSpace.basisFun (Fin (A.chart i).n) ℝ r))
      (fderiv_mul hc' hs'')
    rw [hfun] at hp
    simpa only [Pi.mul_apply, hcast, add_apply,
      smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul] using hp
  · have hz : x ∉ tsupport (actualLocalCoefficient F ζ hζ U R P H K hK A i f) := by
      intro h
      apply hx
      have hsub : Function.support (actualLocalCoefficient F ζ hζ U R P H K hK A i f) ⊆
          Function.support (A.cutoff i) := by
        intro y hy
        contrapose! hy
        simp only [Function.mem_support, not_not] at hy ⊢
        simp [actualLocalCoefficient, hy]
      exact closure_mono hsub h
    simp only [KPCubeAverage.coordinateDerivative, fderiv_of_notMem_tsupport ℝ hz,
      zero_apply, image_eq_zero_of_notMem_tsupport hx,
      Complex.ofReal_zero, zero_mul, fderiv_of_notMem_tsupport ℝ hx, mul_zero, add_zero]

include μG hμG hR realization in

theorem actual_coefficient_coordinateDerivative_sq_le (A : Localizers F ζ hζ U R P H K hK) (i : Fin A.count)
    (f : KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H)
    (r : Fin (A.chart i).n) (x : KPCoreChartLocalizers.E (A.chart i).n) :
    ‖KPCubeAverage.coordinateDerivative (A.chart i).n
      (actualLocalCoefficient F ζ hζ U R P H K hK A i f) r x‖ ^ 2 ≤
      2 * (A.derivativeBound i 0 ^ 2 *
        ‖KPCubeAverage.coordinateDerivative (A.chart i).n
          (fun y => (KPContActualSectorSmoothTestModules.scalarSections f (A.chart i).component).val ((A.chart i).coordinates y))
          r x‖ ^ 2 + A.derivativeBound i 1 ^ 2 *
        ‖(KPContActualSectorSmoothTestModules.scalarSections f (A.chart i).component).val ((A.chart i).coordinates x)‖ ^ 2) := by
  rw [actual_coefficient_coordinateDerivative F ζ hζ U R P H μG hμG hR realization K hK A i f r x]
  have hvalue := actual_cutoff_value_bound F ζ hζ U R P H K hK A i x
  have hderiv := actual_cutoff_firstDerivative_bound F ζ hζ U R P H K hK A i r x
  have hvalue2 := pow_le_pow_left₀ (norm_nonneg _) hvalue 2
  have hderiv2 := pow_le_pow_left₀ (norm_nonneg _) hderiv 2
  have ha := norm_add_le
    ((A.cutoff i x : ℂ) * KPCubeAverage.coordinateDerivative (A.chart i).n
      (fun y => (KPContActualSectorSmoothTestModules.scalarSections f (A.chart i).component).val ((A.chart i).coordinates y)) r x)
    ((KPContActualSectorSmoothTestModules.scalarSections f (A.chart i).component).val ((A.chart i).coordinates x) *
      (fderiv ℝ (A.cutoff i) x (EuclideanSpace.basisFun (Fin (A.chart i).n) ℝ r) : ℂ))
  calc
    _ ≤ (‖(A.cutoff i x : ℂ) * KPCubeAverage.coordinateDerivative (A.chart i).n
          (fun y => (KPContActualSectorSmoothTestModules.scalarSections f (A.chart i).component).val ((A.chart i).coordinates y)) r x‖ +
        ‖(KPContActualSectorSmoothTestModules.scalarSections f (A.chart i).component).val ((A.chart i).coordinates x) *
          (fderiv ℝ (A.cutoff i) x (EuclideanSpace.basisFun (Fin (A.chart i).n) ℝ r) : ℂ)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ha 2
    _ ≤ 2 * (‖(A.cutoff i x : ℂ) * KPCubeAverage.coordinateDerivative (A.chart i).n
          (fun y => (KPContActualSectorSmoothTestModules.scalarSections f (A.chart i).component).val ((A.chart i).coordinates y)) r x‖ ^ 2 +
        ‖(KPContActualSectorSmoothTestModules.scalarSections f (A.chart i).component).val ((A.chart i).coordinates x) *
          (fderiv ℝ (A.cutoff i) x (EuclideanSpace.basisFun (Fin (A.chart i).n) ℝ r) : ℂ)‖ ^ 2) :=
      add_sq_le
    _ ≤ _ := by
      simp only [norm_mul, Complex.norm_real, mul_pow]
      have hb0 := mul_le_mul_of_nonneg_right hvalue2
        (sq_nonneg (‖KPCubeAverage.coordinateDerivative (A.chart i).n
          (fun y => (KPContActualSectorSmoothTestModules.scalarSections f (A.chart i).component).val ((A.chart i).coordinates y)) r x‖))
      have hb1 := mul_le_mul_of_nonneg_left hderiv2
        (sq_nonneg (‖(KPContActualSectorSmoothTestModules.scalarSections f (A.chart i).component).val ((A.chart i).coordinates x)‖))
      nlinarith

include μG hμG hR realization in

theorem actual_coefficient_energy_bound (A : Localizers F ζ hζ U R P H K hK) (i : Fin A.count)
    (f : KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H)
    (x : KPCoreChartLocalizers.E (A.chart i).n) :
    ‖actualLocalCoefficient F ζ hζ U R P H K hK A i f x‖ ^ 2 +
      ∑ r : Fin (A.chart i).n, ‖KPCubeAverage.coordinateDerivative (A.chart i).n
        (actualLocalCoefficient F ζ hζ U R P H K hK A i f) r x‖ ^ 2 ≤
      (A.derivativeBound i 0 ^ 2 + 2 * (A.chart i).n * A.derivativeBound i 1 ^ 2) *
        ‖(KPContActualSectorSmoothTestModules.scalarSections f (A.chart i).component).val ((A.chart i).coordinates x)‖ ^ 2 +
      2 * A.derivativeBound i 0 ^ 2 *
        ∑ r : Fin (A.chart i).n, ‖KPCubeAverage.coordinateDerivative (A.chart i).n
          (fun y => (KPContActualSectorSmoothTestModules.scalarSections f (A.chart i).component).val ((A.chart i).coordinates y))
          r x‖ ^ 2 := by
  have hv : ‖actualLocalCoefficient F ζ hζ U R P H K hK A i f x‖ ^ 2 ≤
      A.derivativeBound i 0 ^ 2 *
        ‖(KPContActualSectorSmoothTestModules.scalarSections f (A.chart i).component).val ((A.chart i).coordinates x)‖ ^ 2 := by
    simp only [actualLocalCoefficient, norm_mul, Complex.norm_real, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (actual_cutoff_value_bound F ζ hζ U R P H K hK A i x) 2)
      (sq_nonneg _)
  have hg := Finset.sum_le_sum (s := Finset.univ)
    (fun r _ => actual_coefficient_coordinateDerivative_sq_le F ζ hζ U R P H μG hμG hR realization K hK A i f r x)
  have ht := add_le_add hv hg
  calc
    _ ≤ _ := ht
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

theorem actual_chart_complex_ellipticity (A : Localizers F ζ hζ U R P H K hK) (i : Fin A.count)
    (x : KPCoreChartLocalizers.E (A.chart i).n)
    (hx : x ∈ tsupport (A.cutoff i))
    (η : Fin (A.chart i).n → ℂ) :
    A.ellipticity i * (∑ j, ‖η j‖ ^ 2) ≤
      ∑ j, ∑ k, (A.chart i).energyMatrix F ζ hζ H.totallyComplex U x j k *
        ((η j).re * (η k).re + (η j).im * (η k).im) := by
  have hr := (A.metric_bounds i x hx (WithLp.toLp 2 (fun j => (η j).re))).1
  have hi := (A.metric_bounds i x hx (WithLp.toLp 2 (fun j => (η j).im))).1
  rw [EuclideanSpace.real_norm_sq_eq] at hr hi
  simp only [WithLp.ofLp_toLp] at hr hi
  calc
    _ = A.ellipticity i * (∑ j, (η j).re ^ 2) +
        A.ellipticity i * (∑ j, (η j).im ^ 2) := by
      simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        ← sq, Finset.sum_add_distrib, mul_add]
    _ ≤ _ := add_le_add hr hi
    _ = _ := by
      simp_rw [mul_add, Finset.sum_add_distrib, mul_assoc]
include μG hμG hR realization in
theorem actual_chart_coordinateDerivative_chain_rule (A : Localizers F ζ hζ U R P H K hK) (i : Fin A.count)
    (f : KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H)
    (r : Fin (A.chart i).n) (x : KPCoreChartLocalizers.E (A.chart i).n)
    (hx : x ∈ (A.chart i).extendedDomain) :
    KPCubeAverage.coordinateDerivative (A.chart i).n
      (fun y => (KPContActualSectorSmoothTestModules.scalarSections f (A.chart i).component).val ((A.chart i).coordinates y)) r x =
      fderiv ℝ (fun z => (KPContActualSectorSmoothTestModules.scalarSections f (A.chart i).component).val z)
        ((A.chart i).coordinates x)
        (fderiv ℝ (A.chart i).coordinates x
          (EuclideanSpace.basisFun (Fin (A.chart i).n) ℝ r)) := by
  have hs := (kp_cont_actual_sector_smooth_test_modules F ζ hζ μG hμG U R hR P H realization).scalar_smooth f
  have hcoord := ((A.chart i).smooth_coordinates.contDiffAt
    ((A.chart i).open_extendedDomain.mem_nhds hx)).differentiableAt (by simp)
  exact congrArg (fun L : KPCoreChartLocalizers.E (A.chart i).n →L[ℝ] ℂ =>
    L (EuclideanSpace.basisFun (Fin (A.chart i).n) ℝ r))
    (fderiv_comp x ((hs (A.chart i).component).differentiable (by simp) _)
      hcoord)

theorem actual_chart_coordinate_derivative_injective (A : Localizers F ζ hζ U R P H K hK) (i : Fin A.count)
    (x : KPCoreChartLocalizers.E (A.chart i).n)
    (hx : x ∈ (A.chart i).extendedDomain) :
    Function.Injective (fderiv ℝ (A.chart i).coordinates x) := by
  obtain ⟨inv, hinv, hleft⟩ := (A.chart i).smooth_inverse
  have hcoord := ((A.chart i).smooth_coordinates.contDiffAt
    ((A.chart i).open_extendedDomain.mem_nhds hx)).differentiableAt (by simp)
  have hinvd := (hinv.contDiffAt ((A.chart i).coordinates_open.mem_nhds
    ⟨x, hx, rfl⟩)).differentiableAt (by simp)
  have heq : (inv ∘ (A.chart i).coordinates) =ᶠ[nhds x] id := by
    filter_upwards [(A.chart i).open_extendedDomain.mem_nhds hx] with y hy
    exact hleft y hy
  have hd : (fderiv ℝ inv ((A.chart i).coordinates x)).comp
      (fderiv ℝ (A.chart i).coordinates x) = ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp x hinvd hcoord, heq.fderiv_eq, fderiv_id]
  intro a b hab
  have hh := congrArg (fderiv ℝ inv ((A.chart i).coordinates x)) hab
  have ha := congrArg (fun L : KPCoreChartLocalizers.E (A.chart i).n →L[ℝ]
    KPCoreChartLocalizers.E (A.chart i).n => L a) hd
  have hb := congrArg (fun L : KPCoreChartLocalizers.E (A.chart i).n →L[ℝ]
    KPCoreChartLocalizers.E (A.chart i).n => L b) hd
  exact ha.symm.trans (hh.trans hb)

namespace ActualChartEnergyGeometry
open HyperbolicChart Matrix
open scoped Matrix
 def arch (d : ℕ) (p : Space d) : KPArch.Space d :=
  fun i => (⟨p (i,0), p (i,1)⟩, p (i,2))
 def real (d : ℕ) (p : KPArch.Space d) : Space d :=
  WithLp.toLp 2 (fun ik => ![(p ik.1).1.re, (p ik.1).1.im, (p ik.1).2] ik.2)
 def archL (d : ℕ) : Space d →L[ℝ] KPArch.Space d :=
  LinearMap.toContinuousLinearMap {
    toFun := arch d
    map_add' := by intro x y; ext i <;> simp [arch, Complex.add_re, Complex.add_im]; rfl
    map_smul' := by intro a x; ext i : 1; apply Prod.ext <;> simp [arch, Complex.real_smul]; apply Complex.ext <;> simp }
 def realL (d : ℕ) : KPArch.Space d →L[ℝ] Space d :=
  LinearMap.toContinuousLinearMap {
    toFun := real d
    map_add' := by
      intro x y; ext ⟨i,k⟩; fin_cases k <;> simp [real]
    map_smul' := by
      intro a x; ext ⟨i,k⟩; fin_cases k <;> simp [real, Complex.real_smul] }

private lemma arch_real' (d : ℕ) (x : KPArch.Space d) : arch d (real d x) = x := by
  ext i <;> simp [real, arch]
 def scaleL (d : ℕ) (w : Fin d × Fin 3 → ℝ) : Space d →L[ℝ] Space d :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 (fun j => w j * x j)
    map_add' := by intro x y; ext j; simp [mul_add]
    map_smul' := by intro a x; ext j; simp; ring }
private lemma scaleL_apply (d : ℕ) (w : Fin d × Fin 3 → ℝ) (z : Space d) (j) :
    scaleL d w z j = w j * z j := rfl
 def frame (d : ℕ) (x : Space d) : Space d →L[ℝ] Space d :=
  scaleL d (fun j => if j.2 = 2 then 1 else Real.exp (x (j.1, 2)))
 def unframe (d : ℕ) (x : Space d) : Space d →L[ℝ] Space d :=
  scaleL d (fun j => if j.2 = 2 then 1 else (Real.exp (x (j.1, 2)))⁻¹)
private lemma frame_unframe (d : ℕ) (x z : Space d) : frame d x (unframe d x z) = z := by
  ext j
  simp only [frame, unframe, scaleL_apply]
  split_ifs <;> simp [Real.exp_ne_zero, ← mul_assoc]
private lemma metric_frame (d : ℕ) (x z : Space d) :
    KPArch.metric d (arch d x) (arch d (frame d x z)) = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp only [KPArch.metric, KPArch.height, arch, frame, scaleL_apply,
    Fin.sum_univ_three, Fin.reduceEq, ite_true, ite_false, one_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  field_simp
private lemma metric_unframe (d : ℕ) (x z : Space d) :
    ‖unframe d x z‖ ^ 2 = KPArch.metric d (arch d x) (arch d z) := by
  rw [← metric_frame d x (unframe d x z), frame_unframe]
private lemma frame_basis (d : ℕ) (x : Space d) (i : Fin d) (k : Fin 3) :
    frame d x (EuclideanSpace.basisFun (Fin d × Fin 3) ℝ (i,k)) =
      (if k = 2 then 1 else Real.exp (x (i,2))) • coordinateVector d i k := by
  ext j
  simp only [frame, scaleL_apply, EuclideanSpace.basisFun_apply,
    PiLp.single_apply, coordinateVector, PiLp.smul_apply,
    WithLp.ofLp_toLp, smul_eq_mul]
  by_cases h : j = (i,k)
  · subst j; simp
  · simp [h, Ne.symm h]
private theorem differential_sum (d : ℕ) (g : Space d → ℂ) (x : Space d) :
    (∑ i, ∑ k, ‖differential d g x i k‖ ^ 2) =
      ∑ j, ‖fderiv ℝ g x (frame d x (EuclideanSpace.basisFun (Fin d × Fin 3) ℝ j))‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Fin.sum_univ_three, differential, frame_basis, Fin.reduceEq,
    ite_true, ite_false, one_smul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, coordinateDerivative, map_smul,
    Complex.real_smul, Complex.ofReal_one, one_mul]
  simp
  ring

private theorem pullback_metric (d n : ℕ) (y : Space d)
    (J : EuclideanSpace ℝ (Fin n) →L[ℝ] KPArch.Space d) :
    let T := (unframe d y).comp ((realL d).comp J)
    let B : Matrix (Fin d × Fin 3) (Fin n) ℝ :=
      fun k r => T (EuclideanSpace.basisFun (Fin n) ℝ r) k
    (fun j k => (KPArch.metric d (arch d y) (J (EuclideanSpace.single j 1 + EuclideanSpace.single k 1)) -
      KPArch.metric d (arch d y) (J (EuclideanSpace.single j 1)) -
      KPArch.metric d (arch d y) (J (EuclideanSpace.single k 1))) / 2) = B.transpose * B := by
  dsimp
  ext j k
  have hm (z : KPArch.Space d) : KPArch.metric d (arch d y) z =
      ‖unframe d y (real d z)‖ ^ 2 := by
    rw [metric_unframe, arch_real']
  simp only [hm]
  change (‖(unframe d y) ((realL d) (J (_ + _)))‖ ^ 2 -
    ‖(unframe d y) ((realL d) (J _))‖ ^ 2 -
    ‖(unframe d y) ((realL d) (J _))‖ ^ 2) / 2 = _
  simp only [map_add]
  rw [norm_add_sq_real]
  simp only [mul_apply, transpose_apply, ContinuousLinearMap.comp_apply,
    EuclideanSpace.basisFun_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  change (_ + 2 * (∑ z : Fin d × Fin 3,
    ((unframe d y) ((realL d) (J (EuclideanSpace.single k 1)))) z *
    ((unframe d y) ((realL d) (J (EuclideanSpace.single j 1)))) z) + _ - _ - _) / 2 =
    ∑ z : Fin d × Fin 3,
    ((unframe d y) ((realL d) (J (EuclideanSpace.single j 1)))) z *
    ((unframe d y) ((realL d) (J (EuclideanSpace.single k 1)))) z
  rw [show (∑ z, ((unframe d y) ((realL d) (J (EuclideanSpace.single k 1)))) z *
    ((unframe d y) ((realL d) (J (EuclideanSpace.single j 1)))) z) =
    ∑ z, ((unframe d y) ((realL d) (J (EuclideanSpace.single j 1)))) z *
    ((unframe d y) ((realL d) (J (EuclideanSpace.single k 1)))) z by
      apply Finset.sum_congr rfl; intro z hz; ring]
  ring

private theorem unframe_injective (d : ℕ) (y : Space d) : Function.Injective (unframe d y) := by
  intro a b hab
  have hh := congrArg (frame d y) hab
  simpa only [frame_unframe] using hh
private theorem realL_injective (d : ℕ) : Function.Injective (realL d) := by
  intro a b hab
  change real d a = real d b at hab
  have hh := congrArg (arch d) hab
  simpa only [arch_real'] using hh

set_option maxHeartbeats 1600000 in
 include μG hμG hR realization in
set_option maxHeartbeats 1600000 in
theorem actual_chart_derivative_pointwise_bound (A : Localizers F ζ hζ U R P H K hK) (i : Fin A.count)
      (f : KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H)
      (x : KPCoreChartLocalizers.E (A.chart i).n)
      (hx : x ∈ tsupport (A.cutoff i)) :
    A.ellipticity i * (∑ r : Fin (A.chart i).n,
        ‖KPCubeAverage.coordinateDerivative (A.chart i).n
          (fun y => (KPContActualSectorSmoothTestModules.scalarSections f (A.chart i).component).val ((A.chart i).coordinates y)) r x‖ ^ 2) ≤
        ∑ ik : Fin (KPCuspLogShape.dimension F) × Fin 3,
          ‖differential (KPCuspLogShape.dimension F)
            (fun p => (KPContActualSectorSmoothTestModules.scalarSections f (A.chart i).component).val (KPCuspCutoffGraph.toArch F p))
            (KPCuspCutoffGraph.fromArch F ((A.chart i).coordinates x)) ik.1 ik.2‖ ^ 2 := by
  have hs := (kp_cont_actual_sector_smooth_test_modules F ζ hζ μG hμG U R hR P H realization).scalar_smooth f
  let C := A.chart i
  let d := KPCuspLogShape.dimension F
  let z := C.coordinates x
  let y := real d z
  let J := fderiv ℝ C.coordinates x
  let T := (unframe d y).comp ((realL d).comp J)
  let L := (fderiv ℝ (fun z => (KPContActualSectorSmoothTestModules.scalarSections f C.component).val z) z).comp
    ((archL d).comp (frame d y))
  let B : Matrix (Fin d × Fin 3) (Fin C.n) ℝ := fun k r => T (EuclideanSpace.basisFun (Fin C.n) ℝ r) k
  have hT : Function.Injective T :=
    (unframe_injective d y).comp ((realL_injective d).comp
      (actual_chart_coordinate_derivative_injective F ζ hζ U R P H K hK A i x (C.closed_ball_in_extension (subset_closure (A.support_cutoff i hx)))))
  have hM : C.metricMatrix F ζ hζ H.totallyComplex U x = B.transpose * B := by
    have hh := pullback_metric d C.n y J
    dsimp only at hh
    rw [arch_real'] at hh
    exact hh
  have hchain (r : Fin C.n) :
      KPCubeAverage.coordinateDerivative C.n
        (fun y => (KPContActualSectorSmoothTestModules.scalarSections f C.component).val (C.coordinates y)) r x =
        L (T (EuclideanSpace.basisFun (Fin C.n) ℝ r)) := by
    rw [actual_chart_coordinateDerivative_chain_rule F ζ hζ U R P H μG hμG hR realization K hK A i f r x (C.closed_ball_in_extension (subset_closure (A.support_cutoff i hx)))]
    change _ = fderiv ℝ _ z (arch d (frame d y (unframe d y (real d (J _)))))
    rw [frame_unframe, arch_real']
  have he := actual_chart_complex_ellipticity F ζ hζ U R P H K hK A i x hx
    (fun r => L (T (EuclideanSpace.basisFun (Fin C.n) ℝ r)))
  simp_rw [← hchain] at he
  refine he.trans ?_
  simp_rw [hchain, ← Complex.reCLM_apply, ← Complex.imCLM_apply, ← ContinuousLinearMap.comp_apply]
  simp only [mul_add, Finset.sum_add_distrib]
  have hb1 := KPLocalizedFormGraph.ChartEnergyGeometry.jacobian_bound T hT (Complex.reCLM.comp L)
  have hb2 := KPLocalizedFormGraph.ChartEnergyGeometry.jacobian_bound T hT (Complex.imCLM.comp L)
  have hb := add_le_add hb1 hb2
  have hsum : (∑ r, ((Complex.reCLM.comp L) (EuclideanSpace.basisFun (Fin d × Fin 3) ℝ r)) ^ 2) +
      (∑ r, ((Complex.imCLM.comp L) (EuclideanSpace.basisFun (Fin d × Fin 3) ℝ r)) ^ 2) =
      ∑ r, ‖L (EuclideanSpace.basisFun (Fin d × Fin 3) ℝ r)‖ ^ 2 := by
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, Finset.sum_add_distrib]
  rw [hsum] at hb
  have hdf : fderiv ℝ (fun p : Space d => (KPContActualSectorSmoothTestModules.scalarSections f C.component).val (arch d p)) y =
      (fderiv ℝ (fun z => (KPContActualSectorSmoothTestModules.scalarSections f C.component).val z) z).comp (archL d) := by
    have hh := ((hs C.component).differentiable (by simp) z).hasFDerivAt.comp y (archL d).hasFDerivAt
    change HasFDerivAt (fun p : Space d => (KPContActualSectorSmoothTestModules.scalarSections f C.component).val (arch d p))
      ((fderiv ℝ (fun z => (KPContActualSectorSmoothTestModules.scalarSections f C.component).val z) (arch d y)).comp (archL d)) y at hh
    simpa only [arch_real', y, z] using hh.fderiv
  rw [show (∑ ik : Fin d × Fin 3,
      ‖differential d (fun p => (KPContActualSectorSmoothTestModules.scalarSections f C.component).val (KPCuspCutoffGraph.toArch F p))
        (KPCuspCutoffGraph.fromArch F z) ik.1 ik.2‖ ^ 2) =
      ∑ r, ‖L (EuclideanSpace.basisFun (Fin d × Fin 3) ℝ r)‖ ^ 2 by
    rw [Fintype.sum_prod_type]
    change (∑ i, ∑ k, ‖differential d (fun p => (KPContActualSectorSmoothTestModules.scalarSections f C.component).val (arch d p)) y i k‖ ^ 2) = _
    rw [differential_sum, hdf]
    rfl]
  dsimp only at hb
  have hM' : (A.chart i).metricMatrix F ζ hζ H.totallyComplex U x = B.transpose * B := hM
  simp only [KPCoreChartLocalizers.Chart.energyMatrix, hM', ContinuousLinearMap.comp_apply]
  simp only [dotProduct, mulVec, Finset.mul_sum] at hb
  convert hb using 1
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j hj <;>
    apply Finset.sum_congr rfl <;> intro k hk <;>
    simp only [ContinuousLinearMap.comp_apply, B] <;> ring

end ActualChartEnergyGeometry

namespace ActualChartCotangentBinding
open KPContActualCotangentCountableShrinking KPContSectorPhaseComponentCharts
open KPContSectorSmoothFramesSupport KPContCotangentActualOverlap
open KPContCotangentOverlapRationalBranches KPContCotangentActualGenuineTwistIsotropy
open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContActualCotangentMeasurableFamilies

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

private theorem bounds_shrink_at (i : Fin (H.atlas U).componentCount) (p : KPCuspGenuineMonodromy.SymmetricSpace F) :
    ∃ C : ShrunkChart F ζ hζ U R P H, C.component = i ∧ C.center = p ∧ p ∈ C.domain := by
  let O := Classical.choice (orbifoldChart_exists F ζ hζ U R P H i p)
  let : Finite (MulAction.stabilizer (Component F ζ hζ U R P H i) p) :=
    chart_stabilizer_finite F ζ hζ U R P H i p O
  let := Fintype.ofFinite (MulAction.stabilizer (Component F ζ hζ U R P H i) p)
  obtain ⟨W,hWo,hpW,hWsub,hWc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := p)) O.isOpen (Set.singleton_subset_iff.mpr O.center_mem)
  let V := ⋂ g : MulAction.stabilizer (Component F ζ hζ U R P H i) p,
    (fun x : KPCuspGenuineMonodromy.SymmetricSpace F => (g.val : KPCuspArithmetic.PGL2 F) • x) ⁻¹' W
  have hopen : IsOpen V := isOpen_iInter_of_finite fun g =>
    hWo.preimage (KPCuspSiegel.continuous_action F g.val.val)
  have hsub : V ⊆ W := by
    intro x hx
    simpa using Set.mem_iInter.mp hx (1 : MulAction.stabilizer (Component F ζ hζ U R P H i) p)
  have hp : p ∈ V := by
    apply Set.mem_iInter.mpr; intro g
    change g.val • p ∈ W
    rw [MulAction.mem_stabilizer_iff.mp g.property]
    exact hpW (Set.mem_singleton p)
  refine ⟨⟨i,p,O,V,hopen,hWc.of_isClosed_subset isClosed_closure (closure_mono hsub),
    (closure_mono hsub).trans hWsub,?_⟩,rfl,rfl,hp⟩
  intro g
  ext x; constructor
  · rintro ⟨y,hy,rfl⟩
    apply Set.mem_iInter.mpr; intro h
    simpa only [Set.mem_preimage, Subgroup.coe_mul, ← mul_smul] using Set.mem_iInter.mp hy (h*g)
  · intro hx
    refine ⟨(g.val : KPCuspArithmetic.PGL2 F)⁻¹ • x,?_, smul_inv_smul _ _⟩
    apply Set.mem_iInter.mpr; intro h
    simpa only [Set.mem_preimage, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_smul]
      using Set.mem_iInter.mp hx (h*g⁻¹)

theorem actual_pairing_at_arch (f : S_U F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (y : KPCuspGenuineMonodromy.SymmetricSpace F) :
    (∑ j : Fin (d F), ∑ k : Fin 3,
      ‖HyperbolicChart.differential (d F)
        (fun x => (scalarSections f i).val (labeledA (placeEquiv F ζ hζ) x))
        (labeledAInv (placeEquiv F ζ hζ) y) j k‖ ^ 2) =
    (∑ j : Fin (d F), KPContActualSectorFriedrichsSynthesis.placePair (D_U f) (D_U f) j
      ((H.atlas U).components ⟨i, Quotient.mk _ y⟩)).re := by
  obtain ⟨a, hi, hcenter, hy⟩ := bounds_shrink_at (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H) i y
  let x := labeledAInv (placeEquiv F ζ hζ) y
  have hA : labeledA (placeEquiv F ζ hζ) x = y := by
    funext k
    simp [x, labeledA, labeledAInv]
  have hx : x ∈ omega a := by
    change labeledA (placeEquiv F ζ hζ) x ∈ a.domain
    rw [hA]; exact hy
  have hq : q a x = (H.atlas U).components ⟨i, Quotient.mk _ y⟩ := by
    rw [(H.atlas U).components_formula]
    change KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component)
      (Quotient.mk _ (labeledA (placeEquiv F ζ hζ) x)) = _
    rw [hA, hi]
  have hopen : IsOpen (omega a) := by
    apply a.domain_open.preimage
    apply continuous_pi
    intro k
    exact (continuous_apply _).comp (CotangentLogCoframe.A (d F)).continuous
  have hsec : sectionFields (scalarSections f) = f.val :=
    (Classical.choose_spec (scalar_gluing f)).1.2.2
  have hgerm : liftExtension a (f.val a) =ᶠ[𝓝 x]
      (fun z => (scalarSections f i).val (labeledA (placeEquiv F ζ hζ) z)) := by
    filter_upwards [hopen.mem_nhds hx] with z hz
    rw [liftExtension, dite_eq_left hz, ← hsec]
    simp only [sectionFields, LiftedChart.coefficient, isotropyChart, ChartKind.representative,
      map_one, Units.val_one, one_mul, one_smul]
    rw [hi]
  have hcoeff : ∀ j k, coefficient (D_U f).val a ⟨x, hx⟩ (j,k) =
      HyperbolicChart.differential (d F)
        (fun z => (scalarSections f i).val (labeledA (placeEquiv F ζ hζ) z)) x j k := by
    intro j k
    change (CotangentLogCoframe.j (d F)
      (HyperbolicChart.differential (d F) (liftExtension a (f.val a)) x)) (j,k) = _
    rw [CotangentLogCoframe.j_apply]
    fin_cases k <;> simp only [HyperbolicChart.differential,
      HyperbolicChart.coordinateDerivative, hgerm.fderiv_eq]
  rw [← hq]
  simp only [KPContActualSectorFriedrichsSynthesis.placePair_chart F ζ hζ U R P H
    (D_U f) (D_U f) _ a ⟨x,hx⟩, hcoeff, inner_self_eq_norm_sq_to_K]
  simp [x, ← Complex.ofReal_pow]

end ActualChartCotangentBinding

private theorem actual_chart_base_measurable (A : Localizers F ζ hζ U R P H K hK) (i : Fin A.count) : AEMeasurable ((A.chart i).toBase F ζ hζ H.totallyComplex U)
    (volume.restrict (Metric.ball 0 (A.chart i).radius)) := by
  letI : BorelSpace (KPCoreChartLocalizers.X F ζ hζ U) := ⟨rfl⟩
  apply aemeasurable_restrict_of_measurable_subtype measurableSet_ball
  apply Continuous.measurable
  have hc := (A.chart i).smooth_coordinates.continuousOn.mono
    (Set.Subset.trans subset_closure (A.chart i).closed_ball_in_extension)
  have hcc := continuousOn_iff_continuous_restrict.mp hc
  have hq : Continuous (fun z : KPFiniteCuspAtlas.SymmetricSpace F =>
      (Quotient.mk _ (z, (H.atlas U).representative (A.chart i).component) : KPCoreChartLocalizers.X F ζ hζ U)) :=
    continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)
  convert hq.comp hcc using 1
  rfl
private theorem actual_chart_weight_measurable (A : Localizers F ζ hζ U R P H K hK) (i : Fin A.count) : AEMeasurable (fun x => ENNReal.ofReal (actualWeight F ζ hζ U R P H (A.chart i) x))
    (volume.restrict (Metric.ball 0 (A.chart i).radius)) := by
  apply aemeasurable_restrict_of_measurable_subtype measurableSet_ball
  exact (ENNReal.continuous_ofReal.comp
    (continuousOn_iff_continuous_restrict.mp (continuousOn_const.mul ((A.chart i).smooth_weight.continuousOn.mono
      (Set.Subset.trans subset_closure (A.chart i).closed_ball_in_extension))))).measurable

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

theorem actual_chart_energy_transport (A : Localizers F ζ hζ U R P H K hK)
    (i : Fin A.count) (e : X_U F ζ hζ U → ℝ≥0∞)
    (he : AEMeasurable e (muU F ζ hζ U R P)) :
    (∫⁻ x, e ((A.chart i).toBase F ζ hζ H.totallyComplex U x)
      ∂volume.restrict (Metric.ball 0 (A.chart i).radius)) ≤
      ENNReal.ofReal ((Fintype.card ((A.chart i).G F ζ hζ H.totallyComplex U) : ℝ) / A.lower i) *
        ∫⁻ x, e x ∂muU F ζ hζ U R P := by
  let C := A.chart i
  let ν := volume.restrict (Metric.ball (0 : KPCoreChartLocalizers.E C.n) C.radius)
  let w := fun x => ENNReal.ofReal (actualWeight F ζ hζ U R P H C x)
  let b := C.toBase F ζ hζ H.totallyComplex U
  let N : ℝ≥0∞ := Fintype.card (C.G F ζ hζ H.totallyComplex U)
  have hN : N ≠ 0 := by simp [N, Fintype.card_ne_zero]
  have hNt : N ≠ ∞ := by simp [N]
  have hw : AEMeasurable w ν := actual_chart_weight_measurable F ζ hζ U R P H K hK A i
  have hb : AEMeasurable b ν := actual_chart_base_measurable F ζ hζ U R P H K hK A i
  have hb' := hb.mono_ac (withDensity_absolutelyContinuous ν w)
  have hpos : ∀ᵐ x ∂ν, w x ≠ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact (ENNReal.ofReal_pos.mpr ((A.positive_lower i).trans_le
      (A.density_bounds i x (subset_closure hx)).1)).ne'
  have hac : ν ≪ ν.withDensity w := withDensity_absolutelyContinuous' hw hpos
  have hm : Measure.map b (ν.withDensity w) = N • (muU F ζ hζ U R P).restrict
      (C.O F ζ hζ H.totallyComplex U) := by
    rw [← A.chart_measure i, Measure.map_smul _ hb', smul_smul,
      ENNReal.mul_inv_cancel hN hNt, one_smul]
  have hem : AEMeasurable e (Measure.map b (ν.withDensity w)) := by
    rw [hm]
    exact he.restrict.mono_ac Measure.smul_absolutelyContinuous
  have heb' : AEMeasurable (fun x => e (b x)) (ν.withDensity w) :=
    hem.comp_aemeasurable hb'
  have heb : AEMeasurable (fun x => e (b x)) ν := heb'.mono_ac hac
  have hweighted : (∫⁻ x, w x * e (b x) ∂ν) ≤ N * ∫⁻ x, e x ∂muU F ζ hζ U R P := by
    change (∫⁻ x, (w * (fun x => e (b x))) x ∂ν) ≤ _
    rw [← lintegral_withDensity_eq_lintegral_mul₀' hw heb', ← lintegral_map' hem hb',
      hm, lintegral_smul_measure]
    exact mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) N
  have hl : ENNReal.ofReal (A.lower i) ≠ 0 := (ENNReal.ofReal_pos.mpr (A.positive_lower i)).ne'
  have hbound : (∫⁻ x, e (b x) ∂ν) ≤ (ENNReal.ofReal (A.lower i))⁻¹ *
      (N * ∫⁻ x, e x ∂muU F ζ hζ U R P) := by
    calc
      _ ≤ ∫⁻ x, (ENNReal.ofReal (A.lower i))⁻¹ * (w x * e (b x)) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        have hlow : ENNReal.ofReal (A.lower i) ≤ w x := ENNReal.ofReal_le_ofReal
          (A.density_bounds i x (subset_closure hx)).1
        calc
          _ = ((ENNReal.ofReal (A.lower i))⁻¹ * ENNReal.ofReal (A.lower i)) * e (b x) := by
            rw [ENNReal.inv_mul_cancel hl ENNReal.ofReal_ne_top, one_mul]
          _ ≤ _ := by simpa only [mul_assoc] using
            mul_le_mul_left (mul_le_mul_right hlow (ENNReal.ofReal (A.lower i))⁻¹) (e (b x))
      _ = (ENNReal.ofReal (A.lower i))⁻¹ * ∫⁻ x, w x * e (b x) ∂ν :=
        lintegral_const_mul'' _ (hw.mul heb)
      _ ≤ _ := mul_le_mul_right hweighted _
  have hconstant : (ENNReal.ofReal (A.lower i))⁻¹ * N =
      ENNReal.ofReal ((Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ) / A.lower i) := by
    rw [ENNReal.ofReal_div_of_pos (A.positive_lower i), ENNReal.ofReal_natCast, div_eq_mul_inv]
    exact mul_comm _ _
  rw [← mul_assoc, hconstant] at hbound
  exact hbound

namespace ActualChartCotangentBinding
open KPContActualCotangentCountableShrinking KPContCotangentActualOverlap KPContActualCotangentMeasurableFamilies
open KPContActualSectorTestEmbeddings KPContActualSectorSmoothTestModules
open KPContActualSectorTestDifferentialDescent KPContCotangentOverlapRationalBranches

private theorem exists_actual_lift (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    ∃ (a : ActualChart (U := U) (H := H)) (y : omega a), q a y.val = x := by
  let C := KPContActualSectorCotangentL2.chosenCover F ζ hζ U R P H
  have hB := kp_cont_actual_cotangent_borel_refinement F ζ hζ U R P H C
  have hx : x ∈ ⋃ n, KPContActualCotangentBorelRefinement.basePiece C n := by
    rw [hB.covers]
    exact Set.mem_univ x
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  obtain ⟨y, hy⟩ := Set.mem_range.mp (hB.base_subset n hn)
  refine ⟨C.chart n, KPContActualCotangentPieceHilbertSum.coordinates (C.chart n) y, ?_⟩
  have hi : labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) y.val) = y.val := by
    funext k
    simp [labeledA, labeledAInv]
  simpa only [q, KPContActualCotangentCountableShrinking.ShrunkChart.toBase,
    KPContActualCotangentPieceHilbertSum.coordinates, Subtype.coe_mk, hi] using hy

theorem actual_place_sum_normSquare (W : T_U F ζ hζ U R P H) (x : X_U F ζ hζ U) :
    (∑ i : Fin (d F), KPContActualSectorFriedrichsSynthesis.placePair W W i x).re =
      (normSquare W.val x : ℝ) := by
  obtain ⟨a, y, rfl⟩ := exists_actual_lift F ζ hζ U R P H x
  simp only [KPContActualSectorFriedrichsSynthesis.placePair_chart F ζ hζ U R P H,
    normSquare_chart, inner_self_eq_norm_sq_to_K, PiLp.norm_sq_eq_of_L2]
  simp only [map_sum, Complex.ofReal_pow, Complex.ofReal_re, NNReal.coe_pow, coe_nnnorm]
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  simp [← Complex.ofReal_pow]

private theorem coframe_reindex (m n : ℕ) (h : m = n) (g : KPArch.Space n → ℂ)
    (y : KPArch.Space n) :
    (∑ j : Fin m, ∑ k : Fin 3, ‖HyperbolicChart.differential m
      (fun x => g (fun r => CotangentLogCoframe.A m x ((finCongr h).symm r)))
      ((CotangentLogCoframe.A m).symm (fun r => y (finCongr h r))) j k‖ ^ 2) =
    ∑ j : Fin n, ∑ k : Fin 3, ‖HyperbolicChart.differential n
      (fun x => g (fun r => (⟨x (r,0), x (r,1)⟩, x (r,2))))
      (WithLp.toLp 2 (fun r => ![(y r.1).1.re, (y r.1).1.im, (y r.1).2] r.2)) j k‖ ^ 2 := by
  subst n
  have hA : (fun x : HyperbolicChart.Space m => fun r => CotangentLogCoframe.A m x r) =
      (fun x => fun r => (⟨x (r,0), x (r,1)⟩, x (r,2))) := by
    funext x r
    simp [CotangentLogCoframe.A_apply, Complex.mk_eq_add_mul_I, mul_comm]
  simp only [finCongr_refl, Equiv.refl_symm, Equiv.refl_apply]
  have hAg : (fun x : HyperbolicChart.Space m => g (fun r => CotangentLogCoframe.A m x r)) =
      (fun x => g (fun r => (⟨x (r,0), x (r,1)⟩, x (r,2)))) := by
    funext x
    exact congrArg g (congrFun hA x)
  rw [hAg]
  rfl

theorem actual_normal_coframe_normSquare (f : S_U F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (y : KPFiniteCuspAtlas.SymmetricSpace F) :
    (∑ j : Fin (KPCuspLogShape.dimension F), ∑ k : Fin 3,
      ‖HyperbolicChart.differential (KPCuspLogShape.dimension F)
        (fun x => (scalarSections f i).val (KPCuspCutoffGraph.toArch F x))
        (KPCuspCutoffGraph.fromArch F y) j k‖ ^ 2) =
      (normSquare (D_U f).val ((H.atlas U).components ⟨i, Quotient.mk _ y⟩) : ℝ) := by
  rw [← actual_place_sum_normSquare]
  have hp := actual_pairing_at_arch f i y
  have hr := coframe_reindex (d F) (KPCuspLogShape.dimension F)
    (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).2.1.symm
    (scalarSections f i).val y
  exact hr.symm.trans hp

include μG hμG hR realization in

theorem actual_test_gradient_norm_sq (f : S_U F ζ hζ U R P H) :
    ‖j (D_U f)‖ ^ 2 = ∫ x, (normSquare (D_U f).val x : ℝ) ∂muU F ζ hζ U R P := by
  have hV := kp_cont_actual_sector_cotangent_l2 F ζ hζ μG hμG U R hR P H realization
  have h := hV.norm_integral (j (D_U f)) (cotangentSquareFamily (D_U f)) rfl
  simpa [cotangentSquareFamily] using h

end ActualChartCotangentBinding

namespace ActualChartCotangentBinding
open KPContCotangentActualOverlap KPContActualSectorSmoothTestModules
open KPContActualSectorTestEmbeddings KPContActualSectorTestDifferentialDescent
open KPContSectorSmoothFramesSupport KPContCotangentOverlapRationalBranches
open KPContActualCotangentMeasurableFamilies KPContActualCotangentCountableShrinking

theorem actual_scalar_pair_at_arch (f : S_U F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (y : KPFiniteCuspAtlas.SymmetricSpace F) :
    (scalarPair f f ((H.atlas U).components ⟨i, Quotient.mk _ y⟩)).re =
      ‖(scalarSections f i).val y‖ ^ 2 := by
  obtain ⟨a, hi, hcenter, hy⟩ := bounds_shrink_at (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H) i y
  let x := labeledAInv (placeEquiv F ζ hζ) y
  have hA : labeledA (placeEquiv F ζ hζ) x = y := by
    funext k
    simp [x, labeledA, labeledAInv]
  have hx : x ∈ omega a := by
    change labeledA (placeEquiv F ζ hζ) x ∈ a.domain
    rw [hA]; exact hy
  have hq : q a x = (H.atlas U).components ⟨i, Quotient.mk _ y⟩ := by
    rw [(H.atlas U).components_formula]
    change KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component)
      (Quotient.mk _ (labeledA (placeEquiv F ζ hζ) x)) = _
    rw [hA, hi]
  have hsec : sectionFields (scalarSections f) = f.val :=
    (Classical.choose_spec (scalar_gluing f)).1.2.2
  rw [← hq, scalar_pair_chart f f a ⟨x,hx⟩]
  have hf : f.val a ⟨x,hx⟩ = (scalarSections f i).val y := by
    rw [← hsec]
    simp only [sectionFields, LiftedChart.coefficient, KPContCotangentActualGenuineTwistIsotropy.isotropyChart, ChartKind.representative, map_one, Units.val_one, one_mul, one_smul]
    change (scalarSections f a.component).val (labeledA (placeEquiv F ζ hζ) x) = _
    rw [hA, hi]
  rw [hf]
  simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

include μG hμG hR realization in

theorem actual_test_scalar_norm_sq (f : S_U F ζ hζ U R P H) :
    ‖iota f‖ ^ 2 = ∫ x, (scalarPair f f x).re ∂muU F ζ hζ U R P := by
  have hE := kp_cont_actual_sector_test_embeddings F ζ hζ μG hμG U R hR P H realization
  have hint := hE.scalar_pair_integrable f f
  have hstep : (∫ x, (scalarPair f f x).re ∂muU F ζ hζ U R P) =
      ∫ x, Complex.reCLM (scalarPair f f x) ∂muU F ζ hζ U R P := by
    simp [Complex.reCLM_apply]
  rw [hstep, ContinuousLinearMap.integral_comp_comm Complex.reCLM hint,
    ← hE.scalar_inner f f, Complex.reCLM_apply]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

end ActualChartCotangentBinding

include μG hμG hR realization in

theorem actual_coefficient_intrinsic_energy_bound (A : Localizers F ζ hζ U R P H K hK)
    (i : Fin A.count) (f : KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H)
    (x : KPCoreChartLocalizers.E (A.chart i).n) :
    ‖actualLocalCoefficient F ζ hζ U R P H K hK A i f x‖ ^ 2 +
      ∑ r : Fin (A.chart i).n, ‖KPCubeAverage.coordinateDerivative (A.chart i).n
        (actualLocalCoefficient F ζ hζ U R P H K hK A i f) r x‖ ^ 2 ≤
    (A.derivativeBound i 0 ^ 2 + 2 * (A.chart i).n * A.derivativeBound i 1 ^ 2) *
      (KPContActualSectorTestEmbeddings.scalarPair f f
        ((A.chart i).toBase F ζ hζ H.totallyComplex U x)).re +
    (2 * A.derivativeBound i 0 ^ 2 / A.ellipticity i) *
      (KPContActualCotangentMeasurableFamilies.normSquare
        (KPContActualSectorTestDifferentialDescent.D_U f).val
        ((A.chart i).toBase F ζ hζ H.totallyComplex U x) : ℝ) := by
  have hbase : (A.chart i).toBase F ζ hζ H.totallyComplex U x =
      (H.atlas U).components ⟨(A.chart i).component, Quotient.mk _ ((A.chart i).coordinates x)⟩ := by
    rw [(H.atlas U).components_formula]
    rfl
  have hv := ActualChartCotangentBinding.actual_scalar_pair_at_arch F ζ hζ U R P H f
    (A.chart i).component ((A.chart i).coordinates x)
  rw [← hbase] at hv
  by_cases hx : x ∈ tsupport (A.cutoff i)
  · have hg := ActualChartEnergyGeometry.actual_chart_derivative_pointwise_bound
      F ζ hζ U R P H μG hμG hR realization K hK A i f x hx
    rw [Fintype.sum_prod_type, ActualChartCotangentBinding.actual_normal_coframe_normSquare
      F ζ hζ U R P H f (A.chart i).component ((A.chart i).coordinates x), ← hbase] at hg
    have hgd := (div_le_div_of_nonneg_right hg (A.positive_ellipticity i).le)
    rw [mul_div_cancel_left₀ _ (A.positive_ellipticity i).ne'] at hgd
    have hp := actual_coefficient_energy_bound F ζ hζ U R P H μG hμG hR realization K hK A i f x
    rw [hv]
    apply hp.trans
    apply add_le_add_right
    calc
      _ ≤ (2 * A.derivativeBound i 0 ^ 2) * (_ / A.ellipticity i) :=
        mul_le_mul_of_nonneg_left hgd (by positivity)
      _ = _ := by ring
  · have hl : x ∉ tsupport (actualLocalCoefficient F ζ hζ U R P H K hK A i f) := by
      intro h
      apply hx
      apply closure_mono (show Function.support (actualLocalCoefficient F ζ hζ U R P H K hK A i f) ⊆
        Function.support (A.cutoff i) from ?_) h
      intro y hy
      contrapose! hy
      simp only [Function.mem_support, not_not] at hy ⊢
      simp [actualLocalCoefficient, hy]
    simp only [image_eq_zero_of_notMem_tsupport hl, norm_zero, zero_pow (by decide : 2 ≠ 0),
      KPCubeAverage.coordinateDerivative, fderiv_of_notMem_tsupport ℝ hl, zero_apply,
      Finset.sum_const_zero, add_zero]
    rw [hv]
    exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (mul_nonneg (div_nonneg (by positivity) (A.positive_ellipticity i).le)
        (NNReal.coe_nonneg _))

include μG hμG hR realization in

theorem actual_graph_test_norm_sq (f : KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H) :
    ‖KPContActualFormCutoffClosedProduct.graphTestLinear F ζ hζ U R P H μG hμG hR realization f‖ ^ 2 =
      ‖KPContActualSectorTestEmbeddings.iota f‖ ^ 2 +
        ‖KPContActualSectorTestEmbeddings.j (KPContActualSectorTestDifferentialDescent.D_U f)‖ ^ 2 := by
  change ‖WithLp.toLp 2 (KPContActualSectorTestEmbeddings.iota f,
    KPContActualSectorTestEmbeddings.j (KPContActualSectorTestDifferentialDescent.D_U f))‖ ^ 2 = _
  exact WithLp.prod_norm_sq_eq_of_L2 _

theorem actual_smoothJet_norm_sq (n : ℕ) (a : ℝ) (g : KPCoreChartLocalizers.E n → ℂ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ‖KPCubeGraphRellich.smoothJet n a g hg‖ ^ 2 =
      ∫ x, (‖g x‖ ^ 2 + ∑ r : Fin n, ‖KPCubeAverage.coordinateDerivative n g r x‖ ^ 2)
        ∂KPCubeAverage.cubeMeasure n a := by
  rw [WithLp.prod_norm_sq_eq_of_L2, KPCubeGraphRellich.smoothJet_gradient_norm_sq]
  have hv : ‖(KPCubeGraphRellich.smoothJet n a g hg).fst‖ ^ 2 =
      ∫ x, ‖g x‖ ^ 2 ∂KPCubeAverage.cubeMeasure n a := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), MeasureTheory.L2.inner_def]
    rw [← integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ)
      (KPCubeGraphRellich.smoothJet n a g hg).fst (KPCubeGraphRellich.smoothJet n a g hg).fst)]
    apply integral_congr_ae
    filter_upwards [(KPCubeAverage.smooth_memLp n a g hg).coeFn_toLp] with x hx
    simp [KPCubeGraphRellich.smoothJet, hx, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  rw [hv, integral_add]
  · rfl
  · exact ((KPCubeAverage.smooth_memLp n a g hg).norm).integrable_sq
  · exact integrable_finsetSum _ (fun r _ =>
      ((KPCubeGraphRellich.smooth_coordinate_memLp n a g hg r).norm).integrable_sq)

set_option maxHeartbeats 2000000 in

theorem actual_smooth_jet_bound (A : Localizers F ζ hζ U R P H K hK) :
    ∃ C : Fin A.count → ℝ, (∀ i, 0 ≤ C i) ∧ ∀ i f,
      ‖KPCubeGraphRellich.smoothJet (A.chart i).n (A.chart i).a
        (actualLocalCoefficient F ζ hζ U R P H K hK A i f)
        (actualLocalCoefficient_smooth F ζ hζ U R P H μG hμG hR realization K hK A i f)‖ ≤
          C i * ‖KPContActualFormCutoffClosedProduct.graphTestLinear
            F ζ hζ U R P H μG hμG hR realization f‖ := by
  let q (i : Fin A.count) : ℝ := (Fintype.card ((A.chart i).G F ζ hζ H.totallyComplex U) : ℝ) / A.lower i
  let c (i : Fin A.count) : ℝ := A.derivativeBound i 0 ^ 2 + 2 * (A.chart i).n * A.derivativeBound i 1 ^ 2
  let d (i : Fin A.count) : ℝ := 2 * A.derivativeBound i 0 ^ 2 / A.ellipticity i
  refine ⟨fun i => Real.sqrt (q i * (c i + d i)), fun i => Real.sqrt_nonneg _, ?_⟩
  intro i f
  let l := actualLocalCoefficient F ζ hζ U R P H K hK A i f
  let B := Metric.ball (0 : KPCoreChartLocalizers.E (A.chart i).n) (A.chart i).radius
  let E := fun x => ‖l x‖ ^ 2 + ∑ r : Fin (A.chart i).n, ‖KPCubeAverage.coordinateDerivative (A.chart i).n l r x‖ ^ 2
  let e := fun x => c i * (KPContActualSectorTestEmbeddings.scalarPair f f x).re +
    d i * (KPContActualCotangentMeasurableFamilies.normSquare (KPContActualSectorTestDifferentialDescent.D_U f).val x : ℝ)
  have hscalar (x : X_U F ζ hζ U) : 0 ≤ (KPContActualSectorTestEmbeddings.scalarPair f f x).re := by
    obtain ⟨a, y, rfl⟩ := ActualChartCotangentBinding.exists_actual_lift F ζ hζ U R P H x
    rw [KPContActualSectorTestEmbeddings.scalar_pair_chart]
    simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  have hc : 0 ≤ c i := by dsimp [c]; positivity
  have hd : 0 ≤ d i := div_nonneg (by positivity) (A.positive_ellipticity i).le
  have hq : 0 ≤ q i := div_nonneg (Nat.cast_nonneg _) (A.positive_lower i).le
  have he0 (x) : 0 ≤ e x := add_nonneg (mul_nonneg hc (hscalar x)) (mul_nonneg hd (NNReal.coe_nonneg _))
  have hei : Integrable e (muU F ζ hζ U R P) :=
    ((KPContActualSectorTestEmbeddings.scalar_pair_integrable f f).re.const_mul (c i)).add
      ((KPContActualCotangentIntrinsicHilbertIntegral.integrable_normSquare
        (KPContActualSectorTestEmbeddings.cotangentSquareFamily (KPContActualSectorTestDifferentialDescent.D_U f))).const_mul (d i))
  have hEnon (x) : 0 ≤ E x := add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hEsmooth := actualLocalCoefficient_smooth F ζ hζ U R P H μG hμG hR realization K hK A i f
  have hEcont : Continuous E := hEsmooth.continuous.norm.pow 2 |>.add
    (continuous_finsetSum _ fun r _ =>
      ((hEsmooth.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2)
  have hzero (x) (hx : x ∉ B) : E x = 0 := by
    have hcut : x ∉ tsupport (A.cutoff i) := fun h => hx (A.support_cutoff i h)
    have hl : x ∉ tsupport l := by
      intro h
      apply hcut
      apply closure_mono (show Function.support l ⊆ Function.support (A.cutoff i) from ?_) h
      intro y hy
      contrapose! hy
      simp only [Function.mem_support, not_not] at hy ⊢
      simp [l, actualLocalCoefficient, hy]
    simp [E, image_eq_zero_of_notMem_tsupport hl, KPCubeAverage.coordinateDerivative, fderiv_of_notMem_tsupport ℝ hl]
  have hsub : B ⊆ KPCubeAverage.cube (A.chart i).n (A.chart i).a :=
    fun x hx => interior_subset ((A.chart i).closed_ball_in_cube (subset_closure hx))
  have heq : (∫ x, E x ∂KPCubeAverage.cubeMeasure (A.chart i).n (A.chart i).a) = ∫ x in B, E x := by
    apply setIntegral_eq_of_subset_of_forall_diff_eq_zero
      (KPCubeAverage.cube_isCompact (A.chart i).n (A.chart i).a).measurableSet hsub
    intro x hx
    exact hzero x hx.2
  have ht := actual_chart_energy_transport F ζ hζ U R P H K hK A i
    (fun x => ENNReal.ofReal (e x)) hei.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hbound : (∫⁻ x in B, ENNReal.ofReal (E x)) ≤ ENNReal.ofReal (q i * ∫ x, e x ∂muU F ζ hζ U R P) := by
    apply le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal
      (actual_coefficient_intrinsic_energy_bound F ζ hζ U R P H μG hμG hR realization K hK A i f x))
    rw [← ofReal_integral_eq_lintegral_ofReal hei (Filter.Eventually.of_forall he0), ← ENNReal.ofReal_mul hq] at ht
    exact ht
  have hreal : (∫ x in B, E x) ≤ q i * ∫ x, e x ∂muU F ζ hζ U R P := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hEnon) hEcont.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hq (integral_nonneg he0)) hbound
  have heint : (∫ x, e x ∂muU F ζ hζ U R P) = c i * ‖KPContActualSectorTestEmbeddings.iota f‖ ^ 2 +
      d i * ‖KPContActualSectorTestEmbeddings.j (KPContActualSectorTestDifferentialDescent.D_U f)‖ ^ 2 := by
    rw [integral_add, integral_const_mul, integral_const_mul,
      ← ActualChartCotangentBinding.actual_test_scalar_norm_sq F ζ hζ U R P H μG hμG hR realization,
      ← ActualChartCotangentBinding.actual_test_gradient_norm_sq F ζ hζ U R P H μG hμG hR realization]
    · exact (KPContActualSectorTestEmbeddings.scalar_pair_integrable f f).re.const_mul _
    · exact (KPContActualCotangentIntrinsicHilbertIntegral.integrable_normSquare
        (KPContActualSectorTestEmbeddings.cotangentSquareFamily (KPContActualSectorTestDifferentialDescent.D_U f))).const_mul _
  have hgraph := actual_graph_test_norm_sq F ζ hζ U R P H μG hμG hR realization f
  have hs := actual_smoothJet_norm_sq (A.chart i).n (A.chart i).a l hEsmooth
  rw [heq] at hs
  rw [heint] at hreal
  have hsum : c i * ‖KPContActualSectorTestEmbeddings.iota f‖ ^ 2 +
      d i * ‖KPContActualSectorTestEmbeddings.j (KPContActualSectorTestDifferentialDescent.D_U f)‖ ^ 2 ≤
      (c i + d i) * ‖KPContActualFormCutoffClosedProduct.graphTestLinear F ζ hζ U R P H μG hμG hR realization f‖ ^ 2 := by
    rw [hgraph]
    nlinarith [mul_nonneg hc (sq_nonneg ‖KPContActualSectorTestEmbeddings.j (KPContActualSectorTestDifferentialDescent.D_U f)‖), mul_nonneg hd (sq_nonneg ‖KPContActualSectorTestEmbeddings.iota f‖)]
  have hsq := hreal.trans (mul_le_mul_of_nonneg_left hsum hq)
  rw [← hs] at hsq
  have hroot := Real.sq_sqrt (mul_nonneg hq (add_nonneg hc hd))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, hroot]
  simpa [mul_assoc] using hsq

end DedekindZetaZeroFree.KPContActualFormLocalRestrictionCompact

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.MeanZero.ParameterJets
section






noncomputable section
open scoped Classical NumberField BigOperators ContDiff ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualChamberMeanZeroAdapter

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

abbrev V : Set ℂ := KPContActualChamberNormalSeries.V
abbrev level := KPContActualAllCuspSource.level F ζ hζ C R P H U
abbrev Cusps := KPContActualAllCuspSource.Cusps F ζ hζ C R P H U
abbrev d := KPCuspLogShape.dimension F

variable (a : Cusps F ζ hζ C R P H U)

abbrev geometry := KPContFlatCuspIncomingEvaluation.geometry F ζ hζ C R P H U a
abbrev KernelTorus := KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a

abbrev fiberMeasure : Measure (KPContActualChamberOutgoingAdapter.KernelTorus F ζ hζ C R P H U a) :=
  KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a

abbrev endMeasure := KPContActualChamberOutgoingAdapter.endMeasure F ζ hζ C R P H U a

abbrev tail (T : ℝ) : Set (KPCuspCharts.Coordinates F) :=
  KPContActualChamberOutgoingAdapter.tail F T

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable (f : ℂ → S)

def meanZeroJetSheet (k : ℕ) (s : ℂ) (t : ℝ) (x : KPCuspCharts.Horizontal F)
    (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F) : ℂ :=
  KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a k s t x b ε -
    (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
      (KPContActualChamberCasimirJets.cuspProjection F ζ hζ C R P H U ι f a
        (fiberMeasure F ζ hζ C R P H U a) k s t b).val (QuotientAddGroup.mk x)

def meanZero (s : ℂ) (p : KPCuspCharts.Coordinates F) : ℂ :=
  meanZeroJetSheet F ζ hζ C R P H U a ι f 0 s p.2 p.1.1 p.1.2 1

def parameterScalar (k : ℕ) (s : ℂ) (z : KPArch.Space (d F)) : ℂ :=
  iteratedDerivWithin k
    (fun w => meanZero F ζ hζ C R P H U a ι f w
      ((KPCuspCharts.toArchHomeomorph F
        (geometry F ζ hζ C R P H U a).positive_dimension).symm z)) V s

end DedekindZetaZeroFree.KPContActualChamberMeanZeroAdapter

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspEnds.ExponentialMass
section






noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory

namespace DedekindZetaZeroFree.KPContinuation.ChamberModerateGrowth

theorem end_exponential_mass_finite
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (a : KPContActualChamberOutgoingAdapter.Cusps F ζ hζ C R P H U)
    (κ : ℝ) (hκ : κ < 2 * (KPCuspLogShape.dimension F : ℝ)) (T : ℝ) :
    (∫⁻ p in {p : KPCuspCharts.Coordinates F | T < p.2},
      ENNReal.ofReal (Real.exp (κ * p.2))
      ∂KPContActualChamberOutgoingAdapter.endMeasure F ζ hζ C R P H U a) < ∞ := by
  let G := KPContActualChamberOutgoingAdapter.geometry F ζ hζ C R P H U a
  let μ : Measure (KPCuspCharts.Cross F) :=
    (volume : Measure (KPCuspCharts.Horizontal F)).prod G.shapeMeasure
  let A := G.fundamentalDomain
  let ν := KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F)
  let w := (H.disintegration (KPContActualChamberOutgoingAdapter.level F ζ hζ C R P H U)).componentWeight a.1
  have hrad : (∫⁻ t in Set.Ioi T, ENNReal.ofReal (Real.exp (κ*t)) ∂ν) < ∞ := by
    dsimp [ν, KPCuspCharts.radialMeasure]
    rw [restrict_withDensity measurableSet_Ioi]
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    have he : (fun t : ℝ => ENNReal.ofReal (Real.exp (-2 * (KPCuspLogShape.dimension F : ℝ) * t)) *
        ENNReal.ofReal (Real.exp (κ*t))) =
        (fun t => ENNReal.ofReal (Real.exp ((κ-2*(KPCuspLogShape.dimension F : ℝ))*t))) := by
      funext t
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    simp only [Pi.mul_apply]
    rw [he, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_exp_mul_Ioi (by linarith : κ-2*(KPCuspLogShape.dimension F : ℝ) < 0) T)
      (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))]
    exact ENNReal.ofReal_lt_top
  letI := KPCompactGreen.fundamentalDomain_finiteMeasure G
  have hμ : μ A < ∞ := by
    change (volume.prod G.shapeMeasure) G.fundamentalDomain < ∞
    rw [← Measure.restrict_apply_univ G.fundamentalDomain]
    exact measure_lt_top _ _
  letI := G.haar_shapeMeasure
  letI : SFinite μ := by dsimp [μ]; infer_instance
  letI : SFinite ν := by dsimp [ν, KPCuspCharts.radialMeasure]; infer_instance
  have hm : ((μ.prod ν).restrict {p : KPCuspCharts.Coordinates F | p.1 ∈ A}).restrict
      {p | T < p.2} = (μ.restrict A).prod (ν.restrict (Set.Ioi T)) := by
    have ht : MeasurableSet {p : KPCuspCharts.Coordinates F | T < p.2} :=
      measurableSet_Ioi.preimage measurable_snd
    rw [Measure.restrict_restrict ht, Measure.prod_restrict]
    congr 1
    ext p
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Ioi]
    exact and_comm
  change (∫⁻ p in {p : KPCuspCharts.Coordinates F | T < p.2},
    ENNReal.ofReal (Real.exp (κ*p.2)) ∂w • ((μ.prod ν).restrict {p | p.1 ∈ A})) < ∞
  rw [Measure.restrict_smul, lintegral_smul_measure]
  rw [hm, lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.mul_lt_top ((H.disintegration _).finite_componentWeight a.1)
    (ENNReal.mul_lt_top hrad hμ)

end DedekindZetaZeroFree.KPContinuation.ChamberModerateGrowth

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.RadialTails.CompactlySupportedSlices
section






noncomputable section
open scoped Classical NumberField
open Topology

namespace DedekindZetaZeroFree.KPRadialTail

open KPContActualCuspRadialFormComparison
open KPContActualSectorSmoothTestModules KPContSectorSmoothFramesSupport

theorem radial_tail_slice_regular
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (c : Cusp F ζ hζ U R P H) (f : S_U F ζ hζ U R P H)
    (p : KPCuspCharts.Cross F) (T : ℝ)
    (hT : ((H.atlas U).cuspAtlas c.1).threshold < T)
    (hEmb : Topology.IsEmbedding (endChart F ζ hζ U R P H c T))
    (hRange : Set.range (endChart F ζ hζ U R P H c T) = endSet F ζ hζ U R P H c T)
    (hsupp : scalarSupport f.val ⊆ endSet F ζ hζ U R P H c T) :
    ContDiff ℝ (⊤ : ℕ∞)
        (fun t : ℝ => if T < t then (coefficient F ζ hζ U R P H f c p t : ℂ) else 0) ∧
      HasCompactSupport
        (fun t : ℝ => if T < t then (coefficient F ζ hζ U R P H f c p t : ℂ) else 0) := by

  have tests := kp_cont_actual_sector_smooth_test_modules F ζ hζ
    R.adelicHaar R.adelic_isHaar U R rfl P H realization
  have hSupport : scalarSupport f.val =
      tsupport (sectionNorm F ζ hζ U R P H (scalarSections f)) :=
    tests.scalar_support f
  have hCompact : IsCompact
      (tsupport (sectionNorm F ζ hζ U R P H (scalarSections f))) := by
    rw [← hSupport]
    exact f.property.2.2
  have hContained :
      tsupport (sectionNorm F ζ hζ U R P H (scalarSections f)) ⊆
        Set.range (endChart F ζ hζ U R P H c T) := by
    rw [← hSupport, hRange]
    exact hsupp
  obtain ⟨a, b, ha, hab⟩ := compact_embedding_height_bounds T
    (endChart F ζ hζ U R P H c T) hEmb
    (tsupport (sectionNorm F ζ hζ U R P H (scalarSections f))) hCompact hContained

  have hpoint : ∀ (t : ℝ) (ht : T < t),
      endChart F ζ hζ U R P H c T (Quotient.mk _ p, (⟨t, ht⟩ : Set.Ioi T)) =
        (H.atlas U).components ⟨c.1,
          Quotient.mk _ (cuspPoint F ζ hζ U R P H c.1 c.2 (p, t))⟩ := by
    intro t ht
    unfold endChart
    rw [(((H.atlas U).cuspAtlas c.1).geometry c.2).highPresentation_formula]
    rw [(H.atlas U).components_formula]
    rfl

  have hbridge : ∀ (t : ℝ) (ht : T < t),
      (coefficient F ζ hζ U R P H f c p t : ℂ) ≠ 0 → a ≤ t ∧ t ≤ b := by
    intro t ht hne
    have hmem : endChart F ζ hζ U R P H c T (Quotient.mk _ p, (⟨t, ht⟩ : Set.Ioi T)) ∈
        tsupport (sectionNorm F ζ hζ U R P H (scalarSections f)) := by
      apply subset_tsupport
      change sectionNorm F ζ hζ U R P H (scalarSections f)
        (endChart F ζ hζ U R P H c T (Quotient.mk _ p, (⟨t, ht⟩ : Set.Ioi T))) ≠ 0
      rw [hpoint t ht, sectionNorm_component]
      exact norm_ne_zero_iff.mpr hne
    have hz := hab _ hmem
    simpa using hz

  have hraw : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ => (coefficient F ζ hζ U R P H f c p t : ℂ)) := by
    have hsm := cuspCoefficient_smooth F ζ hζ U R P H (scalarSections f)
      (tests.scalar_smooth f) c.1 c.2
    have hcomp : ContDiff ℝ (⊤ : ℕ∞)
        (fun t : ℝ =>
          (cuspCoefficient F ζ hζ U R P H (scalarSections f) c.1 c.2 (p, t) : ℂ)) :=
      hsm.comp (contDiff_const.prodMk contDiff_id)
    exact hcomp

  have hzero : ∀ t : ℝ, t < a →
      (if T < t then (coefficient F ζ hζ U R P H f c p t : ℂ) else 0) = 0 := by
    intro t hta
    by_cases hTt : T < t
    · rw [if_pos hTt]
      by_contra hne
      exact absurd (hbridge t hTt hne).1 (not_le.mpr hta)
    · rw [if_neg hTt]
  refine ⟨?_, ?_⟩
  · rw [← contDiffOn_univ]
    refine contDiffOn_of_locally_contDiffOn (fun x _ => ?_)
    rcases lt_or_ge x a with hx | hx
    · refine ⟨Set.Iio a, isOpen_Iio, hx, ?_⟩
      have h1 : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun t : ℝ => if T < t then (coefficient F ζ hζ U R P H f c p t : ℂ) else 0)
          (Set.Iio a) :=
        (contDiffOn_const (c := (0 : ℂ)) (s := Set.Iio a)).congr
          (fun t ht => hzero t ht)
      simpa using h1
    · refine ⟨Set.Ioi T, isOpen_Ioi, lt_of_lt_of_le ha hx, ?_⟩
      have h2 : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun t : ℝ => if T < t then (coefficient F ζ hζ U R P H f c p t : ℂ) else 0)
          (Set.Ioi T) :=
        (hraw.contDiffOn (s := Set.Ioi T)).congr (fun t ht => by
          rw [if_pos (show T < t from ht)])
      simpa using h2
  · refine HasCompactSupport.intro' (K := Set.Icc a b) isCompact_Icc isClosed_Icc
      (fun t ht => ?_)
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with h | h
    · exact hzero t h
    · by_cases hTt : T < t
      · rw [if_pos hTt]
        by_contra hne
        exact absurd (hbridge t hTt hne).2 (not_le.mpr h)
      · rw [if_neg hTt]

end DedekindZetaZeroFree.KPRadialTail

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspForms.ExteriorLowerBound
section







noncomputable section
open scoped Classical NumberField ContDiff
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCuspExteriorFormBound

open KPContActualSectorSmoothTestModules KPContActualSectorTestEmbeddings
open KPContActualCuspRadialFormComparison

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
variable (hR : R.adelicHaar = μG)
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)

structure Properties : Prop where
  exterior_lower_bound : ∀ η : ℝ, 0 < η → ∃ T : ℝ,
    (∀ c : Cusp F ζ hζ U R P H,
      ((H.atlas U).cuspAtlas c.1).threshold < T) ∧
    ∀ (c : Cusp F ζ hζ U R P H) (f : S_U F ζ hζ U R P H),
      scalarSupport f.val ⊆ endSet F ζ hζ U R P H c T →
      (d F - η) * ‖iota f‖ ^ 2 ≤
        q_U F ζ hζ U R P H μG hμG hR realization
          (coreLift F ζ hζ U R P H μG hμG hR realization f)

end DedekindZetaZeroFree.KPContActualCuspExteriorFormBound

namespace DedekindZetaZeroFree

open KPContActualSectorSmoothTestModules KPContActualSectorTestEmbeddings
open KPContActualCuspRadialFormComparison
open KPContSectorSmoothFramesSupport

theorem kp_cont_actual_cusp_exterior_form_bound
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (friedrichs : KPContActualSectorTestFriedrichs.Properties F ζ hζ U R P H
      μG hμG hR realization) :
    KPContActualCuspExteriorFormBound.Properties F ζ hζ U R P H μG hμG hR realization := by
  have hP := kp_cont_actual_cusp_radial_form_comparison F ζ hζ μG hμG U R hR P H realization
    friedrichs
  have hd : 0 < d F := hP.positive_dimension
  refine ⟨fun η hη => ?_⟩
  by_cases hne : (Finset.univ : Finset (Cusp F ζ hζ U R P H)).Nonempty
  · set T : ℝ := Finset.sup' Finset.univ hne
      (fun c : Cusp F ζ hζ U R P H => ((H.atlas U).cuspAtlas c.1).threshold) + 1 with hTdef
    refine ⟨T, ?_, ?_⟩
    · intro c
      have hle := Finset.le_sup' (s := (Finset.univ : Finset (Cusp F ζ hζ U R P H)))
        (f := fun c : Cusp F ζ hζ U R P H => ((H.atlas U).cuspAtlas c.1).threshold)
        (Finset.mem_univ c)
      simp only [hTdef]; linarith
    · intro c f hsupp
      have hT : ((H.atlas U).cuspAtlas c.1).threshold < T := by
        have hle := Finset.le_sup' (s := (Finset.univ : Finset (Cusp F ζ hζ U R P H)))
          (f := fun c : Cusp F ζ hζ U R P H => ((H.atlas U).cuspAtlas c.1).threshold)
          (Finset.mem_univ c)
        simp only [hTdef]; linarith
      obtain ⟨-, hFint, hGint⟩ := hP.finite_integrals c T hT f hsupp
      obtain ⟨-, -, hnorm, hcomp⟩ := hP.comparison c T hT f hsupp
      have hpt : ∀ y : Y_c F ζ hζ U R P H c,
          d F * (∫ t in Set.Ioi T, scalarDensity F ζ hζ U R P H f c y t ∂volume) ≤
          (d F)⁻¹ * (∫ t in Set.Ioi T, gradientDensity F ζ hζ U R P H f c y t ∂volume) := by
        intro y
        set p : KPCuspCharts.Cross F := Quotient.out y with hp
        set v : ℝ → ℂ := fun t => if T < t then
          (coefficient F ζ hζ U R P H f c p t : ℂ) else 0 with hv
        obtain ⟨hEmb, hRange⟩ := hP.base_embedding c T hT
        obtain ⟨hv_cd, hv_cs⟩ := KPRadialTail.radial_tail_slice_regular
          F ζ hζ U R P H realization c f p T hT hEmb hRange hsupp
        have hvan : ∀ t : ℝ, t ≤ T → v t = 0 := by
          intro t ht
          simp only [hv, if_neg (not_lt.mpr ht)]
        have hderiv : ∀ t : ℝ, T < t → deriv v t =
            deriv (fun s => (coefficient F ζ hζ U R P H f c p s : ℂ)) t := by
          intro t ht
          apply Filter.EventuallyEq.deriv_eq
          filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
          simp only [hv, if_pos (show T < s from hs)]
        have hsd : ∀ t : ℝ, T < t → scalarDensity F ζ hζ U R P H f c y t =
            KPRadialCoercivity.density (d F) t * ‖v t‖ ^ 2 := by
          intro t ht
          have hy : v_c F ζ hζ U R P H f c t y =
              Quotient.mk _ (p, coefficient F ζ hζ U R P H f c p t) := by
            rw [← Quotient.out_eq y]
            simp only [v_c, Quotient.lift_mk]
            rw [hp]
          simp only [scalarDensity, hv, if_pos ht, hy, hP.hermitian_norm, KPRadialCoercivity.density]
          congr 1
        have hgd : ∀ t : ℝ, T < t → gradientDensity F ζ hζ U R P H f c y t =
            KPRadialCoercivity.density (d F) t * ‖deriv v t‖ ^ 2 := by
          intro t ht
          have hy : nabla_t F ζ hζ U R P H f c t y =
              Quotient.mk _ (p, (⟨radialDerivative F ζ hζ U R P H f c p t,
                radialDerivative_mem F ζ hζ U R P H f c p t⟩ : Coefficient F ζ hζ U)) := by
            rw [← Quotient.out_eq y]
            simp only [nabla_t, Quotient.lift_mk]
            rw [hp]
          rw [hderiv t ht]
          simp only [gradientDensity, hy, hP.hermitian_norm, KPRadialCoercivity.density,
            radialDerivative]
          congr 1
        have hmass : KPRadialCoercivity.weightedMass (d F) v =
            ∫ t in Set.Ioi T, scalarDensity F ζ hζ U R P H f c y t ∂volume := by
          rw [KPRadialCoercivity.weightedMass,
            setIntegral_congr_fun measurableSet_Ioi (fun t ht => hsd t ht)]
          exact (setIntegral_eq_integral_of_forall_compl_eq_zero
            (s := Set.Ioi T) (f := fun t => KPRadialCoercivity.density (d F) t * ‖v t‖ ^ 2)
            (fun t ht => by rw [hvan t (le_of_not_gt ht)]; simp)).symm
        have henergy : KPRadialCoercivity.weightedEnergy (d F) (fun _ => 0) (fun _ => 0) v =
            (d F)⁻¹ * ∫ t in Set.Ioi T, gradientDensity F ζ hζ U R P H f c y t ∂volume := by
          have hE1 : KPRadialCoercivity.weightedEnergy (d F) (fun _ => 0) (fun _ => 0) v =
              (d F)⁻¹ * ∫ t, KPRadialCoercivity.density (d F) t * ‖deriv v t‖ ^ 2 := by
            rw [KPRadialCoercivity.weightedEnergy,
              show (fun t => KPRadialCoercivity.density (d F) t *
                  ((d F)⁻¹ * ‖deriv v t‖ ^ 2 + ((fun _ => 0) t - (fun _ => 0) t) * ‖v t‖ ^ 2)) =
                (fun t => (d F)⁻¹ * (KPRadialCoercivity.density (d F) t * ‖deriv v t‖ ^ 2))
                from by funext t; ring]
            rw [integral_const_mul]
          have hE2 : (∫ t, KPRadialCoercivity.density (d F) t * ‖deriv v t‖ ^ 2) =
              ∫ t in Set.Ioi T, gradientDensity F ζ hζ U R P H f c y t ∂volume := by
            rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => hgd t ht)]
            rw [setIntegral_congr_set (Ioi_ae_eq_Ici (a := T))]
            exact (setIntegral_eq_integral_of_forall_compl_eq_zero
              (s := Set.Ici T)
              (f := fun t => KPRadialCoercivity.density (d F) t * ‖deriv v t‖ ^ 2)
              (fun t ht => by
                have hlt : t < T := lt_of_not_ge ht
                have hev : v =ᶠ[𝓝 t] (fun _ => (0 : ℂ)) := by
                  filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
                  exact hvan s (le_of_lt hs)
                have hzero : deriv v t = 0 := by
                  rw [Filter.EventuallyEq.deriv_eq hev]; simp
                rw [hzero]; simp)).symm
          rw [hE1, hE2]
        have hsc := KPRadialCoercivity.scalar_zero_mode_lower_bound (d F) hd (fun _ => 0)
          continuous_const (fun _ => le_refl 0) v hv_cd hv_cs
        rw [hmass, henergy] at hsc
        exact hsc
      have hmono : d F * (∫ y, ∫ t in Set.Ioi T, scalarDensity F ζ hζ U R P H f c y t
            ∂volume ∂nu_c F ζ hζ U R P H c) ≤
          (d F)⁻¹ * (∫ y, ∫ t in Set.Ioi T, gradientDensity F ζ hζ U R P H f c y t
            ∂volume ∂nu_c F ζ hζ U R P H c) := by
        have h1 := integral_mono (hFint.const_mul (d F)) (hGint.const_mul (d F)⁻¹)
          (fun y => hpt y)
        rwa [integral_const_mul, integral_const_mul] at h1
      have hmain : d F * ‖iota f‖ ^ 2 ≤
          q_U F ζ hζ U R P H μG hμG hR realization
            (coreLift F ζ hζ U R P H μG hμG hR realization f) := by
        rw [hnorm]
        exact le_trans hmono hcomp
      calc (d F - η) * ‖iota f‖ ^ 2
          ≤ d F * ‖iota f‖ ^ 2 := by
            have h2 : 0 ≤ ‖iota f‖ ^ 2 := sq_nonneg _
            nlinarith
        _ ≤ _ := hmain
  · refine ⟨0, ?_, ?_⟩
    · intro c; exact absurd ⟨c, Finset.mem_univ c⟩ hne
    · intro c; exact absurd ⟨c, Finset.mem_univ c⟩ hne

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.LocalSphericalSections
section






noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain ValuativeRel
namespace DedekindZetaZeroFree.EisensteinReferenceSections.LocalSeed
open KPGlobalTorusFiniteStages KPLocalPrincipalSeries
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P)
set_option backward.isDefEq.respectTransparency false

def spherical (q : HeightOneSpectrum (𝓞 F)) (hq : q ∉ C.exceptional) :
    sectionSpace (C.canonical q).borel (C.polarization q) .plus 0 :=
  (KPLocalGoodSphericalImage.normalized_plus_spherical_vector
    (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa
    (C.unramified q hq)).choose

theorem spherical_fixed (q : HeightOneSpectrum (𝓞 F)) (hq : q ∉ C.exceptional) :
    spherical F ζ hζ P C q hq ∈ fixedSubmodule
      (IPlus (C.canonical q).borel (C.polarization q))
      (C.canonical q).iwasawa.compact.toOpenSubgroup :=
  (KPLocalGoodSphericalImage.normalized_plus_spherical_vector
    (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa
    (C.unramified q hq)).choose_spec.1.1

theorem spherical_one_one (q : HeightOneSpectrum (𝓞 F)) (hq : q ∉ C.exceptional) :
    ((spherical F ζ hζ P C q hq).val 1).val 1 = 1 :=
  (KPLocalGoodSphericalImage.normalized_plus_spherical_vector
    (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa
    (C.unramified q hq)).choose_spec.1.2

theorem spherical_one (q : HeightOneSpectrum (𝓞 F)) (hq : q ∉ C.exceptional) :
    (spherical F ζ hζ P C q hq).val 1 = localReference F ζ hζ P C q := by
  apply (referenceGoodSpherical F ζ hζ P C q hq).2.2
  · intro j
    let b := (C.canonical q).borel.torus j.val
    have hb : (b : KPLocalExceptionalConstruction.ActualCover F ζ hζ q) ∈
        (C.canonical q).iwasawa.compact.toOpenSubgroup := j.property
    have hf := spherical_fixed F ζ hζ P C q hq ⟨b.val, hb⟩
    have hev := congrArg (fun f => f.val 1) hf
    change (spherical F ζ hζ P C q hq).val (1 * b.val) =
      (spherical F ζ hζ P C q hq).val 1 at hev
    rw [one_mul] at hev
    have hc := (spherical F ζ hζ P C q hq).property.1 b 1
    rw [mul_one] at hc
    have hn := (C.canonical q).iwasawa.intersection_norm b hb
    have hjn : localAbs (KPLocalExceptionalConstruction.LocalField F q)
        ((C.canonical q).borel.coordinate j.val) = 1 := by
      simpa only [b, (C.canonical q).borel.retract_torus] using hn
    simpa [b, inducingAction, inducingScalar, deltaHalf, normPower, hjn,
      borelAction, (C.canonical q).borel.retract_torus] using hc.symm.trans hev
  · exact spherical_one_one F ζ hζ P C q hq

theorem spherical_right_fixed (q : HeightOneSpectrum (𝓞 F)) (hq : q ∉ C.exceptional)
    (k : (C.canonical q).iwasawa.compact.toOpenSubgroup)
    (g : KPLocalExceptionalConstruction.ActualCover F ζ hζ q) :
    (spherical F ζ hζ P C q hq).val (g * k.val) =
      (spherical F ζ hζ P C q hq).val g :=
  congrArg (fun f => f.val g) (spherical_fixed F ζ hζ P C q hq k)

theorem exists_section_one (q : HeightOneSpectrum (𝓞 F))
    (v : LocalFiber F ζ hζ P C q) :
    ∃ f : sectionSpace (C.canonical q).borel (C.polarization q) .plus 0,
      f.val 1 = v := by
  let O : Set (KPLocalExceptionalConstruction.LocalField F q) :=
    (valuation (KPLocalExceptionalConstruction.LocalField F q)).integer
  have ho : IsClopen O :=
    (valuation (KPLocalExceptionalConstruction.LocalField F q)).isClopen_integer
  have hc : IsCompact O :=
    IsNonarchimedeanLocalField.isCompact_closedBall
      (KPLocalExceptionalConstruction.LocalField F q) 1
  let φ := O.indicator (fun _ => v)
  have hφ : IsLocallyConstant φ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x ∈ O
    · filter_upwards [ho.isOpen.mem_nhds hx] with y hy
      simp [φ, Set.indicator_of_mem, hx, hy]
    · filter_upwards [ho.isClosed.isOpen_compl.mem_nhds hx] with y hy
      have hy' : y ∉ O := hy
      simp [φ, Set.indicator_of_notMem, hx, hy']
  have hcs : HasCompactSupport φ :=
    HasCompactSupport.intro hc (fun x hx => Set.indicator_of_notMem hx _)
  obtain ⟨f, hf, _⟩ := (KPRankOneOpenCellKernel.open_cell_correspondence
    F ζ hζ q (C.canonical q).borel (C.polarization q)
    ((C.canonical q).openCell (C.polarization q)) .plus 0).2 φ hφ hcs
  refine ⟨IPlus (C.canonical q).borel (C.polarization q)
    (KPRankOneOpenCellKernel.openCoordinate F ζ hζ q 0) f, ?_⟩
  change f.val (1 * KPRankOneOpenCellKernel.openCoordinate F ζ hζ q 0) = v
  rw [one_mul, hf.2]
  exact Set.indicator_of_mem
    (show (0 : KPLocalExceptionalConstruction.LocalField F q) ∈ O from
      (valuation (KPLocalExceptionalConstruction.LocalField F q)).integer.zero_mem) _

def finite (q : HeightOneSpectrum (𝓞 F)) :
    sectionSpace (C.canonical q).borel (C.polarization q) .plus 0 :=
  if hq : q ∉ C.exceptional then spherical F ζ hζ P C q hq
  else (exists_section_one F ζ hζ P C q (localReference F ζ hζ P C q)).choose

@[simp] theorem finite_one (q : HeightOneSpectrum (𝓞 F)) :
    (finite F ζ hζ P C q).val 1 = localReference F ζ hζ P C q := by
  by_cases hq : q ∉ C.exceptional
  · rw [finite, dif_pos hq]
    exact spherical_one F ζ hζ P C q hq
  · rw [finite, dif_neg hq]
    exact (exists_section_one F ζ hζ P C q (localReference F ζ hζ P C q)).choose_spec

@[simp] theorem finite_one_one (q : HeightOneSpectrum (𝓞 F)) :
    ((finite F ζ hζ P C q).val 1).val 1 = 1 := by
  rw [finite_one, TorusReference.localReference_one]

theorem finite_right_fixed (q : HeightOneSpectrum (𝓞 F)) (hq : q ∉ C.exceptional)
    (k : (C.canonical q).iwasawa.compact.toOpenSubgroup)
    (g : KPLocalExceptionalConstruction.ActualCover F ζ hζ q) :
    (finite F ζ hζ P C q).val (g * k.val) = (finite F ζ hζ P C q).val g := by
  simpa only [finite, dif_pos hq] using spherical_right_fixed F ζ hζ P C q hq k g

theorem finite_has_level (q : HeightOneSpectrum (𝓞 F)) :
    ∃ J : CompactOpenLevel (KPLocalExceptionalConstruction.ActualCover F ζ hζ q),
      (J.toOpenSubgroup : Subgroup (KPLocalExceptionalConstruction.ActualCover F ζ hζ q)) ≤
        ((C.canonical q).iwasawa.compact.toOpenSubgroup : Subgroup _) ∧
      ∀ (k : J.toOpenSubgroup) g,
        (finite F ζ hζ P C q).val (g * k.val) = (finite F ζ hζ P C q).val g := by
  obtain ⟨U, hU⟩ := (finite F ζ hζ P C q).property.2
  let J : CompactOpenLevel (KPLocalExceptionalConstruction.ActualCover F ζ hζ q) :=
    ⟨(C.canonical q).iwasawa.compact.toOpenSubgroup ⊓ U,
      (C.canonical q).iwasawa.compact.isCompact.inter_right U.isClosed⟩
  exact ⟨J, inf_le_left, fun k g => congrFun (hU k.val k.property.2) g⟩

end DedekindZetaZeroFree.EisensteinReferenceSections.LocalSeed

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.LocalSectionCovariance
section








noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.EisensteinReferenceSections.LocalCovariance
open KPGlobalTorusFiniteStages
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P)

theorem finite_upper (q : HeightOneSpectrum (𝓞 F))
    (y : KPHilbert.Completion F (Sum.inr q))
    (g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) :
    (LocalSeed.finite F ζ hζ P C q).val
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
        (KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) y * g)) =
    (LocalSeed.finite F ζ hζ P C q).val
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) g) := by
  let S := C.canonical q
  let f := LocalSeed.finite F ζ hζ P C q
  have hf := f.property.1 (S.borel.upperRoot (Multiplicative.ofAdd y))
    (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) g)
  rw [KPLocalPrincipalSeries.upperRoot_trivial] at hf
  have hn := (S.openCell (C.polarization q)).upper_eq y
  change f.val (_ * _) = _ at hf
  rw [hn] at hf
  rw [map_mul]
  exact hf

theorem finite_scalar (q : HeightOneSpectrum (𝓞 F))
    (z : (KPHilbert.Completion F (Sum.inr q))ˣ)
    (g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) :
    (LocalSeed.finite F ζ hζ P C q).val
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
        (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inr q) z * g)) =
    (LocalSeed.finite F ζ hζ P C q).val
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) g) := by
  rw [map_mul]
  have hs : KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inr q) z) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (MonoidHom.mem_range.mpr ⟨z, rfl⟩)
  rw [hs, one_mul]

theorem finite_central (q : HeightOneSpectrum (𝓞 F)) (e : rootsOfUnity 3 F)
    (g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) :
    (LocalSeed.finite F ζ hζ P C q).val
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
        (KPLocalCover.centralInjection F ζ hζ (Sum.inr q) e * g)) =
    (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ e : ℂ) •
      (LocalSeed.finite F ζ hζ P C q).val
        (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) g) := by
  let S := C.canonical q
  let B := S.openCell (C.polarization q)
  let f := LocalSeed.finite F ζ hζ P C q
  have hv := f.property.1 (S.borel.torus (B.centralTorus e))
    (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) g)
  have hs : KPLocalPrincipalSeries.inducingScalar S.borel 0
      (S.borel.torus (B.centralTorus e)) = 1 := by
    simp [KPLocalPrincipalSeries.inducingScalar, KPLocalPrincipalSeries.deltaHalf,
      KPLocalPrincipalSeries.normPower, S.borel.retract_torus, B.central_coordinate,
      KPLocalPrincipalSeries.localAbs_one]
  change f.val (_ * _) = _ at hv
  rw [B.central_eq] at hv
  change f.val _ = KPLocalPrincipalSeries.inducingScalar S.borel 0
    (S.borel.torus (B.centralTorus e)) •
      KPLocalPrincipalSeries.borelAction S.borel (C.polarization q) .plus
        (S.borel.torus (B.centralTorus e)) (f.val _) at hv
  rw [hs, one_smul, B.genuine] at hv
  rw [map_mul]
  rw [S.openCell_ordinary (C.polarization q)] at hv
  exact hv

def complexMatrix (w : InfinitePlace F)
    (g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w)) :
    KPCplxCharacterHaar.ComplexGL2 :=
  Matrix.GeneralLinearGroup.map
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom g.g

def arch (w : InfinitePlace F)
    (g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w)) : ℂ :=
  (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ g.epsilon : ℂ) *
    KPCplxPrincipalSeriesCharts.sphericalSection
      KPCplxPrincipalSeriesCharts.positiveParameter (complexMatrix F ζ hζ w g)

@[simp] theorem arch_one (w : InfinitePlace F) : arch F ζ hζ w 1 = 1 := by
  simp [arch, complexMatrix, KPLocalCover.one_g, KPLocalCover.one_epsilon,
    KPCplxPrincipalSeriesCharts.sphericalSection_one]

theorem arch_central (w : InfinitePlace F) (e : rootsOfUnity 3 F)
    (g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w)) :
    arch F ζ hζ w (KPLocalCover.centralInjection F ζ hζ (Sum.inl w) e * g) =
      (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ e : ℂ) * arch F ζ hζ w g := by
  have he : (KPLocalCover.centralInjection F ζ hζ (Sum.inl w) e * g).epsilon = e * g.epsilon := by
    change e * g.epsilon * KPLocalCover.sigmaTwo F ζ hζ (Sum.inl w) 1 g.g = _
    rw [KPLocalChartTopology.complex_sigmaTwo_eq_one, mul_one]
  have hm : complexMatrix F ζ hζ w (KPLocalCover.centralInjection F ζ hζ (Sum.inl w) e * g) =
      complexMatrix F ζ hζ w g := by
    unfold complexMatrix
    congr 1
    exact one_mul g.g
  simp only [arch, he, hm, map_mul, Units.val_mul]
  ring

theorem arch_upper (w : InfinitePlace F)
    (y : KPHilbert.Completion F (Sum.inl w))
    (g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w)) :
    arch F ζ hζ w (KPStandardLocalRootLifts.N F ζ hζ (Sum.inl w) y * g) =
      arch F ζ hζ w g := by
  have he : (KPStandardLocalRootLifts.N F ζ hζ (Sum.inl w) y * g).epsilon = g.epsilon := by
    change 1 * g.epsilon * KPLocalCover.sigmaTwo F ζ hζ (Sum.inl w) _ _ = _
    rw [KPLocalChartTopology.complex_sigmaTwo_eq_one]
    simp
  let y' := (InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F ζ hζ w)) y
  have hm : complexMatrix F ζ hζ w (KPStandardLocalRootLifts.N F ζ hζ (Sum.inl w) y * g) =
      KPCplxPrincipalSeriesCharts.upperTriangular 1 1 y' * complexMatrix F ζ hζ w g := by
    unfold complexMatrix
    change Matrix.GeneralLinearGroup.map _ (_ * g.g) = _
    rw [map_mul]
    congr 1
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KPStandardLocalRootLifts.N, KubotaRankTwo.n,
        Matrix.GeneralLinearGroup.map, KPCplxPrincipalSeriesCharts.upperTriangular, y']
  unfold arch
  rw [he, hm, (KPCplxPrincipalSeriesCharts.sphericalSection
    KPCplxPrincipalSeriesCharts.positiveParameter).property.1]
  simp [KPCplxPrincipalSeriesCharts.inductionWeight, KPCplxPrincipalSeriesCharts.complexAbs]

theorem arch_scalar (w : InfinitePlace F)
    (z : (KPHilbert.Completion F (Sum.inl w))ˣ)
    (g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w)) :
    arch F ζ hζ w (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inl w) z * g) =
      arch F ζ hζ w g := by
  have he : (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inl w) z * g).epsilon = g.epsilon := by
    change 1 * g.epsilon * KPLocalCover.sigmaTwo F ζ hζ (Sum.inl w) _ _ = _
    rw [KPLocalChartTopology.complex_sigmaTwo_eq_one]
    simp
  have hm : complexMatrix F ζ hζ w (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inl w) z * g) =
      Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom z) * complexMatrix F ζ hζ w g := by
    unfold complexMatrix
    change Matrix.GeneralLinearGroup.map _ (_ * g.g) = _
    rw [map_mul]
    congr 1
    apply Units.ext
    ext i j
    simp [KPScalarSplitCentral.scalarHom, KPScalarSplitCentral.scalarLift,
      KPScalarSplitCentral.scalarMatrix, KPLocalCover.sectionMap,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, Matrix.GeneralLinearGroup.map,
      Matrix.diagonal, Pi.algebraMap_def]
    split_ifs <;> simp
  unfold arch
  rw [he, hm, KPCplxPrincipalSeriesCharts.central_invariance]

theorem arch_right_su2 (w : InfinitePlace F)
    (k : KPCplxCharacterHaar.ComplexSU2)
    (g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w)) :
    arch F ζ hζ w (g * KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
      (Matrix.GeneralLinearGroup.map
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom
        (KPCplxCharacterHaar.complexSU2Embedding k))) = arch F ζ hζ w g := by
  have he : (g * KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
      (Matrix.GeneralLinearGroup.map
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom
        (KPCplxCharacterHaar.complexSU2Embedding k))).epsilon = g.epsilon := by
    rw [KPLocalCover.mul_epsilon, KPLocalCover.sectionMap_epsilon,
      KPLocalChartTopology.complex_sigmaTwo_eq_one]
    simp
  have hm : complexMatrix F ζ hζ w (g * KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
      (Matrix.GeneralLinearGroup.map
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom
        (KPCplxCharacterHaar.complexSU2Embedding k))) =
      complexMatrix F ζ hζ w g * KPCplxCharacterHaar.complexSU2Embedding k := by
    unfold complexMatrix
    rw [KPLocalCover.mul_g, map_mul]
    congr 1
    apply Units.ext
    ext i j
    simp [Matrix.GeneralLinearGroup.map, KPLocalCover.sectionMap]
  have hs := congrArg (fun f : KPCplxPrincipalSeriesCharts.PrincipalSeries
      KPCplxPrincipalSeriesCharts.positiveParameter => f (complexMatrix F ζ hζ w g))
    (KPCplxPrincipalSeriesCharts.sphericalSection_fixed
      KPCplxPrincipalSeriesCharts.positiveParameter
      ⟨_, ⟨k, rfl⟩⟩)
  change KPCplxPrincipalSeriesCharts.sphericalSection _
    (complexMatrix F ζ hζ w g * KPCplxCharacterHaar.complexSU2Embedding k) = _ at hs
  rw [arch, arch, he, hm, hs]

end DedekindZetaZeroFree.EisensteinReferenceSections.LocalCovariance

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.FiniteCompactOpenLevels
section






noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.EisensteinReferenceSections.FiniteLevels
open KPGlobalTorusFiniteStages KPAdelicCoverRestrictedProduct
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P)

def localLevel (q : HeightOneSpectrum (𝓞 F)) :
    CompactOpenLevel (KPLocalExceptionalConstruction.ActualCover F ζ hζ q) :=
  if h : q ∈ C.exceptional then (LocalSeed.finite_has_level F ζ hζ P C q).choose
  else (C.canonical q).iwasawa.compact

theorem local_fixed (q : HeightOneSpectrum (𝓞 F))
    (k : (localLevel F ζ hζ P C q).toOpenSubgroup)
    (g : KPLocalExceptionalConstruction.ActualCover F ζ hζ q) :
    (LocalSeed.finite F ζ hζ P C q).val (g * k.val) =
      (LocalSeed.finite F ζ hζ P C q).val g := by
  by_cases h : q ∈ C.exceptional
  · exact (LocalSeed.finite_has_level F ζ hζ P C q).choose_spec.2
      ⟨k.val, by simpa only [localLevel, dif_pos h] using k.property⟩ g
  · exact LocalSeed.finite_right_fixed F ζ hζ P C q h
      ⟨k.val, by simpa only [localLevel, dif_neg h] using k.property⟩ g

theorem localLevel_standard : ∀ᶠ q in Filter.cofinite,
    (localLevel F ζ hζ P C q).toOpenSubgroup.toSubgroup =
      pglCompact F ζ hζ (Sum.inr q) := by
  filter_upwards [C.exceptional.finite_toSet.eventually_cofinite_notMem,
    (bad_finite F).eventually_cofinite_notMem] with q hq hb
  obtain ⟨ht, hc⟩ := C.actual_compact q hq
  have hq' : q ∉ C.exceptional := hq
  simp only [localLevel, dif_neg hq']
  rw [hc]
  change (KPLocalExceptionalConstruction.actualGoodCompactSplit F ζ hζ q ht).range =
    (finiteCompact F ζ hζ q).map (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q))
  simp only [finiteCompact, dif_neg hb]
  rw [KPLocalExceptionalConstruction.actualGoodCompactSplit, MonoidHom.range_comp]

def productLevel : ActualFiniteFactor.ProductLevelData F ζ hζ where
  localLevel := localLevel F ζ hζ P C
  cofinally_standard := localLevel_standard F ζ hζ P C

theorem raw_local_fixed (u : RestrictedCover F ζ hζ)
    (hu : u ∈ ActualFiniteFactor.productTuples F ζ hζ (productLevel F ζ hζ P C))
    (q : HeightOneSpectrum (𝓞 F))
    (g : KPLocalExceptionalConstruction.ActualCover F ζ hζ q) :
    (LocalSeed.finite F ζ hζ P C q).val
      (g * KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (u (Sum.inr q))) =
        (LocalSeed.finite F ζ hζ P C q).val g := by
  exact local_fixed F ζ hζ P C q
    ⟨_, (Subgroup.mem_iInf.mp hu.2) q⟩ g

end DedekindZetaZeroFree.EisensteinReferenceSections.FiniteLevels

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.LocalSectionValues
section






noncomputable section
open scoped Classical NumberField NNReal
open NumberField IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.EisensteinReferenceSections.LocalTorus
open KPGlobalTorusFiniteStages
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P)

 theorem finite (q : HeightOneSpectrum (𝓞 F))
    (u g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))
    (t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (ht : t.val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) u) :
    (LocalSeed.finite F ζ hζ P C q).val
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (u * g)) =
    KPLocalPrincipalSeries.deltaHalf (C.canonical q).borel
      ((C.canonical q).borel.torus t) •
    localTau F ζ hζ P C q t ((LocalSeed.finite F ζ hζ P C q).val
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) g)) := by
  let S := C.canonical q
  let f := LocalSeed.finite F ζ hζ P C q
  have hf := f.property.1 (S.borel.torus t)
    (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) g)
  change f.val (_ * _) = KPLocalPrincipalSeries.inducingScalar S.borel 0 (S.borel.torus t) •
    KPLocalStoneVonNeumann.tau (C.polarization q) (S.borel.retract (S.borel.torus t)) (f.val _) at hf
  rw [S.torus_full, ht, S.borel.retract_torus] at hf
  rw [map_mul]
  simpa only [S, f, localTau, KPLocalPrincipalSeries.inducingScalar,
    KPLocalPrincipalSeries.normPower, zero_mul, Complex.exp_zero, mul_one] using hf

 theorem arch (w : InfinitePlace F)
    (u g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w)) (a d : ℂˣ) (b : ℂ)
    (hu : LocalCovariance.complexMatrix F ζ hζ w u =
      KPCplxPrincipalSeriesCharts.upperTriangular a d b) :
    LocalCovariance.arch F ζ hζ w (u * g) =
      (KPCplxPrincipalSeriesCharts.inductionWeight KPCplxPrincipalSeriesCharts.positiveParameter a d : ℂ) *
      (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ u.epsilon : ℂ) *
      LocalCovariance.arch F ζ hζ w g := by
  have he : (u * g).epsilon = u.epsilon * g.epsilon := by
    rw [KPLocalCover.mul_epsilon, KPLocalChartTopology.complex_sigmaTwo_eq_one, mul_one]
  have hm : LocalCovariance.complexMatrix F ζ hζ w (u*g) =
      LocalCovariance.complexMatrix F ζ hζ w u * LocalCovariance.complexMatrix F ζ hζ w g := by
    unfold LocalCovariance.complexMatrix
    exact map_mul _ _ _
  unfold LocalCovariance.arch
  rw [he, hm, hu, (KPCplxPrincipalSeriesCharts.sphericalSection
    KPCplxPrincipalSeriesCharts.positiveParameter).property.1, map_mul, Units.val_mul]
  ring

 theorem finite_deltaHalf (q : HeightOneSpectrum (𝓞 F))
    (t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q) :
    KPLocalPrincipalSeries.deltaHalf (C.canonical q).borel
      ((C.canonical q).borel.torus t) =
    (Real.rpow (KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q)
      ((C.canonical q).borel.coordinate t)) (1/2 : ℝ) : ℂ) := by
  unfold KPLocalPrincipalSeries.deltaHalf
  rw [(C.canonical q).borel.retract_torus]
  have hb := congrArg (fun u : ℂˣ => (u : ℂ))
    (ProductPolarization.fullnorm_bridgefinite F q
      ((C.canonical q).borel.coordinate t))
  let y := (C.canonical q).borel.coordinate t
  have hgpos : 0 < ((KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q) y : ℝ≥0) : ℝ) := by
    exact_mod_cast KPGlobalCenterRationalCharacter.localAbs_pos F (Sum.inr q) y
  have hlpos := KPLocalPrincipalSeries.localAbs_pos (KPLocalExceptionalConstruction.LocalField F q) y
  have hbc : ((Real.rpow ((KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q) y : ℝ≥0) : ℝ) (1/6 : ℝ)) : ℂ) =
      Complex.exp ((1/6 : ℂ) * (Real.log (KPLocalPrincipalSeries.localAbs
        (KPLocalExceptionalConstruction.LocalField F q) y) : ℂ)) := hb
  have hn := congrArg norm hbc
  rw [Complex.norm_exp] at hn
  have hnorm : KPLocalPrincipalSeries.localAbs (KPLocalExceptionalConstruction.LocalField F q) y =
      ((KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q) y : ℝ≥0) : ℝ) := by
    have hh : ((KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q) y : ℝ≥0) : ℝ) ^ (1/6 : ℝ) =
        (KPLocalPrincipalSeries.localAbs (KPLocalExceptionalConstruction.LocalField F q) y) ^ (1/6 : ℝ) := by
      rw [Real.rpow_def_of_pos hlpos]
      norm_num [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hgpos _),
        Complex.mul_re, mul_comm] at hn ⊢
      exact hn
    exact ((Real.rpow_left_inj (le_of_lt hgpos) (le_of_lt hlpos)
      (by norm_num : (1/6:ℝ) ≠ 0)).mp hh).symm
  unfold KPLocalPrincipalSeries.normPower
  change Complex.exp ((1/2 : ℂ) * (Real.log (KPLocalPrincipalSeries.localAbs
    (KPLocalExceptionalConstruction.LocalField F q) y) : ℂ)) =
    ((Real.rpow ((KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q) y : ℝ≥0) : ℝ) (1/2 : ℝ)) : ℂ)
  rw [hnorm, Real.rpow_eq_pow, Real.rpow_def_of_pos hgpos]
  simp only [Complex.ofReal_exp, Complex.ofReal_mul]
  congr 1
  push_cast
  ring

end DedekindZetaZeroFree.EisensteinReferenceSections.LocalTorus

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Borel.RootAndTorusCovariance
section







noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources TensorActionSource KPGlobalTorusFiniteStages
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _

theorem localValue_upperRoot (p : KPHilbert.Place F) (f : Plus R N P C p)
    (y : KPHilbert.Completion F p)
    (g : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 p) :
    localValue R N P C p (KPStandardLocalRootLifts.N F R.A.zeta12
      R.A.primitive_zeta12 p y * g) f = localValue R N P C p g f := by
  cases p with
  | inr q =>
    let T := (imageData R N P C q).inducing
    have hf := f.property.1 (T.borel.upperRoot (Multiplicative.ofAdd y))
      (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) g)
    rw [KPLocalPrincipalSeries.upperRoot_trivial] at hf
    have hn := (T.openCell T.polarization).upper_eq y
    change f.val (_ * _) = _ at hf
    rw [hn] at hf
    change f.val (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12
      (Sum.inr q) (_ * _)) = _
    rw [map_mul]
    exact hf
  | inl w =>
    have he : (KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12
        (Sum.inl w) y * g).epsilon = g.epsilon := by
      change 1 * g.epsilon * KPLocalCover.sigmaTwo F R.A.zeta12
        R.A.primitive_zeta12 (Sum.inl w) _ _ = _
      rw [KPLocalChartTopology.complex_sigmaTwo_eq_one]
      simp
    let y' := (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w)) y
    have hm : complexMatrix R w (KPStandardLocalRootLifts.N F R.A.zeta12
        R.A.primitive_zeta12 (Sum.inl w) y * g) =
        KPCplxPrincipalSeriesCharts.upperTriangular 1 1 y' * complexMatrix R w g := by
      unfold complexMatrix
      change Matrix.GeneralLinearGroup.map _ (_ * g.g) = _
      rw [map_mul]
      congr 1
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [KPStandardLocalRootLifts.N, KubotaRankTwo.n,
          Matrix.GeneralLinearGroup.map, KPCplxPrincipalSeriesCharts.upperTriangular, y']
    change (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12
      R.A.primitive_zeta12 _ : ℂ) * f.val _ = _
    rw [he, hm, f.val.property.1]
    simp [KPCplxPrincipalSeriesCharts.inductionWeight,
      KPCplxPrincipalSeriesCharts.complexAbs, localValue]

theorem rawCoreVector_rootTuple (x : PlusCore R N P C)
    (y : KPAdelicCoverRestrictedProduct.Adeles F) (g : Raw R) :
    rawCoreVector R N P C (KPGlobalTorusFunctionData.rootTuple F R.A.zeta12
      R.A.primitive_zeta12 y * g) x = rawCoreVector R N P C g x := by
  letI : Nonempty (RestrictedTensorSimple.Level (bad R P C)) := ⟨⟨bad R P C, le_rfl⟩⟩
  obtain ⟨s, z, rfl⟩ := Module.DirectLimit.exists_of x
  apply rawCoreVector_congr
  intro p f
  exact localValue_upperRoot R N P C p f _ (g p)

theorem quotientCoreVector_upperRoot (x : PlusCore R N P C)
    (y : KPAdelicCoverRestrictedProduct.Adeles F) (g : Group R) :
    quotientCoreVector R N P C x (KPGlobalTorusFunctionData.N F R.A.zeta12
      R.A.primitive_zeta12 y * g) = quotientCoreVector R N P C x g := by
  induction g using QuotientGroup.induction_on with
  | H g =>
    induction g using QuotientGroup.induction_on with
    | H g =>
      change quotientCoreVector R N P C x
        (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
          (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12
            (KPGlobalTorusFunctionData.rootTuple F R.A.zeta12 R.A.primitive_zeta12 y)) *
          KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
            (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 g)) = _
      rw [← map_mul, ← map_mul, quotientCoreVector_raw]
      exact rawCoreVector_rootTuple R N P C x y g

theorem quotientRationalEvaluator_upperRoot (x : PlusCore R N P C)
    (y : KPAdelicCoverRestrictedProduct.Adeles F) (g : Group R) :
    quotientRationalEvaluator R N P C x (KPGlobalTorusFunctionData.N F R.A.zeta12
      R.A.primitive_zeta12 y * g) = quotientRationalEvaluator R N P C x g := by
  change comparisonSmooth R P C (quotientCoreVector R N P C x _) = _
  rw [quotientCoreVector_upperRoot]
  rfl

theorem localValue_finite_torus (q : KPFinitePlace F) (f : Plus R N P C (Sum.inr q))
    (u g : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))
    (t : KPLocalExceptionalConstruction.actualTorus F R.A.zeta12 R.A.primitive_zeta12 q)
    (ht : t.val = KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) u) :
    localValue R N P C (Sum.inr q) (u * g) f =
      KPLocalPrincipalSeries.deltaHalf (C.canonical q).borel ((C.canonical q).borel.torus t) •
        localTau F R.A.zeta12 R.A.primitive_zeta12 P C q t
          (localValue R N P C (Sum.inr q) g f) := by
  let T := (imageData R N P C q).inducing
  have hf := f.property.1 (T.borel.torus t)
    (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) g)
  change f.val (_ * _) = KPLocalPrincipalSeries.inducingScalar T.borel 0 (T.borel.torus t) •
    KPLocalStoneVonNeumann.tau T.polarization (T.borel.retract (T.borel.torus t)) (f.val _) at hf
  rw [T.torus_full, ht, T.borel.retract_torus] at hf
  change f.val (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) (_ * _)) = _
  rw [map_mul]
  simpa only [T, imageData, localTau, localValue, LinearMap.coe_mk, AddHom.coe_mk,
    KPLocalPrincipalSeries.inducingScalar,
    KPLocalPrincipalSeries.normPower, zero_mul, Complex.exp_zero, mul_one] using hf

theorem localValue_arch_torus (w : InfinitePlace F) (f : Plus R N P C (Sum.inl w))
    (u g : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w))
    (a d : ℂˣ) (b : ℂ)
    (hu : complexMatrix R w u = KPCplxPrincipalSeriesCharts.upperTriangular a d b) :
    localValue R N P C (Sum.inl w) (u * g) f =
      (KPCplxPrincipalSeriesCharts.inductionWeight KPCplxPrincipalSeriesCharts.positiveParameter a d : ℂ) *
        (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12 R.A.primitive_zeta12 u.epsilon : ℂ) *
          localValue R N P C (Sum.inl w) g f := by
  have he : (u * g).epsilon = u.epsilon * g.epsilon := by
    rw [KPLocalCover.mul_epsilon, KPLocalChartTopology.complex_sigmaTwo_eq_one, mul_one]
  have hm : complexMatrix R w (u * g) = complexMatrix R w u * complexMatrix R w g := by
    unfold complexMatrix
    exact map_mul _ _ _
  change (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12
    R.A.primitive_zeta12 _ : ℂ) * f.val _ = _
  rw [he, hm, hu, f.val.property.1, map_mul, Units.val_mul]
  simp only [localValue, LinearMap.coe_mk, AddHom.coe_mk]
  ring

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.RationalPeriodization.EvaluatorInjectivity
section






noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources TensorActionSource KPGlobalTorusFiniteStages

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _

def supportedRaw (s : Finset (KPHilbert.Place F))
    (a : ∀ p : s, KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 p) : Raw R :=
  ⟨fun p => if h : p ∈ s then a ⟨p, h⟩ else 1, by
    filter_upwards [s.eventually_cofinite_notMem] with p hp
    change (if h : p ∈ s then a ⟨p, h⟩ else 1) ∈
      KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 p
    rw [dif_neg hp]
    exact Subgroup.one_mem _⟩

@[simp] theorem supportedRaw_mem (s : Finset (KPHilbert.Place F))
    (a : ∀ p : s, KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 p) (p : s) :
    supportedRaw R s a p = a p := by simp [supportedRaw, p.property]

@[simp] theorem supportedRaw_tail (s : Finset (KPHilbert.Place F))
    (a : ∀ p : s, KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 p)
    (p : KPHilbert.Place F) (hp : p ∉ s) : supportedRaw R s a p = 1 := by
  simp [supportedRaw, hp]

theorem localValue_reference_one (p : KPHilbert.Place F) (hp : p ∉ bad R P C) :
    localValue R N P C p 1 (plusReference R N P C p) = reference R P C p := by
  cases p with
  | inl w => exact False.elim (hp (arch_bad R P C w))
  | inr q =>
    change (plusReference R N P C (Sum.inr q)).val
      (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) 1) = _
    rw [map_one]
    exact plusReference_one R N P C q hp

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Cusps.MeanZeroWeightedEnergy
section







noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace DedekindZetaZeroFree
namespace KPMeanZeroWeightedEnergy

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
  (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))

structure End where
  atlas : KPFiniteCuspAtlas.Atlas F ζ hζ hF U
  component : Fin atlas.componentCount
  cusp : Fin (atlas.cuspAtlas component).cuspCount

namespace End
variable {F ζ hζ hF U} (E : End F ζ hζ hF U)

abbrev componentAtlas := E.atlas.cuspAtlas E.component
abbrev representative := E.atlas.representative E.component
abbrev line := E.atlas.line E.component
abbrev arithmeticGroup := KPCuspGenuineMonodromy.Component F ζ hζ U E.representative
abbrev parabolicGroup := KPCuspArithmetic.conjugatedStabilizer F E.arithmeticGroup
  (E.componentAtlas.cusp E.cusp) (E.componentAtlas.representative E.cusp)
abbrev parabolic := E.componentAtlas.parabolic E.cusp
abbrev geometry := E.componentAtlas.geometry E.cusp
abbrev rho := E.line.rho.comp (KPCuspGenuineMonodromy.cuspInclusion F E.arithmeticGroup
  (E.componentAtlas.cusp E.cusp) (E.componentAtlas.representative E.cusp))
abbrev monodromy := E.componentAtlas.monodromy E.cusp
abbrev KernelTorus := KPCuspGenuineMonodromy.KernelTorus E.parabolicGroup E.parabolic E.rho

def measure : Measure (KPCuspCharts.Coordinates F) :=
  ((volume.prod E.geometry.shapeMeasure).prod
    (KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F))).restrict
      {p | p.1 ∈ E.geometry.fundamentalDomain}

end End

def archCoordinates (d : ℕ) (p : HyperbolicChart.Space d) : KPArch.Space d :=
  fun i => (⟨p (i, 0), p (i, 1)⟩, p (i, 2))

def realCoordinates (d : ℕ) (p : KPArch.Space d) : HyperbolicChart.Space d :=
  WithLp.toLp 2 (fun j => ![(p j.1).1.re, (p j.1).1.im, (p j.1).2] j.2)

variable {F ζ hζ hF U} (E : End F ζ hζ hF U)

structure Section (T : ℝ) where
  val : KPArch.Space (KPCuspLogShape.dimension F) → ℂ
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) val
    {x | T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) x}
  fiber : ∀ x, T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) x →
    val x ∈ KPCuspGenuineMonodromy.scalarFiber F ζ hζ U
  equivariant : ∀ (s : E.parabolicGroup) x,
    T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) x →
    val (KPCuspSiegel.action F (s : KPCuspArithmetic.PGL2 F) x) =
      (KPCuspGenuineMonodromy.chi F ζ hζ (E.rho s) : ℂ) * val x

namespace Section
variable {E} {T : ℝ} (v : Section E T)

def scalar (p : KPCuspCharts.Coordinates F) : ℂ := v.val (KPCuspCharts.toArch F p)

def gradientSq (p : KPCuspCharts.Coordinates F) : ℝ :=
  let w := HyperbolicChart.differential (KPCuspLogShape.dimension F)
    (v.val ∘ archCoordinates (KPCuspLogShape.dimension F))
    (realCoordinates (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p))
  ∑ i, ∑ k, ‖w i k‖ ^ 2

def laplacian (p : KPCuspCharts.Coordinates F) : ℂ :=
  HyperbolicChart.laplacian (KPCuspLogShape.dimension F)
    (v.val ∘ archCoordinates (KPCuspLogShape.dimension F))
    (realCoordinates (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p))

def horizontalSlice (b : KPCuspCharts.Shape F) (t : Set.Ioi T) :
    KPCuspGenuineMonodromy.horizontalSections (ζ := ζ) (hζ := hζ)
      E.parabolicGroup E.parabolic E.rho (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U) :=
  ⟨fun y => v.scalar ((y,b),t.val), by
    constructor
    · intro y
      apply v.fiber
      rw [KPCuspCharts.toArch_meanHeight F E.geometry.positive_dimension]
      exact t.property
    · intro x y
      have hh : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
          (KPCuspCharts.toArch F ((y,b),t.val)) := by
        rw [KPCuspCharts.toArch_meanHeight F E.geometry.positive_dimension]
        exact t.property
      simpa only [scalar, E.geometry.unipotent_action] using
        v.equivariant (E.parabolic.inclusion (Multiplicative.ofAdd x))
          (KPCuspCharts.toArch F ((y,b),t.val)) hh⟩

def torusSlice (b : KPCuspCharts.Shape F) (t : Set.Ioi T) : E.KernelTorus → ℂ :=
  (E.monodromy.realization.symm (v.horizontalSlice b t)).val

end Section

def forcingMass {T : ℝ} (g : Section E T) (A R : ℝ) : ℝ≥0∞ :=
  ∫⁻ p in {p : KPCuspCharts.Coordinates F | R < p.2},
    ENNReal.ofReal (Real.exp (2 * A * p.2) * ‖g.scalar p‖ ^ 2) ∂E.measure

def energy {T : ℝ} (v : Section E T) (A R : ℝ) : ℝ≥0∞ :=
  ∫⁻ p in {p : KPCuspCharts.Coordinates F | R < p.2},
    ENNReal.ofReal (Real.exp (2 * A * p.2) *
      (‖v.scalar p‖ ^ 2 + v.gradientSq p)) ∂E.measure

def IsCutoff (T : ℝ) (η : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ tsupport η ⊆ Set.Ioi T

def average {T : ℝ} (μ : Measure E.KernelTorus) (v : Section E T)
    (b : KPCuspCharts.Shape F) (t : Set.Ioi T) : ℂ :=
  ∫ y, v.torusSlice b t y ∂μ

def MeanZero {T : ℝ} (μ : Measure E.KernelTorus) (v : Section E T) : Prop :=
  ∀ b t, average E μ v b t = 0

structure AnalyticAdapter where
  fiberMeasure : Measure E.KernelTorus
  fiberHaar : fiberMeasure.IsAddHaarMeasure
  fiberProbability : IsProbabilityMeasure fiberMeasure
  slice_integrable : ∀ {T : ℝ} (v : Section E T) b t,
    Integrable (v.torusSlice b t) fiberMeasure

  compact_integrable : ∀ {T : ℝ} (v : Section E T) (η : ℝ → ℝ), IsCutoff T η →
    Integrable (fun p => η p.2 ^ 2 * v.gradientSq p) E.measure ∧
    Integrable (fun p => deriv η p.2 ^ 2 * ‖v.scalar p‖ ^ 2) E.measure ∧
    Integrable (fun p => Real.exp (2 * p.2) * η p.2 ^ 2 * ‖v.scalar p‖ ^ 2) E.measure ∧
    Integrable (fun p => η p.2 ^ 2 *
      (star (v.scalar p) * v.laplacian p).re) E.measure

  cutoffEnergy : ∀ {T : ℝ} (v : Section E T) (η : ℝ → ℝ), IsCutoff T η →
    ∃ q : ℝ, 0 ≤ q ∧
      q = (∫ p, η p.2 ^ 2 * (star (v.scalar p) * v.laplacian p).re ∂E.measure) +
        (KPCuspLogShape.dimension F : ℝ)⁻¹ *
          (∫ p, deriv η p.2 ^ 2 * ‖v.scalar p‖ ^ 2 ∂E.measure) ∧
      (∫ p, η p.2 ^ 2 * v.gradientSq p ∂E.measure) ≤
        2 * q + 2 * (KPCuspLogShape.dimension F : ℝ)⁻¹ *
          (∫ p, deriv η p.2 ^ 2 * ‖v.scalar p‖ ^ 2 ∂E.measure)
  potential : ℝ
  positive_potential : 0 < potential

  meanZero_coercivity : ∀ {T : ℝ} (v : Section E T),
    MeanZero E fiberMeasure v → ∀ (η : ℝ → ℝ), IsCutoff T η →
    potential * (∫ p, Real.exp (2 * p.2) * η p.2 ^ 2 * ‖v.scalar p‖ ^ 2 ∂E.measure) ≤
      (∫ p, η p.2 ^ 2 * v.gradientSq p ∂E.measure)

theorem IsCutoff.exp_mul {T : ℝ} {η : ℝ → ℝ} (hη : IsCutoff T η)
    (b : ℝ) : IsCutoff T (fun t => Real.exp (b * t) * η t) := by
  refine ⟨((contDiff_const.mul contDiff_id).exp).mul hη.1, ?_, ?_⟩
  · exact hη.2.1.mul_left
  · exact (tsupport_mul_subset_right).trans hη.2.2

theorem cutoff_mass_integrable (D : AnalyticAdapter E) {T : ℝ}
    (v : Section E T) (η : ℝ → ℝ) (hη : IsCutoff T η) :
    Integrable (fun p => η p.2 ^ 2 * ‖v.scalar p‖ ^ 2) E.measure := by
  have hi := (D.compact_integrable v _ (hη.exp_mul (-1))).2.2.1
  convert hi using 1
  funext p
  rw [mul_pow]
  have hexp : Real.exp (2 * p.2) * Real.exp (-1 * p.2) ^ 2 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  calc
    η p.2 ^ 2 * ‖v.scalar p‖ ^ 2 = 1 * (η p.2 ^ 2 * ‖v.scalar p‖ ^ 2) := by ring
    _ = Real.exp (2 * p.2) * (Real.exp (-1 * p.2) ^ 2 * η p.2 ^ 2) *
        ‖v.scalar p‖ ^ 2 := by
      calc
        _ = (Real.exp (2 * p.2) * Real.exp (-1 * p.2) ^ 2) *
            (η p.2 ^ 2 * ‖v.scalar p‖ ^ 2) := by rw [hexp]
        _ = _ := by ring

theorem laplacian_pairing_bound {T : ℝ} (v g : Section E T)
    (z : ℂ) {Z : ℝ} (hz : ‖z‖ ≤ Z) (p : KPCuspCharts.Coordinates F)
    (heq : v.laplacian p - z * v.scalar p = g.scalar p) :
    (star (v.scalar p) * v.laplacian p).re ≤
      (1 / 2 : ℝ) * ‖g.scalar p‖ ^ 2 + (Z + 1 / 2) * ‖v.scalar p‖ ^ 2 := by
  have he : v.laplacian p = g.scalar p + z * v.scalar p := by
    linear_combination heq
  rw [he, mul_add, Complex.add_re]
  have hvg : (star (v.scalar p) * g.scalar p).re ≤
      ‖v.scalar p‖ * ‖g.scalar p‖ := by
    simpa only [norm_mul, norm_star] using
      Complex.re_le_norm (star (v.scalar p) * g.scalar p)
  have hvz : (star (v.scalar p) * (z * v.scalar p)).re ≤ Z * ‖v.scalar p‖ ^ 2 := by
    calc
      _ ≤ ‖star (v.scalar p) * (z * v.scalar p)‖ := Complex.re_le_norm _
      _ = ‖z‖ * ‖v.scalar p‖ ^ 2 := by rw [norm_mul, norm_mul, norm_star]; ring
      _ ≤ Z * ‖v.scalar p‖ ^ 2 := mul_le_mul_of_nonneg_right hz (sq_nonneg _)
  nlinarith [sq_nonneg (‖v.scalar p‖ - ‖g.scalar p‖)]

theorem cutoff_pairing_bound {T : ℝ} (v g : Section E T)
    (z : ℂ) {Z : ℝ} (hz : ‖z‖ ≤ Z)
    (heq : ∀ p : KPCuspCharts.Coordinates F, T < p.2 →
      v.laplacian p - z * v.scalar p = g.scalar p)
    (η : ℝ → ℝ) (hη : IsCutoff T η) (p : KPCuspCharts.Coordinates F) :
    η p.2 ^ 2 * (star (v.scalar p) * v.laplacian p).re ≤
      η p.2 ^ 2 * ((1 / 2 : ℝ) * ‖g.scalar p‖ ^ 2 +
        (Z + 1 / 2) * ‖v.scalar p‖ ^ 2) := by
  by_cases hp : η p.2 = 0
  · simp [hp]
  · have ht : T < p.2 := hη.2.2 (subset_tsupport η (Function.mem_support.mpr hp))
    exact mul_le_mul_of_nonneg_left (laplacian_pairing_bound E v g z hz p (heq p ht))
      (sq_nonneg _)

theorem cutoff_gradient_bound (D : AnalyticAdapter E) {T : ℝ}
    (v : Section E T) (η : ℝ → ℝ) (hη : IsCutoff T η) :
    (∫ p, η p.2 ^ 2 * v.gradientSq p ∂E.measure) ≤
      2 * (∫ p, η p.2 ^ 2 * (star (v.scalar p) * v.laplacian p).re ∂E.measure) +
      4 * (KPCuspLogShape.dimension F : ℝ)⁻¹ *
        (∫ p, deriv η p.2 ^ 2 * ‖v.scalar p‖ ^ 2 ∂E.measure) := by
  obtain ⟨q, _, hq, hgrad⟩ := D.cutoffEnergy v η hη
  rw [hq] at hgrad
  nlinarith

theorem cutoff_equation_energy (D : AnalyticAdapter E) {T : ℝ}
    (v g : Section E T) (z : ℂ) {Z : ℝ} (hz : ‖z‖ ≤ Z)
    (heq : ∀ p : KPCuspCharts.Coordinates F, T < p.2 →
      v.laplacian p - z * v.scalar p = g.scalar p)
    (η : ℝ → ℝ) (hη : IsCutoff T η) :
    (∫ p, η p.2 ^ 2 * v.gradientSq p ∂E.measure) ≤
      (∫ p, η p.2 ^ 2 * ‖g.scalar p‖ ^ 2 ∂E.measure) +
      (2 * Z + 1) * (∫ p, η p.2 ^ 2 * ‖v.scalar p‖ ^ 2 ∂E.measure) +
      4 * (KPCuspLogShape.dimension F : ℝ)⁻¹ *
        (∫ p, deriv η p.2 ^ 2 * ‖v.scalar p‖ ^ 2 ∂E.measure) := by
  have hg := cutoff_mass_integrable E D g η hη
  have hv := cutoff_mass_integrable E D v η hη
  have hi := (D.compact_integrable v η hη).2.2.2
  have hsum := (hg.const_mul (1 / 2 : ℝ)).add (hv.const_mul (Z + 1 / 2))
  have hb : (∫ p, η p.2 ^ 2 * (star (v.scalar p) * v.laplacian p).re ∂E.measure) ≤
      (1 / 2 : ℝ) * (∫ p, η p.2 ^ 2 * ‖g.scalar p‖ ^ 2 ∂E.measure) +
      (Z + 1 / 2) * (∫ p, η p.2 ^ 2 * ‖v.scalar p‖ ^ 2 ∂E.measure) := by
    calc
      _ ≤ ∫ p, (1 / 2 : ℝ) * (η p.2 ^ 2 * ‖g.scalar p‖ ^ 2) +
          (Z + 1 / 2) * (η p.2 ^ 2 * ‖v.scalar p‖ ^ 2) ∂E.measure := by
        apply integral_mono hi hsum
        intro p
        convert cutoff_pairing_bound E v g z hz heq η hη p using 1 <;>
          dsimp only [Pi.add_apply] <;> ring
      _ = _ := by rw [integral_add (hg.const_mul _) (hv.const_mul _),
          integral_const_mul, integral_const_mul]
  have hgrad := cutoff_gradient_bound E D v η hη
  nlinarith

theorem Section.gradientSq_nonneg {T : ℝ} (v : Section E T)
    (p : KPCuspCharts.Coordinates F) : 0 ≤ v.gradientSq p := by
  unfold Section.gradientSq
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_mono_radius {T : ℝ} (v : Section E T) (A : ℝ)
    {R S : ℝ} (hRS : R ≤ S) : energy E v A S ≤ energy E v A R := by
  unfold energy
  apply lintegral_mono'
  · exact Measure.restrict_mono (fun p hp => lt_of_le_of_lt hRS hp) le_rfl
  · exact le_rfl

theorem energy_tail_of_weighted_bound {T : ℝ} (v : Section E T)
    {A T1 B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : energy E v A T1 ≤ ENNReal.ofReal B)
    {R : ℝ} (hR : T1 ≤ R) :
    energy E v 0 R ≤ ENNReal.ofReal (B * Real.exp (-2 * A * R)) := by
  have hpoint (p : KPCuspCharts.Coordinates F) (hp : R < p.2) :
      ENNReal.ofReal (Real.exp (2 * 0 * p.2) *
        (‖v.scalar p‖ ^ 2 + v.gradientSq p)) ≤
      ENNReal.ofReal (Real.exp (-2 * A * R)) *
        ENNReal.ofReal (Real.exp (2 * A * p.2) *
          (‖v.scalar p‖ ^ 2 + v.gradientSq p)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← mul_assoc,
      ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    have hn : 0 ≤ ‖v.scalar p‖ ^ 2 + v.gradientSq p :=
      add_nonneg (sq_nonneg _) (v.gradientSq_nonneg E p)
    apply mul_le_mul_of_nonneg_right _ hn
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hA (sub_nonneg.mpr (le_of_lt hp))]
  have hcompare : energy E v 0 R ≤
      ENNReal.ofReal (Real.exp (-2 * A * R)) * energy E v A R := by
    unfold energy
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono_ae (ae_restrict_mem (measurableSet_lt measurable_const
      measurable_snd) |>.mono hpoint)
  calc
    energy E v 0 R ≤ ENNReal.ofReal (Real.exp (-2 * A * R)) * energy E v A R := hcompare
    _ ≤ ENNReal.ofReal (Real.exp (-2 * A * R)) * ENNReal.ofReal B :=
      mul_le_mul_right ((energy_mono_radius E v A hR).trans hbound) _
    _ = ENNReal.ofReal (B * Real.exp (-2 * A * R)) := by
      rw [mul_comm, ← ENNReal.ofReal_mul hB]

set_option maxHeartbeats 800000 in

theorem energy_le_of_compact_cutoffs (D : AnalyticAdapter E) {T : ℝ}
    (v : Section E T) (A R B : ℝ) (η : ℕ → ℝ → ℝ)
    (hη : ∀ n, IsCutoff T (η n))
    (hlimit : ∀ t : ℝ, R < t →
      Filter.Tendsto (fun n => η n t) Filter.atTop (nhds 1))
    (hbound : ∀ n,
      (∫ p, Real.exp (2 * A * p.2) * η n p.2 ^ 2 *
        (‖v.scalar p‖ ^ 2 + v.gradientSq p) ∂E.measure) ≤ B) :
    energy E v A R ≤ ENNReal.ofReal B := by
  let f : ℕ → KPCuspCharts.Coordinates F → ℝ := fun n p =>
    Real.exp (2 * A * p.2) * η n p.2 ^ 2 *
      (‖v.scalar p‖ ^ 2 + v.gradientSq p)
  have hf : ∀ n, Integrable (f n) E.measure := by
    intro n
    have hc := hη n |>.exp_mul A
    have hm := cutoff_mass_integrable E D v _ hc
    have hg := (D.compact_integrable v _ hc).1
    convert hm.add hg using 1
    funext p
    dsimp [f]
    rw [mul_pow, ← Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (2 * A * p.2) = (2 * (A * p.2)) by ring]
    ring
  have hn : ∀ n p, 0 ≤ f n p := by
    intro n p
    dsimp [f]
    exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
      (add_nonneg (sq_nonneg _) (v.gradientSq_nonneg E p))
  have hfinite : ∀ n, (∫⁻ p, ENNReal.ofReal (f n p) ∂E.measure) ≤
      ENNReal.ofReal B := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (Filter.Eventually.of_forall (hn n))]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hmeas : MeasurableSet {p : KPCuspCharts.Coordinates F | R < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  have hlim : ∀ᵐ p ∂E.measure.restrict {p : KPCuspCharts.Coordinates F | R < p.2},
      Filter.liminf (fun n => ENNReal.ofReal (f n p)) Filter.atTop =
        ENNReal.ofReal (Real.exp (2 * A * p.2) *
          (‖v.scalar p‖ ^ 2 + v.gradientSq p)) := by
    filter_upwards [ae_restrict_mem hmeas] with p hp
    have ht := hlimit p.2 hp
    have hl := ((tendsto_const_nhds (x := Real.exp (2 * A * p.2))).mul (ht.pow 2)).mul
      (tendsto_const_nhds (x := ‖v.scalar p‖ ^ 2 + v.gradientSq p))
    have hl' : Filter.Tendsto (fun n => f n p) Filter.atTop
        (nhds (Real.exp (2 * A * p.2) * (‖v.scalar p‖ ^ 2 + v.gradientSq p))) := by
      simpa [f] using hl
    exact (ENNReal.continuous_ofReal.tendsto _ |>.comp hl').liminf_eq
  calc
    energy E v A R = ∫⁻ p in {p : KPCuspCharts.Coordinates F | R < p.2},
        Filter.liminf (fun n => ENNReal.ofReal (f n p)) Filter.atTop ∂E.measure := by
      exact lintegral_congr_ae (hlim.mono fun _ hp => hp.symm)
    _ ≤ Filter.liminf (fun n => ∫⁻ p in {p : KPCuspCharts.Coordinates F | R < p.2},
        ENNReal.ofReal (f n p) ∂E.measure) Filter.atTop := by
      exact lintegral_liminf_le' (μ := E.measure.restrict {p : KPCuspCharts.Coordinates F | R < p.2}) (u := Filter.atTop) fun n =>
        ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          ((hf n).aestronglyMeasurable.restrict.aemeasurable)
    _ ≤ ENNReal.ofReal B := by
      apply Filter.liminf_le_of_frequently_le'
      exact (Filter.Eventually.of_forall fun n =>
        (lintegral_mono' Measure.restrict_le_self le_rfl).trans (hfinite n)).frequently

set_option maxHeartbeats 800000 in

theorem mass_le_of_compact_cutoffs (D : AnalyticAdapter E) {T : ℝ}
    (v : Section E T) (A R B : ℝ) (η : ℕ → ℝ → ℝ)
    (hη : ∀ n, IsCutoff T (η n))
    (hlimit : ∀ t : ℝ, R < t →
      Filter.Tendsto (fun n => η n t) Filter.atTop (nhds 1))
    (hbound : ∀ n,
      (∫ p, Real.exp (2 * A * p.2) * η n p.2 ^ 2 *
        (‖v.scalar p‖ ^ 2) ∂E.measure) ≤ B) :
    forcingMass E v A R ≤ ENNReal.ofReal B := by
  let f : ℕ → KPCuspCharts.Coordinates F → ℝ := fun n p =>
    Real.exp (2 * A * p.2) * η n p.2 ^ 2 *
      (‖v.scalar p‖ ^ 2)
  have hf : ∀ n, Integrable (f n) E.measure := by
    intro n
    have hm := cutoff_mass_integrable E D v _ ((hη n).exp_mul A)
    convert hm using 1
    funext p
    dsimp [f]
    rw [mul_pow, ← Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (2 * A * p.2) = (2 * (A * p.2)) by ring]
  have hn : ∀ n p, 0 ≤ f n p := by
    intro n p
    dsimp [f]
    exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
      (sq_nonneg _)
  have hfinite : ∀ n, (∫⁻ p, ENNReal.ofReal (f n p) ∂E.measure) ≤
      ENNReal.ofReal B := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (Filter.Eventually.of_forall (hn n))]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hmeas : MeasurableSet {p : KPCuspCharts.Coordinates F | R < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  have hlim : ∀ᵐ p ∂E.measure.restrict {p : KPCuspCharts.Coordinates F | R < p.2},
      Filter.liminf (fun n => ENNReal.ofReal (f n p)) Filter.atTop =
        ENNReal.ofReal (Real.exp (2 * A * p.2) *
          (‖v.scalar p‖ ^ 2)) := by
    filter_upwards [ae_restrict_mem hmeas] with p hp
    have ht := hlimit p.2 hp
    have hl := ((tendsto_const_nhds (x := Real.exp (2 * A * p.2))).mul (ht.pow 2)).mul
      (tendsto_const_nhds (x := ‖v.scalar p‖ ^ 2))
    have hl' : Filter.Tendsto (fun n => f n p) Filter.atTop
        (nhds (Real.exp (2 * A * p.2) * (‖v.scalar p‖ ^ 2))) := by
      simpa [f] using hl
    exact (ENNReal.continuous_ofReal.tendsto _ |>.comp hl').liminf_eq
  calc
    forcingMass E v A R = ∫⁻ p in {p : KPCuspCharts.Coordinates F | R < p.2},
        Filter.liminf (fun n => ENNReal.ofReal (f n p)) Filter.atTop ∂E.measure := by
      exact lintegral_congr_ae (hlim.mono fun _ hp => hp.symm)
    _ ≤ Filter.liminf (fun n => ∫⁻ p in {p : KPCuspCharts.Coordinates F | R < p.2},
        ENNReal.ofReal (f n p) ∂E.measure) Filter.atTop := by
      exact lintegral_liminf_le' (μ := E.measure.restrict {p : KPCuspCharts.Coordinates F | R < p.2}) (u := Filter.atTop) fun n =>
        ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          ((hf n).aestronglyMeasurable.restrict.aemeasurable)
    _ ≤ ENNReal.ofReal B := by
      apply Filter.liminf_le_of_frequently_le'
      exact (Filter.Eventually.of_forall fun n =>
        (lintegral_mono' Measure.restrict_le_self le_rfl).trans (hfinite n)).frequently

private lemma compact_integral_le_mass {T : ℝ} (v : Section E T)
    (b S B K : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (w : KPCuspCharts.Coordinates F → ℝ)
    (hw : Integrable w E.measure) (hw0 : ∀ p, 0 ≤ w p)
    (hpoint : ∀ p, w p ≤
      Set.indicator {p : KPCuspCharts.Coordinates F | S < p.2}
        (fun p => K * (Real.exp (2 * b * p.2) * ‖v.scalar p‖ ^ 2)) p)
    (hbound : forcingMass E v b S ≤ ENNReal.ofReal B) :
    (∫ p, w p ∂E.measure) ≤ K * B := by
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hB)).mp
  calc
    ENNReal.ofReal (∫ p, w p ∂E.measure)
        = ∫⁻ p, ENNReal.ofReal (w p) ∂E.measure :=
      ofReal_integral_eq_lintegral_ofReal hw (Filter.Eventually.of_forall hw0)
    _ ≤ ∫⁻ p, Set.indicator {p : KPCuspCharts.Coordinates F | S < p.2}
        (fun p => ENNReal.ofReal K *
          ENNReal.ofReal (Real.exp (2 * b * p.2) * ‖v.scalar p‖ ^ 2)) p ∂E.measure := by
      apply lintegral_mono
      intro p
      have hpt := hpoint p
      by_cases hp : p ∈ {p : KPCuspCharts.Coordinates F | S < p.2}
      · simp only [Set.indicator_of_mem hp] at hpt ⊢
        rw [← ENNReal.ofReal_mul hK]
        exact ENNReal.ofReal_le_ofReal hpt
      · simp only [Set.indicator_of_notMem hp] at hpt ⊢
        exact ENNReal.ofReal_eq_zero.mpr hpt |>.le
    _ = ENNReal.ofReal K * forcingMass E v b S := by
      rw [lintegral_indicator (measurableSet_lt measurable_const measurable_snd),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal B := mul_le_mul_right hbound _
    _ = ENNReal.ofReal (K * B) := (ENNReal.ofReal_mul hK).symm

private theorem transition_deriv_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ t, ‖deriv Real.smoothTransition t‖ ≤ D := by
  have hc := Real.smoothTransition.contDiff.continuous_deriv (n := (⊤ : ℕ∞)) (by simp)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max D 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · exact (hD t ht).trans (le_max_left _ _)
  · have hz : deriv Real.smoothTransition t = 0 := by
      rcases not_and_or.mp ht with ht | ht
      · have ht : t < 0 := lt_of_not_ge ht
        apply HasDerivAt.deriv
        apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        filter_upwards [eventually_lt_nhds ht] with x hx
        exact Real.smoothTransition.zero_of_nonpos hx.le
      · have ht : 1 < t := lt_of_not_ge ht
        apply HasDerivAt.deriv
        apply (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
        filter_upwards [eventually_gt_nhds ht] with x hx
        exact Real.smoothTransition.one_of_one_le hx.le
    simp only [hz, norm_zero]
    exact le_max_right _ _

theorem exists_weighted_cutoff_family (S R b : ℝ) (hSR : S < R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ η : ℕ → ℝ → ℝ,
      (∀ n, IsCutoff S (η n)) ∧
      (∀ n t, η n t ^ 2 ≤ 1) ∧
      (∀ n t, deriv (fun t => Real.exp (b * t) * η n t) t ^ 2 ≤
        Set.indicator (Set.Ioi S) (fun t => K * Real.exp (2 * b * t)) t) ∧
      (∀ t : ℝ, R < t → Filter.Tendsto (fun n => η n t) Filter.atTop (nhds 1)) := by
  let a := (S + R) / 2
  let δ := R - a
  have ha : S < a := by dsimp [a]; linarith
  have hδ : 0 < δ := by dsimp [δ, a]; linarith
  let l : ℝ → ℝ := fun t => Real.smoothTransition ((t - a) / δ)
  let u : ℕ → ℝ → ℝ := fun n t => Real.smoothTransition ((n : ℝ) - t)
  let η : ℕ → ℝ → ℝ := fun n t => l t * u n t
  have hl : ContDiff ℝ (⊤ : ℕ∞) l :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)
  have hu : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (u n) := fun n =>
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hη : ∀ n, IsCutoff S (η n) := by
    intro n
    have hs : Function.support (η n) ⊆ Set.Icc a (n : ℝ) := by
      intro t ht
      have ht : l t * u n t ≠ 0 := ht
      constructor
      · by_contra hh
        have hh : (t - a) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
        exact ht (by simp [l, Real.smoothTransition.zero_of_nonpos hh])
      · by_contra hh
        exact ht (by simp [u, Real.smoothTransition.zero_of_nonpos (show (n : ℝ) - t ≤ 0 by linarith)])
    refine ⟨hl.mul (hu n), HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs, ?_⟩
    exact (closure_minimal hs isClosed_Icc).trans fun t ht => lt_of_lt_of_le ha ht.1
  have hsize : ∀ n t, η n t ^ 2 ≤ 1 := by
    intro n t
    have h0 : 0 ≤ η n t := mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have h1 : η n t ≤ 1 := by
      exact (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one).trans (by norm_num)
    nlinarith
  have hlim : ∀ t : ℝ, R < t → Filter.Tendsto (fun n => η n t) Filter.atTop (nhds 1) := by
    intro t ht
    have ht1 : l t = 1 := Real.smoothTransition.one_of_one_le (by
      apply (le_div_iff₀ hδ).mpr
      dsimp [δ]
      linarith)
    apply tendsto_const_nhds.congr'
    have hev : ∀ᶠ n : ℕ in Filter.atTop, t + 1 ≤ (n : ℝ) :=
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (t + 1))
    filter_upwards [hev] with n hn
    simp only [η, ht1, one_mul]
    symm
    exact Real.smoothTransition.one_of_one_le (x := (n : ℝ)-t) (by linarith)
  obtain ⟨D, hD0, hD⟩ := transition_deriv_bound
  let H := |b| + D / δ + D
  refine ⟨H ^ 2, sq_nonneg _, η, hη, hsize, ?_, hlim⟩
  intro n t
  have hdL : HasDerivAt l (deriv Real.smoothTransition ((t-a)/δ) / δ) t := by
    convert ((Real.smoothTransition.contDiff.differentiable (n := (⊤ : ℕ∞)) (by simp)).differentiableAt.hasDerivAt).comp t
      (((hasDerivAt_id t).sub_const a).div_const δ) using 1 <;> simp [l, Function.comp_def, div_eq_mul_inv]
  have hdU : HasDerivAt (u n) (-deriv Real.smoothTransition ((n : ℝ)-t)) t := by
    convert ((Real.smoothTransition.contDiff.differentiable (n := (⊤ : ℕ∞)) (by simp)).differentiableAt.hasDerivAt).comp t
      ((hasDerivAt_const t (n : ℝ)).sub (hasDerivAt_id t)) using 1 <;> simp [u, Function.comp_def]
  have hdE := ((hasDerivAt_id t).const_mul b).exp
  have hdη := hdL.mul hdU
  have hexp : Real.exp (b*t)^2 = Real.exp (2*b*t) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
  by_cases ht : S < t
  · rw [Set.indicator_of_mem (show t ∈ Set.Ioi S from ht)]
    change deriv (fun t => Real.exp (b*t) * (l t * u n t)) t ^ 2 ≤ _
    have hd := (hdE.mul hdη).deriv
    simp only [id_eq, mul_one, Pi.mul_apply] at hd
    change deriv ((fun x => Real.exp (b*x)) * (l * u n)) t ^ 2 ≤ _
    rw [hd]
    have hnL : ‖l t‖ ≤ 1 := by
      simpa only [l, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)] using Real.smoothTransition.le_one ((t-a)/δ)
    have hnU : ‖u n t‖ ≤ 1 := by
      simpa only [u, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)] using Real.smoothTransition.le_one ((n : ℝ)-t)
    have hnD : ‖deriv Real.smoothTransition ((t-a)/δ) / δ * u n t + l t * -deriv Real.smoothTransition ((n : ℝ)-t)‖ ≤ D/δ + D := by
      calc
        _ ≤ ‖deriv Real.smoothTransition ((t-a)/δ) / δ‖ * ‖u n t‖ + ‖l t‖ * ‖deriv Real.smoothTransition ((n : ℝ)-t)‖ := by simpa only [norm_mul, norm_neg] using norm_add_le (deriv Real.smoothTransition ((t-a)/δ) / δ * u n t) (l t * -deriv Real.smoothTransition ((n : ℝ)-t))
        _ ≤ (D / δ) * 1 + 1 * D := by
          apply add_le_add
          · apply mul_le_mul _ hnU (norm_nonneg _) (by positivity)
            simpa only [norm_div, Real.norm_eq_abs, abs_of_pos hδ] using div_le_div_of_nonneg_right (hD ((t-a)/δ)) hδ.le
          · exact mul_le_mul hnL (hD _) (norm_nonneg _) zero_le_one
        _ = _ := by ring
    have hn : ‖Real.exp (b * t) * b * (l t * u n t) + Real.exp (b * t) * (deriv Real.smoothTransition ((t - a) / δ) / δ * u n t + l t * -deriv Real.smoothTransition ((n : ℝ)-t))‖ ≤ Real.exp (b*t) * H := by
      calc
        _ ≤ ‖Real.exp (b*t)‖ * ‖b‖ * (‖l t‖ * ‖u n t‖) + ‖Real.exp (b*t)‖ * ‖deriv Real.smoothTransition ((t - a) / δ) / δ * u n t + l t * -deriv Real.smoothTransition ((n : ℝ)-t)‖ := by simpa only [norm_mul] using norm_add_le (Real.exp (b*t) * b * (l t * u n t)) (Real.exp (b*t) * (deriv Real.smoothTransition ((t-a)/δ) / δ * u n t + l t * -deriv Real.smoothTransition ((n : ℝ)-t)))
        _ ≤ Real.exp (b*t) * |b| * (1*1) + Real.exp (b*t) * (D/δ+D) := by
          simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul hnL hnU (abs_nonneg _) zero_le_one) (by positivity)) (mul_le_mul_of_nonneg_left hnD (Real.exp_nonneg _))
        _ = _ := by dsimp [H]; ring
    have hn0 : 0 ≤ Real.exp (b*t) * H := by dsimp [H]; positivity
    have hnSq := sq_le_sq₀ (norm_nonneg _) hn0 |>.mpr hn
    simpa only [Real.norm_eq_abs, sq_abs, mul_pow, hexp, mul_comm] using hnSq
  · have ha' : t < a := lt_of_le_of_lt (le_of_not_gt ht) ha
    have hz : (fun t => Real.exp (b * t) * η n t) =ᶠ[nhds t] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds ha'] with x hx
      have hx : (x-a)/δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      simp [η, l, Real.smoothTransition.zero_of_nonpos hx]
    rw [hz.deriv_eq, deriv_const]
    simp [Set.indicator_of_notMem (show t ∉ Set.Ioi S from ht)]

set_option maxHeartbeats 1000000 in

theorem weighted_step_from_cutoffs (D : AnalyticAdapter E) {T : ℝ}
    (v g : Section E T) (z : ℂ) (Z b S R V G K : ℝ)
    (hZ : 0 ≤ Z) (hz : ‖z‖ ≤ Z) (hTS : T ≤ S)
    (hV : 0 ≤ V) (hG : 0 ≤ G) (hK : 0 ≤ K)
    (hv0 : MeanZero E D.fiberMeasure v)
    (heq : ∀ p : KPCuspCharts.Coordinates F, T < p.2 →
      v.laplacian p - z * v.scalar p = g.scalar p)
    (hmass : forcingMass E v b S ≤ ENNReal.ofReal V)
    (hforcing : forcingMass E g b S ≤ ENNReal.ofReal G)
    (η : ℕ → ℝ → ℝ) (hη : ∀ n, IsCutoff S (η n))
    (hsize : ∀ n t, η n t ^ 2 ≤ 1)
    (hderiv : ∀ n t, deriv (fun t => Real.exp (b * t) * η n t) t ^ 2 ≤
      Set.indicator (Set.Ioi S) (fun t => K * Real.exp (2 * b * t)) t)
    (hlimit : ∀ t : ℝ, R < t →
      Filter.Tendsto (fun n => η n t) Filter.atTop (nhds 1)) :
    let Q := G + (2 * Z + 1) * V +
      4 * (KPCuspLogShape.dimension F : ℝ)⁻¹ * (K * V)
    forcingMass E v (b + 1) R ≤ ENNReal.ofReal (Q / D.potential) ∧
      energy E v b R ≤ ENNReal.ofReal (V + Q) := by
  dsimp only
  let Q := G + (2 * Z + 1) * V +
    4 * (KPCuspLogShape.dimension F : ℝ)⁻¹ * (K * V)
  have ht : ∀ n, IsCutoff T (η n) := by
    intro n
    exact ⟨(hη n).1, (hη n).2.1, fun t ht => lt_of_le_of_lt hTS ((hη n).2.2 ht)⟩
  have hexp (t : ℝ) : Real.exp (b * t) ^ 2 = Real.exp (2 * b * t) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have hm (n : ℕ) (w : Section E T) (B : ℝ) (hB : 0 ≤ B)
      (hb : forcingMass E w b S ≤ ENNReal.ofReal B) :
      (∫ p, (Real.exp (b * p.2) * η n p.2) ^ 2 * ‖w.scalar p‖ ^ 2 ∂E.measure) ≤ B := by
    have hi := cutoff_mass_integrable E D w _ ((ht n).exp_mul b)
    simpa only [one_mul] using compact_integral_le_mass E w b S B 1 hB zero_le_one _ hi
      (fun p => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by
        intro p
        by_cases hp : S < p.2
        · rw [Set.indicator_of_mem (show p ∈ {p | S < p.2} from hp), one_mul,
            mul_pow, hexp]
          nlinarith [Real.exp_nonneg (2 * b * p.2), sq_nonneg ‖w.scalar p‖,
            mul_nonneg (Real.exp_nonneg (2 * b * p.2)) (sq_nonneg ‖w.scalar p‖), hsize n p.2]
        · have hz : η n p.2 = 0 := by
            by_contra hz
            exact hp ((hη n).2.2 (subset_tsupport _ (Function.mem_support.mpr hz)))
          simp [hz, Set.indicator_of_notMem (show p ∉ {p | S < p.2} from hp)]) hb
  have hd (n : ℕ) :
      (∫ p, deriv (fun t => Real.exp (b * t) * η n t) p.2 ^ 2 * ‖v.scalar p‖ ^ 2
        ∂E.measure) ≤ K * V := by
    apply compact_integral_le_mass E v b S V K hV hK _
      ((D.compact_integrable v _ ((ht n).exp_mul b)).2.1)
      (fun p => mul_nonneg (sq_nonneg _) (sq_nonneg _)) _ hmass
    intro p
    have hh := mul_le_mul_of_nonneg_right (hderiv n p.2) (sq_nonneg ‖v.scalar p‖)
    by_cases hp : S < p.2
    · simpa only [Set.indicator_of_mem (show p.2 ∈ Set.Ioi S from hp),
        Set.indicator_of_mem (show p ∈ {p | S < p.2} from hp), mul_assoc] using hh
    · simpa only [Set.indicator_of_notMem (show p.2 ∉ Set.Ioi S from hp),
        Set.indicator_of_notMem (show p ∉ {p | S < p.2} from hp), zero_mul] using hh
  have hgrad (n : ℕ) :
      (∫ p, (Real.exp (b * p.2) * η n p.2) ^ 2 * v.gradientSq p ∂E.measure) ≤ Q := by
    have h := cutoff_equation_energy E D v g z hz heq _ ((ht n).exp_mul b)
    exact h.trans (add_le_add (add_le_add (hm n g G hG hforcing)
      (mul_le_mul_of_nonneg_left (hm n v V hV hmass) (by linarith)))
      (mul_le_mul_of_nonneg_left (hd n) (by positivity)))
  have hpot (n : ℕ) :
      (∫ p, Real.exp (2 * (b + 1) * p.2) * η n p.2 ^ 2 * ‖v.scalar p‖ ^ 2
        ∂E.measure) ≤ Q / D.potential := by
    apply (le_div_iff₀ D.positive_potential).mpr
    have h := (D.meanZero_coercivity v hv0 _ ((ht n).exp_mul b)).trans (hgrad n)
    have hx (p : KPCuspCharts.Coordinates F) :
        Real.exp (2 * p.2) * (Real.exp (b * p.2) * η n p.2) ^ 2 * ‖v.scalar p‖ ^ 2 =
        Real.exp (2 * (b + 1) * p.2) * η n p.2 ^ 2 * ‖v.scalar p‖ ^ 2 := by
      rw [mul_pow, hexp, ← mul_assoc, ← Real.exp_add]
      congr 2
      congr 1
      ring
    simpa only [hx, mul_comm D.potential] using h
  constructor
  · exact mass_le_of_compact_cutoffs E D v (b + 1) R (Q / D.potential) η ht hlimit hpot
  · apply energy_le_of_compact_cutoffs E D v b R (V + Q) η ht hlimit
    intro n
    have hmi := cutoff_mass_integrable E D v _ ((ht n).exp_mul b)
    have hgi := (D.compact_integrable v _ ((ht n).exp_mul b)).1
    have hh := add_le_add (hm n v V hV hmass) (hgrad n)
    rw [← integral_add hmi hgi] at hh
    convert hh using 1
    congr 1
    funext p
    rw [mul_pow, hexp]
    ring

theorem energy_compare_weights {T : ℝ} (v : Section E T)
    {a b R : ℝ} (hab : a ≤ b) :
    energy E v a R ≤ ENNReal.ofReal (Real.exp (2 * (a - b) * R)) * energy E v b R := by
  unfold energy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const measurable_snd)] with p hp
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← mul_assoc, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _
    (add_nonneg (sq_nonneg _) (v.gradientSq_nonneg E p))
  apply Real.exp_le_exp.mpr
  have h := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (le_of_lt hp))
  nlinarith

theorem mass_compare_weights {T : ℝ} (v : Section E T)
    {a b R : ℝ} (hab : a ≤ b) :
    forcingMass E v a R ≤
      ENNReal.ofReal (Real.exp (2 * (a - b) * R)) * forcingMass E v b R := by
  unfold forcingMass
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const measurable_snd)] with p hp
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← mul_assoc, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  have h := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (le_of_lt hp))
  nlinarith

theorem forcing_bounds_all_real {T : ℝ} {I : Type*} (g : I → Section E T)
    (hforcing : ∀ a : ℝ, 0 ≤ a → ∃ B : ℝ, 0 ≤ B ∧ ∀ i,
      forcingMass E (g i) a T ≤ ENNReal.ofReal B) :
    ∀ a : ℝ, ∃ B : ℝ, 0 ≤ B ∧ ∀ i,
      forcingMass E (g i) a T ≤ ENNReal.ofReal B := by
  intro a
  by_cases ha : 0 ≤ a
  · exact hforcing a ha
  · obtain ⟨B, hB, hb⟩ := hforcing 0 le_rfl
    refine ⟨Real.exp (2 * a * T) * B, mul_nonneg (Real.exp_nonneg _) hB, ?_⟩
    intro i
    calc
      forcingMass E (g i) a T ≤
          ENNReal.ofReal (Real.exp (2 * (a - 0) * T)) * forcingMass E (g i) 0 T :=
        mass_compare_weights E (g i) (le_of_not_ge ha)
      _ ≤ ENNReal.ofReal (Real.exp (2 * (a - 0) * T)) * ENNReal.ofReal B :=
        mul_le_mul_right (hb i) _
      _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]; simp

theorem bootstrap_from_uniform_mass_step {T : ℝ} {I : Type*}
    (v : I → Section E T) (b₀ : ℝ)
    (hseed : ∀ R : ℝ, T < R → ∃ V : ℝ, 0 ≤ V ∧ ∀ i,
      forcingMass E (v i) b₀ R ≤ ENNReal.ofReal V)
    (hstep : ∀ b S R : ℝ, T < S → S < R →
      (∃ V : ℝ, 0 ≤ V ∧ ∀ i, forcingMass E (v i) b S ≤ ENNReal.ofReal V) →
      (∃ V : ℝ, 0 ≤ V ∧ ∀ i, forcingMass E (v i) (b + 1) R ≤ ENNReal.ofReal V) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ i, energy E (v i) b R ≤ ENNReal.ofReal B)) :
    ∀ a R : ℝ, T < R → ∃ B : ℝ, 0 ≤ B ∧ ∀ i,
      energy E (v i) a R ≤ ENNReal.ofReal B := by
  have hm : ∀ n : ℕ, ∀ R : ℝ, T < R → ∃ V : ℝ, 0 ≤ V ∧ ∀ i,
      forcingMass E (v i) (b₀ + n) R ≤ ENNReal.ofReal V := by
    intro n
    induction n with
    | zero => simpa only [Nat.cast_zero, add_zero] using hseed
    | succ n ih =>
      intro R hR
      obtain ⟨S, hTS, hSR⟩ := exists_between hR
      have hh := (hstep (b₀ + n) S R hTS hSR (ih S hTS)).1
      simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using hh
  intro a R hR
  obtain ⟨n, hn⟩ := exists_nat_gt (a - b₀)
  obtain ⟨S, hTS, hSR⟩ := exists_between hR
  obtain ⟨B, hB, hb⟩ := (hstep (b₀ + n) S R hTS hSR (hm n S hTS)).2
  refine ⟨Real.exp (2 * (a - (b₀ + n)) * R) * B,
    mul_nonneg (Real.exp_nonneg _) hB, ?_⟩
  intro i
  calc
    energy E (v i) a R ≤ ENNReal.ofReal (Real.exp (2 * (a - (b₀ + n)) * R)) *
        energy E (v i) (b₀ + n) R := energy_compare_weights E (v i) (by linarith)
    _ ≤ ENNReal.ofReal (Real.exp (2 * (a - (b₀ + n)) * R)) * ENNReal.ofReal B :=
      mul_le_mul_right (hb i) _
    _ = _ := (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm

theorem uniform_weighted_step (D : AnalyticAdapter E) {T : ℝ} {I : Type*}
    (v g : I → Section E T) (z : I → ℂ) (Z b S R V G : ℝ)
    (hZ : 0 ≤ Z) (hz : ∀ i, ‖z i‖ ≤ Z) (hTS : T ≤ S) (hSR : S < R)
    (hV : 0 ≤ V) (hG : 0 ≤ G)
    (hv0 : ∀ i, MeanZero E D.fiberMeasure (v i))
    (heq : ∀ i p, T < p.2 → (v i).laplacian p - z i * (v i).scalar p = (g i).scalar p)
    (hmass : ∀ i, forcingMass E (v i) b S ≤ ENNReal.ofReal V)
    (hforcing : ∀ i, forcingMass E (g i) b S ≤ ENNReal.ofReal G) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ i, forcingMass E (v i) (b + 1) R ≤ ENNReal.ofReal B) ∧
      (∀ i, energy E (v i) b R ≤ ENNReal.ofReal B) := by
  obtain ⟨K, hK, η, hη, hs, hd, hl⟩ := exists_weighted_cutoff_family S R b hSR
  let Q := G + (2 * Z + 1) * V +
    4 * (KPCuspLogShape.dimension F : ℝ)⁻¹ * (K * V)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨max (Q / D.potential) (V + Q), ?_, ?_, ?_⟩
  · exact (add_nonneg hV hQ).trans (le_max_right _ _)
  · intro i
    exact (weighted_step_from_cutoffs E D (v i) (g i) (z i) Z b S R V G K
      hZ (hz i) hTS hV hG hK (hv0 i) (heq i) (hmass i) (hforcing i)
      η hη hs hd hl).1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · intro i
    exact (weighted_step_from_cutoffs E D (v i) (g i) (z i) Z b S R V G K
      hZ (hz i) hTS hV hG hK (hv0 i) (heq i) (hmass i) (hforcing i)
      η hη hs hd hl).2.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

theorem weighted_energy_from_mass_seed (D : AnalyticAdapter E) {T : ℝ} {I : Type*}
    (v g : I → Section E T) (z : I → ℂ) (Z b₀ : ℝ)
    (hZ : 0 ≤ Z) (hz : ∀ i, ‖z i‖ ≤ Z)
    (hv0 : ∀ i, MeanZero E D.fiberMeasure (v i))
    (heq : ∀ i p, T < p.2 → (v i).laplacian p - z i * (v i).scalar p = (g i).scalar p)
    (hseed : ∀ R : ℝ, T < R → ∃ V : ℝ, 0 ≤ V ∧ ∀ i,
      forcingMass E (v i) b₀ R ≤ ENNReal.ofReal V)
    (hforcing : ∀ a : ℝ, 0 ≤ a → ∃ G : ℝ, 0 ≤ G ∧ ∀ i,
      forcingMass E (g i) a T ≤ ENNReal.ofReal G) :
    ∀ a : ℝ, 0 ≤ a → ∀ R : ℝ, T < R → ∃ B : ℝ, 0 ≤ B ∧
      (∀ i, energy E (v i) a R ≤ ENNReal.ofReal B) ∧
      (∀ S : ℝ, R ≤ S → ∀ i,
        energy E (v i) 0 S ≤ ENNReal.ofReal (B * Real.exp (-2 * a * S))) := by
  have hg := forcing_bounds_all_real E g hforcing
  have hs : ∀ b S R : ℝ, T < S → S < R →
      (∃ V : ℝ, 0 ≤ V ∧ ∀ i, forcingMass E (v i) b S ≤ ENNReal.ofReal V) →
      (∃ V : ℝ, 0 ≤ V ∧ ∀ i, forcingMass E (v i) (b + 1) R ≤ ENNReal.ofReal V) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ i, energy E (v i) b R ≤ ENNReal.ofReal B) := by
    intro b S R hTS hSR hmass
    obtain ⟨V, hV, hv⟩ := hmass
    obtain ⟨G, hG, hb⟩ := hg b
    have hgs : ∀ i, forcingMass E (g i) b S ≤ ENNReal.ofReal G := by
      intro i
      refine le_trans ?_ (hb i)
      unfold forcingMass
      exact lintegral_mono_set (fun p hp => lt_trans hTS hp)
    obtain ⟨B, hB, hmv, hev⟩ :=
      uniform_weighted_step E D v g z Z b S R V G hZ hz hTS.le hSR hV hG hv0 heq hv hgs
    exact ⟨⟨B, hB, hmv⟩, ⟨B, hB, hev⟩⟩
  intro a ha R hR
  obtain ⟨B, hB, hb⟩ := bootstrap_from_uniform_mass_step E v b₀ hseed hs a R hR
  exact ⟨B, hB, hb, fun S hS i => energy_tail_of_weighted_bound E (v i) ha hB (hb i) hS⟩

def Section.rawRepresentative {T : ℝ} (v : Section E T) :
    KPMeanZeroWeightedEnergy.Representative ζ hζ E.parabolicGroup E.rho
      (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U) T :=
  ⟨v.val, v.smooth, v.fiber, v.equivariant⟩

def AnalyticAdapter.ofStructuralInputs
    (B : KPMeanZeroWeightedEnergy.StructuralInputs ζ hζ E.parabolicGroup
      E.parabolic E.rho (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U)
      E.geometry E.monodromy) : AnalyticAdapter E where
  fiberMeasure := B.fiberMeasure
  fiberHaar := B.fiberHaar
  fiberProbability := B.fiberProbability
  slice_integrable := fun v b t => B.slice_integrable (v.rawRepresentative E) b t
  compact_integrable := fun v η hη => B.compact_integrable (v.rawRepresentative E) η hη
  cutoffEnergy := fun v η hη => B.cutoffEnergy (v.rawRepresentative E) η hη
  potential := B.potential
  positive_potential := B.positive_potential
  meanZero_coercivity := fun v hv η hη =>
    B.meanZero_coercivity (v.rawRepresentative E) hv η hη

end KPMeanZeroWeightedEnergy

theorem kp_cont_mean_zero_weighted_energy_adapter
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ)}
    (E : KPMeanZeroWeightedEnergy.End F ζ hζ hF U) :
    Nonempty (KPMeanZeroWeightedEnergy.AnalyticAdapter E) := by
  obtain ⟨B⟩ := KPMeanZeroWeightedEnergy.actual_structural_inputs E.componentAtlas E.cusp
  exact ⟨KPMeanZeroWeightedEnergy.AnalyticAdapter.ofStructuralInputs E B⟩

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Cusps.SquarePartitionsOfUnity
section







noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualSquareEndPartition

open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContActualCotangentCountableShrinking KPContCotangentOverlapRationalBranches

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

abbrev Base := KPFiniteCuspAtlas.rawXU F ζ hζ U

abbrev CuspIndex := KPContActualCollarBuffer.CuspIndex F ζ hζ U R P H

def AboveEndStarts (T : ℝ) : Prop :=
  ∀ c : CuspIndex F ζ hζ U R P H, ((H.atlas U).cuspAtlas c.1).threshold < T

def differentialSupport (η : Cutoff F ζ hζ U R P H) : Set (Base F ζ hζ U) :=
  closure {x | ∃ (a : ActualChart (U := U) (H := H)) (y : omega a),
    q a y.val = x ∧ cutoffDifferential η a y ≠ 0}

section NormDescentHelpers
open KPContCotangentActualOverlap KPContCotangentActualGenuineTwistIsotropy
open KPContActualCotangentMeasurableFamilies KPContActualCotangentPieceHilbertSum
variable {F ζ hζ U R P H}

private theorem continuous_labeledA_self :
    Continuous (labeledA (placeEquiv F ζ hζ) : KPContCotangentActualOverlap.M F → KPCuspGenuineMonodromy.SymmetricSpace F) := by
  apply continuous_pi
  intro k
  exact (continuous_apply (placeEquiv F ζ hζ |>.symm k)).comp
    (CotangentLogCoframe.A (d F)).continuous

private theorem isOpen_omega (a : ActualChart (U := U) (H := H)) : IsOpen (omega a) :=
  a.domain_open.preimage continuous_labeledA_self

private theorem continuous_q (a : ActualChart (U := U) (H := H)) : Continuous (q a) := by
  have hp : Continuous (KPCuspSiegel.projection F
      (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H a.component)) :=
    continuous_quotient_mk'
  have hc : Continuous (KPFiniteCuspAtlas.componentMap F ζ hζ U
      ((H.atlas U).representative a.component)) := by
    have hh := (H.atlas U).components.continuous.comp (continuous_sigmaMk (i := a.component))
    simpa only [Function.comp_def, (H.atlas U).components_formula] using hh
  exact hc.comp (hp.comp continuous_labeledA_self)

 def zext (a : ActualChart (U := U) (H := H)) (f : omega a → ℂ) : KPContCotangentActualOverlap.M F → ℂ :=
  fun x => if hx : x ∈ omega a then f ⟨x, hx⟩ else 0

private theorem smooth_zext {a : ActualChart (U := U) (H := H)} {f : omega a → ℂ}
    (hf : SmoothOnLift a f) : ContDiffOn ℝ (⊤ : ℕ∞) (zext a f) (omega a) := by
  obtain ⟨g, hg, he⟩ := hf
  refine hg.congr (f₁ := zext a f) ?_
  intro x hx
  simpa [zext, hx] using (he ⟨x, hx⟩).symm

private theorem smooth_differential {a : ActualChart (U := U) (H := H)} {f : omega a → ℂ}
    (hf : SmoothOnLift a f) : SmoothOnLift a (fun x => CotangentLogCoframe.j (d F)
      (HyperbolicChart.differential (d F) (zext a f) x.val)) := by
  refine ⟨fun x => CotangentLogCoframe.j (d F)
    (HyperbolicChart.differential (d F) (zext a f) x), ?_, fun _ => rfl⟩
  rw [contDiffOn_piLp]
  rintro ⟨i, k⟩
  have hd := (smooth_zext hf).fderiv_of_isOpen (isOpen_omega a) (m := (⊤ : ℕ∞)) (by simp)
  have hcd (k : Fin 3) : ContDiffOn ℝ (⊤ : ℕ∞)
      (HyperbolicChart.coordinateDerivative (d F) i k (zext a f)) (omega a) :=
    hd.clm_apply contDiffOn_const
  have hexp : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : KPContCotangentActualOverlap.M F => (Real.exp (x (i, 2)) : ℂ)) (omega a) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff.exp.contDiffOn)
  fin_cases k
  · simpa [CotangentLogCoframe.j, HyperbolicChart.differential] using hcd 2
  · simpa [CotangentLogCoframe.j, HyperbolicChart.differential] using hexp.mul (hcd 0)
  · simpa [CotangentLogCoframe.j, HyperbolicChart.differential] using hexp.mul (hcd 1)

private theorem smooth_ofReal {a : ActualChart (U := U) (H := H)} {f : omega a → ℝ}
    (hf : SmoothOnLift a f) : SmoothOnLift a (fun x => (f x : ℂ)) := by
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨fun x => (g x : ℂ), Complex.ofRealCLM.contDiff.comp_contDiffOn hg,
    fun x => by dsimp; rw [he x]⟩

private theorem differential_frame (f : KPContCotangentActualOverlap.M F → ℂ) (x : KPContCotangentActualOverlap.M F) (k : Fin (d F) × Fin 3) :
    (CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) f x)) k =
      fderiv ℝ f x (CotangentLogCoframe.H (d F) x
        (EuclideanSpace.basisFun _ ℝ k)) := by
  rcases k with ⟨i, k⟩
  fin_cases k
  · have hh : CotangentLogCoframe.H (d F) x (EuclideanSpace.basisFun _ ℝ (i, (0 : Fin 3))) =
        HyperbolicChart.coordinateVector (d F) i 2 := by
      ext ⟨j, k⟩
      fin_cases k <;> simp [CotangentLogCoframe.H, CotangentLogCoframe.C,
        HyperbolicChart.coordinateVector, EuclideanSpace.basisFun_apply, eq_comm]
    change (CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) f x)) (i, (0 : Fin 3)) =
      fderiv ℝ f x (CotangentLogCoframe.H (d F) x
        (EuclideanSpace.basisFun _ ℝ (i, (0 : Fin 3))))
    rw [hh]
    simp [CotangentLogCoframe.j, HyperbolicChart.differential,
      HyperbolicChart.coordinateDerivative]
  · have hh : CotangentLogCoframe.H (d F) x (EuclideanSpace.basisFun _ ℝ (i, (1 : Fin 3))) =
        Real.exp (x (i, 2)) • HyperbolicChart.coordinateVector (d F) i 0 := by
      ext ⟨j, k⟩
      fin_cases k <;> simp [CotangentLogCoframe.H, CotangentLogCoframe.C,
        HyperbolicChart.coordinateVector, EuclideanSpace.basisFun_apply, eq_comm]
      split_ifs with h <;> simp_all
    change (CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) f x)) (i, (1 : Fin 3)) =
      fderiv ℝ f x (CotangentLogCoframe.H (d F) x
        (EuclideanSpace.basisFun _ ℝ (i, (1 : Fin 3))))
    rw [hh]
    simp [CotangentLogCoframe.j, HyperbolicChart.differential,
      HyperbolicChart.coordinateDerivative, RCLike.real_smul_eq_coe_mul]
  · have hh : CotangentLogCoframe.H (d F) x (EuclideanSpace.basisFun _ ℝ (i, (2 : Fin 3))) =
        Real.exp (x (i, 2)) • HyperbolicChart.coordinateVector (d F) i 1 := by
      ext ⟨j, k⟩
      fin_cases k <;> simp [CotangentLogCoframe.H, CotangentLogCoframe.C,
        HyperbolicChart.coordinateVector, EuclideanSpace.basisFun_apply, eq_comm]
      split_ifs with h <;> simp_all
    change (CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) f x)) (i, (2 : Fin 3)) =
      fderiv ℝ f x (CotangentLogCoframe.H (d F) x
        (EuclideanSpace.basisFun _ ℝ (i, (2 : Fin 3))))
    rw [hh]
    simp [CotangentLogCoframe.j, HyperbolicChart.differential,
      HyperbolicChart.coordinateDerivative, RCLike.real_smul_eq_coe_mul]

private theorem differential_frame_sum (f : KPContCotangentActualOverlap.M F → ℂ) (x : KPContCotangentActualOverlap.M F) (v : V F) :
    fderiv ℝ f x (CotangentLogCoframe.H (d F) x v) =
      ∑ k, (v k : ℂ) *
        (CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) f x)) k := by
  conv_lhs => rw [← OrthonormalBasis.sum_repr (EuclideanSpace.basisFun _ ℝ) v]
  simp only [EuclideanSpace.basisFun_repr, map_sum, map_smul, differential_frame,
    RCLike.real_smul_eq_coe_mul]
  rfl

private theorem differential_arrow_const {i : Fin (H.atlas U).componentCount}
    {a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H) i}
    (e : Arrow a b) (c : ℂ) (f g : KPContCotangentActualOverlap.M F → ℂ) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ e.domain)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (e.psi x))
    (he : (fun y => g (e.psi y)) =ᶠ[𝓝 x] c • f) :
    CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) g (e.psi x)) =
      c • KPContCotangentRealOrthogonalComplexification.operatorComplexification _ (Q e x)
        (CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) f x)) := by
  have hψ : DifferentiableAt ℝ e.psi x :=
    ((smooth_metric e).1.differentiableOn (by simp) x hx).differentiableAt
      (e.isOpen_domain.mem_nhds hx)
  have hd : (fderiv ℝ g (e.psi x)).comp (fderiv ℝ e.psi x) = c • fderiv ℝ f x := by
    rw [← fderiv_comp x hg hψ]
    change fderiv ℝ (fun y => g (e.psi y)) x = _
    rw [he.fderiv_eq, fderiv_const_smul hf]
  ext k
  rw [differential_frame]
  let v := (KPContCotangentActualGenuineTwistIsotropy.q e x hx).symm
    (EuclideanSpace.basisFun _ ℝ k)
  have hh : fderiv ℝ e.psi x (CotangentLogCoframe.H (d F) x v) =
      CotangentLogCoframe.H (d F) (e.psi x) (EuclideanSpace.basisFun _ ℝ k) := by
    apply (CotangentLogCoframe.C (d F) (e.psi x)).injective
    change Q e x v = _
    change KPContCotangentActualGenuineTwistIsotropy.q e x hx v = _
    simp [v, CotangentLogCoframe.H]
  rw [← hh]
  have hdv := congrArg (fun A : KPContCotangentActualOverlap.M F →L[ℝ] ℂ => A (CotangentLogCoframe.H (d F) x v)) hd
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    differential_frame_sum] at hdv
  rw [hdv]
  change _ = c *
    (KPContCotangentRealOrthogonalComplexification.operatorComplexification _ (Q e x)
      (CotangentLogCoframe.j (d F) (HyperbolicChart.differential (d F) f x))) k
  rw [KPContCotangentRealOrthogonalComplexification.operatorComplexification_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  have hv : v l = Q e x (EuclideanSpace.basisFun _ ℝ l) k := by
    have hi := (KPContCotangentActualGenuineTwistIsotropy.q e x hx).inner_map_map
      v (EuclideanSpace.basisFun _ ℝ l)
    have hvq : KPContCotangentActualGenuineTwistIsotropy.q e x hx v =
        EuclideanSpace.basisFun _ ℝ k := by simp [v]
    rw [hvq] at hi
    change inner ℝ (EuclideanSpace.basisFun _ ℝ k)
      (Q e x (EuclideanSpace.basisFun _ ℝ l)) =
      inner ℝ v (EuclideanSpace.basisFun _ ℝ l) at hi
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      EuclideanSpace.basisFun_apply, Pi.single_apply] using hi.symm
  rw [hv]

private theorem differentiable_zext {a : ActualChart (U := U) (H := H)}
    {f : omega a → ℂ} (hf : SmoothOnLift a f) (x : omega a) :
    DifferentiableAt ℝ (zext a f) x.val :=
  ((smooth_zext hf).differentiableOn (by simp) x.val x.property).differentiableAt
    ((isOpen_omega a).mem_nhds x.property)

private theorem la (x : KPCuspGenuineMonodromy.SymmetricSpace F) :
    labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) x) = x := by
  funext k
  simp [labeledA, labeledAInv]
private theorem al (x : KPContCotangentActualOverlap.M F) :
    labeledAInv (placeEquiv F ζ hζ) (labeledA (placeEquiv F ζ hζ) x) = x := by
  simp [labeledA, labeledAInv]
 def coord (g : KPCuspArithmetic.PGL2 F) (x : KPContCotangentActualOverlap.M F) :=
  labeledAInv (placeEquiv F ζ hζ) (g • labeledA (placeEquiv F ζ hζ) x)
local notation "cmap" => coord (ζ:=ζ) (hζ:=hζ)

 theorem coord_continuous (g : KPCuspArithmetic.PGL2 F) : Continuous (coord (ζ:=ζ) (hζ:=hζ) g) := by
  apply (CotangentLogCoframe.A (d F)).symm.continuous.comp
  apply continuous_pi
  intro k
  exact (continuous_apply _).comp ((KPCuspSiegel.continuous_action F g).comp (by
    apply continuous_pi
    intro k
    exact (continuous_apply _).comp (CotangentLogCoframe.A (d F)).continuous))
 theorem chart_coord (a b : ShrunkChart F ζ hζ U R P H)
    (h : a.component = b.component)
    (g : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative a.component)) :
    coordinateMap (isotropyChart a) (targetChart a b h) g = cmap g.val := by
  rcases a with ⟨i,ca,oa,da,dao,dac,das,dai⟩
  rcases b with ⟨j,cb,ob,db,dbo,dbc,dbs,dbi⟩
  dsimp at h
  subst j
  funext x
  simp [coordinateMap, isotropyChart, targetChart, ChartKind.representative, coord]
 theorem chart_omega (a b : ShrunkChart F ζ hζ U R P H)
    (h : a.component = b.component) :
    (targetChart a b h).omega = (isotropyChart b).omega := by
  rcases a with ⟨i,ca,oa,da,dao,dac,das,dai⟩
  rcases b with ⟨j,cb,ob,db,dbo,dbc,dbs,dbi⟩
  dsimp at h
  subst j
  rfl
 theorem omega_open (a : ShrunkChart F ζ hζ U R P H) : IsOpen (omega a) := by
  apply a.domain_open.preimage
  apply continuous_pi
  intro k
  exact (continuous_apply _).comp (CotangentLogCoframe.A (d F)).continuous
 theorem omega_subset (a : ShrunkChart F ζ hζ U R P H) :
    omega a ⊆ (isotropyChart a).omega := by
  intro x hx
  exact a.closure_subset (subset_closure hx)
 def make (a b : ShrunkChart F ζ hζ U R P H) (h : a.component = b.component)
    (g : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative a.component)) :
    ActualBranch a b := by
  let he := KPCuspGenuineMonodromy.finiteComparison_exists F ζ hζ U _ g
  let r := he.choose
  let u := he.choose_spec.choose
  have hu := he.choose_spec.choose_spec
  have ht : Set.MapsTo (coordinateMap (isotropyChart a) (targetChart a b h) g)
      (omega a ∩ cmap g.val ⁻¹' omega b) (isotropyChart b).omega := by
    rw [chart_coord a b h g]
    exact fun _ hx => omega_subset b hx.2
  exact {
    component_eq := h
    arrow := {
      gamma := g, root := r⁻¹, levelLift := u,
      finite_comparison := by simpa only [inv_inv] using hu
      domain := omega a ∩ cmap g.val ⁻¹' omega b
      isOpen_domain := (omega_open a).inter ((omega_open b).preimage (coord_continuous g.val))
      source := fun _ hx => omega_subset a hx.1
      target := by rw [chart_omega a b h]; exact ht }
    source_shrinking := fun _ hx => hx.1
    target_shrinking := by
      change Set.MapsTo (coordinateMap (isotropyChart a) (targetChart a b h) g)
        (omega a ∩ cmap g.val ⁻¹' omega b) (omega b)
      rw [chart_coord a b h g]
      exact fun _ hx => hx.2
    target_larger := ht }
private theorem q_coord (a b : ShrunkChart F ζ hζ U R P H)
    (h : a.component = b.component)
    (g : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative a.component))
    (x : KPContCotangentActualOverlap.M F) : q b (cmap g.val x) = q a x := by
  rcases a with ⟨i,ca,oa,da,dao,dac,das,dai⟩
  rcases b with ⟨j,cb,ob,db,dbo,dbc,dbs,dbi⟩
  dsimp at h
  subst j
  apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative i))
  simp only [coord, la]
  apply Quotient.sound
  exact ⟨g, rfl⟩

private theorem q_branch {a b : ActualChart (U := U) (H := H)} (e : ActualBranch a b)
    (x : KPContCotangentActualOverlap.M F) : q b (e.arrow.psi x) = q a x := by
  rw [show e.arrow.psi = cmap e.arrow.gamma.val from chart_coord a b e.component_eq e.arrow.gamma]
  exact q_coord a b e.component_eq e.arrow.gamma x

private theorem cutoff_norm_branch (η : Cutoff F ζ hζ U R P H)
    {a b : ActualChart (U := U) (H := H)} (e : ActualBranch a b)
    (x : KPContCotangentActualOverlap.M F) (hx : x ∈ e.arrow.domain) :
    ‖cutoffDifferential η b ⟨e.arrow.psi x, e.target_shrinking hx⟩‖ =
      ‖cutoffDifferential η a ⟨x, e.source_shrinking hx⟩‖ := by
  have hu (a : ActualChart (U := U) (H := H)) : SmoothOnLift a (cutoffLift η a) :=
    smooth_ofReal (η.smooth a)
  have he : (fun y => zext b (cutoffLift η b) (e.arrow.psi y)) =ᶠ[𝓝 x]
      (1:ℂ) • zext a (cutoffLift η a) := by
    filter_upwards [e.arrow.isOpen_domain.mem_nhds hx] with y hy
    simp [zext, e.source_shrinking hy, e.target_shrinking hy,
      cutoffLift, q_branch e y]
  have hd := differential_arrow_const e.arrow 1
    (zext a (cutoffLift η a)) (zext b (cutoffLift η b)) x hx
    (differentiable_zext (hu a) ⟨x,e.source_shrinking hx⟩)
    (differentiable_zext (hu b) ⟨_,e.target_shrinking hx⟩) he
  rw [one_smul] at hd
  change ‖CotangentLogCoframe.j (d F)
    (HyperbolicChart.differential (d F) (zext b (cutoffLift η b)) (e.arrow.psi x))‖ = _
  rw [hd]
  exact (KPContCotangentRealOrthogonalComplexification.orthogonalComplexification _
    (KPContCotangentActualGenuineTwistIsotropy.q e.arrow x hx)).norm_map _

private theorem cutoff_norm_fiber (η : Cutoff F ζ hζ U R P H)
    (a b : ActualChart (U := U) (H := H)) (x : omega a) (y : omega b)
    (hxy : q a x.val = q b y.val) :
    ‖cutoffDifferential η a x‖ = ‖cutoffDifferential η b y‖ := by
  have hc : a.component = b.component := by
    have he : (H.atlas U).components
        ⟨a.component, KPCuspSiegel.projection F _ (labeledA (placeEquiv F ζ hζ) x.val)⟩ =
      (H.atlas U).components
        ⟨b.component, KPCuspSiegel.projection F _ (labeledA (placeEquiv F ζ hζ) y.val)⟩ := by
      simpa only [(H.atlas U).components_formula, KPContCotangentOverlapRationalBranches.q] using hxy
    exact congrArg Sigma.fst ((H.atlas U).components.injective he)
  suffices he : ∃ (e : ActualBranch a b) (hx : x.val ∈ e.arrow.domain), e.arrow.psi x.val = y.val by
    obtain ⟨e,hx,he⟩ := he
    simpa [he] using (cutoff_norm_branch η e x.val hx).symm
  rcases a with ⟨i,ca,oa,da,dao,dac,das,dai⟩
  rcases b with ⟨j,cb,ob,db,dbo,dbc,dbs,dbi⟩
  dsimp at hc
  subst j
  have hi : Function.Injective (KPFiniteCuspAtlas.componentMap F ζ hζ U
      ((H.atlas U).representative i)) := by
    intro u v huv
    have he : (H.atlas U).components ⟨i,u⟩ = (H.atlas U).components ⟨i,v⟩ := by
      simpa only [(H.atlas U).components_formula] using huv
    exact eq_of_heq (Sigma.mk.inj ((H.atlas U).components.injective he)).2
  obtain ⟨g,hg⟩ := Quotient.exact (hi hxy)
  change g.val • labeledA (placeEquiv F ζ hζ) y.val = labeledA (placeEquiv F ζ hζ) x.val at hg
  let a : ActualChart (U := U) (H := H) := ⟨i,ca,oa,da,dao,dac,das,dai⟩
  let b : ActualChart (U := U) (H := H) := ⟨i,cb,ob,db,dbo,dbc,dbs,dbi⟩
  have he : cmap g.val⁻¹ x.val = y.val := by
    rw [coord, ← hg, inv_smul_smul, al]
  refine ⟨make a b rfl g⁻¹, ⟨x.property, ?_⟩, ?_⟩
  · change cmap (g⁻¹).val x.val ∈ omega b
    simpa only [Subgroup.coe_inv, he] using y.property
  · change coordinateMap (isotropyChart a) (targetChart a b rfl) g⁻¹ x.val = y.val
    rw [chart_coord, Subgroup.coe_inv, he]

private theorem cutoff_norm_continuous (η : Cutoff F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) : Continuous (fun x : omega a => ‖cutoffDifferential η a x‖ ^ 2) := by
  obtain ⟨g,hg,he⟩ := smooth_differential (smooth_ofReal (η.smooth a))
  have h : (fun x : omega a => cutoffDifferential η a x) = (omega a).domRestrict g := by
    funext x; exact (he x).symm
  rw [show (fun x : omega a => ‖cutoffDifferential η a x‖ ^ 2) =
    (fun x : omega a => ‖g x.val‖ ^ 2) from congrArg (fun f => fun x => ‖f x‖ ^ 2) h]
  exact hg.continuousOn.restrict.norm.pow 2

private theorem exists_chart_point (x : Base F ζ hζ U) :
    ∃ (a : ActualChart (U := U) (H := H)) (y : omega a), q a y.val = x := by
  obtain ⟨cov⟩ := (kp_cont_actual_cotangent_countable_shrinking F ζ hζ U R P H).2
  have hx : x ∈ ⋃ n, (cov.chart n).baseDomain := by rw [cov.covers]; trivial
  obtain ⟨n,y,hy⟩ := Set.mem_iUnion.mp hx
  refine ⟨cov.chart n, coordinates (cov.chart n) y, ?_⟩
  change KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative (cov.chart n).component)
    (KPCuspSiegel.projection F _ (labeledA (placeEquiv F ζ hζ)
      (labeledAInv (placeEquiv F ζ hζ) y.val))) = x
  rw [la]; exact hy

private theorem continuous_iff_quotient {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {q : X → Y} (hq : IsQuotientMap q)
    (f : Y → Z) : Continuous f ↔ Continuous (f ∘ q) := by
  refine ⟨fun h => h.comp hq.continuous, fun h => ?_⟩
  exact Continuous.mk fun s hs => by
    rw [← hq.isOpen_preimage]
    exact h.isOpen_preimage s hs

private theorem q_coordinates (a : ActualChart (U := U) (H := H)) (y : a.domain) :
    q a (coordinates a y).val = a.toBase y := by
  simp only [ShrunkChart.toBase, KPContCotangentOverlapRationalBranches.q, coordinates]
  rw [la]

end NormDescentHelpers

theorem differentialNormSquared_descends (η : Cutoff F ζ hζ U R P H) :
    ∃! f : Base F ζ hζ U → ℝ, Continuous f ∧
      ∀ (a : ActualChart (U := U) (H := H)) (y : omega a),
        f (q a y.val) = ‖cutoffDifferential η a y‖ ^ 2 := by
  classical
  choose chart point hpoint using (exists_chart_point (R := R) (P := P) (H := H))
  let f : Base F ζ hζ U → ℝ := fun x => ‖cutoffDifferential η (chart x) (point x)‖ ^ 2
  have hf (a : ActualChart (U := U) (H := H)) (y : omega a) :
      f (q a y.val) = ‖cutoffDifferential η a y‖ ^ 2 := by
    dsimp only [f]
    rw [cutoff_norm_fiber η (chart (q a y.val)) a (point (q a y.val)) y (hpoint _)]
  have hcont : Continuous f := by
    obtain ⟨cover⟩ := (kp_cont_actual_cotangent_countable_shrinking F ζ hζ U R P H).2
    refine continuous_of_cover_nhds (s := fun n => (cover.chart n).baseDomain) ?_ ?_
    · intro x
      have hx : x ∈ ⋃ n, (cover.chart n).baseDomain := by rw [cover.covers]; trivial
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
      exact ⟨n, (cover.properties n).base_open.mem_nhds hn⟩
    · intro n
      let a := cover.chart n
      have hloc := (cutoff_norm_continuous η a).comp
        (KPContActualCotangentPieceHilbertSum.coordinates_continuous a)
      have he : (fun z : a.baseDomain => f z.val) ∘ a.quotientMap =
          (fun y : a.domain => ‖cutoffDifferential η a
            (KPContActualCotangentPieceHilbertSum.coordinates a y)‖ ^ 2) := by
        funext y
        change f (a.toBase y) = _
        rw [← q_coordinates a y, hf]
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_iff_quotient
        (every_shrunkChart_properties F ζ hζ U R P H a).quotient _).mpr (he ▸ hloc)
  refine ⟨f, ⟨hcont,hf⟩, ?_⟩
  intro g hg
  funext x
  obtain ⟨a,y,hy⟩ := exists_chart_point (R := R) (P := P) (H := H) x
  rw [← hy, hg.2, hf]

def differentialNormSquared (η : Cutoff F ζ hζ U R P H) : Base F ζ hζ U → ℝ :=
  Classical.choose (differentialNormSquared_descends F ζ hζ U R P H η)

theorem differentialNormSquared_chart (η : Cutoff F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) (y : omega a) :
    differentialNormSquared F ζ hζ U R P H η (q a y.val) =
      ‖cutoffDifferential η a y‖ ^ 2 := by
  exact (Classical.choose_spec (differentialNormSquared_descends F ζ hζ U R P H η)).1.2 a y

theorem differentialSupport_eq_tsupport (η : Cutoff F ζ hζ U R P H) :
    differentialSupport F ζ hζ U R P H η =
      tsupport (differentialNormSquared F ζ hζ U R P H η) := by
  obtain ⟨cov⟩ := (kp_cont_actual_cotangent_countable_shrinking F ζ hζ U R P H).2
  have hcov : ∀ x : Base F ζ hζ U, ∃ n, x ∈ (cov.chart n).baseDomain := by
    intro x
    have h := cov.covers
    rw [Set.eq_univ_iff_forall] at h
    simpa [Set.mem_iUnion] using h x
  unfold differentialSupport tsupport
  congr 1
  ext x
  constructor
  · rintro ⟨a, y, rfl, hy⟩
    simp only [Function.mem_support]
    rw [differentialNormSquared_chart F ζ hζ U R P H η a y]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
  · intro hx
    simp only [Function.mem_support] at hx
    obtain ⟨n, hn⟩ := hcov x
    obtain ⟨y, hy⟩ := hn
    let x' : KPContCotangentActualOverlap.M F := KPContCotangentActualOverlap.labeledAInv
      (KPContCotangentActualOverlap.placeEquiv F ζ hζ) y.val
    have hx' : KPContCotangentActualOverlap.labeledA
        (KPContCotangentActualOverlap.placeEquiv F ζ hζ) x' = y.val := by
      funext k
      show (CotangentLogCoframe.A (KPContCotangentActualOverlap.d F))
          ((CotangentLogCoframe.A (KPContCotangentActualOverlap.d F)).symm
            (fun k' => y.val (KPContCotangentActualOverlap.placeEquiv F ζ hζ k')))
          ((KPContCotangentActualOverlap.placeEquiv F ζ hζ).symm k) = y.val k
      rw [ContinuousLinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hmem : x' ∈ KPContCotangentOverlapRationalBranches.omega (cov.chart n) := by
      show KPContCotangentActualOverlap.labeledA
        (KPContCotangentActualOverlap.placeEquiv F ζ hζ) x' ∈ (cov.chart n).domain
      rw [hx']; exact y.property
    have hqx : KPContCotangentOverlapRationalBranches.q (cov.chart n) x' = x := by
      rw [← hy]
      unfold KPContCotangentOverlapRationalBranches.q ShrunkChart.toBase
      rw [hx']
    refine ⟨cov.chart n, ⟨x', hmem⟩, hqx, ?_⟩
    · rw [← hqx] at hx
      rw [differentialNormSquared_chart F ζ hζ U R P H η (cov.chart n) ⟨x', hmem⟩] at hx
      exact fun hz => hx (by rw [hz]; simp)

def collarError (χ₀ : Cutoff F ζ hζ U R P H)
    (χ : CuspIndex F ζ hζ U R P H → Cutoff F ζ hζ U R P H) : Base F ζ hζ U → ℝ :=
  fun x => differentialNormSquared F ζ hζ U R P H χ₀ x +
    ∑ c, differentialNormSquared F ζ hζ U R P H (χ c) x

theorem continuous_differentialNormSquared (η : Cutoff F ζ hζ U R P H) :
    Continuous (differentialNormSquared F ζ hζ U R P H η) :=
  (Classical.choose_spec (differentialNormSquared_descends F ζ hζ U R P H η)).1.1

theorem differentialNormSquared_nonnegative (η : Cutoff F ζ hζ U R P H) (x : Base F ζ hζ U) :
    0 ≤ differentialNormSquared F ζ hζ U R P H η x := by
  obtain ⟨cov⟩ := (kp_cont_actual_cotangent_countable_shrinking F ζ hζ U R P H).2
  have hx : x ∈ ⋃ n, (cov.chart n).baseDomain := by rw [cov.covers]; trivial
  obtain ⟨n, y, hy⟩ := Set.mem_iUnion.mp hx
  let z := KPContActualCotangentPieceHilbertSum.coordinates (cov.chart n) y
  have hz : q (cov.chart n) z.val = x := by
    change KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative (cov.chart n).component)
      (KPCuspSiegel.projection F _ (KPContCotangentActualOverlap.labeledA
        (KPContCotangentActualOverlap.placeEquiv F ζ hζ) z.val)) = x
    have he : KPContCotangentActualOverlap.labeledA
        (KPContCotangentActualOverlap.placeEquiv F ζ hζ) z.val = y.val := by
      funext k
      simp [z, KPContActualCotangentPieceHilbertSum.coordinates,
        KPContCotangentActualOverlap.labeledA, KPContCotangentActualOverlap.labeledAInv]
    rw [he]
    exact hy
  rw [← hz, differentialNormSquared_chart]
  exact sq_nonneg _

theorem collarError_continuous_nonnegative (χ₀ : Cutoff F ζ hζ U R P H)
    (χ : CuspIndex F ζ hζ U R P H → Cutoff F ζ hζ U R P H) :
    Continuous (collarError F ζ hζ U R P H χ₀ χ) ∧
      ∀ x, 0 ≤ collarError F ζ hζ U R P H χ₀ χ x := by
  refine ⟨(continuous_differentialNormSquared F ζ hζ U R P H χ₀).add
    (continuous_finsetSum _ (fun c _ => continuous_differentialNormSquared F ζ hζ U R P H (χ c))), ?_⟩
  intro x
  exact add_nonneg (differentialNormSquared_nonnegative F ζ hζ U R P H χ₀ x)
    (Finset.sum_nonneg (fun c _ => differentialNormSquared_nonnegative F ζ hζ U R P H (χ c) x))

theorem collarError_compact_bounded (χ₀ : Cutoff F ζ hζ U R P H)
    (χ : CuspIndex F ζ hζ U R P H → Cutoff F ζ hζ U R P H)
    (h₀ : IsCompact (differentialSupport F ζ hζ U R P H χ₀))
    (hχ : ∀ c, IsCompact (differentialSupport F ζ hζ U R P H (χ c))) :
    HasCompactSupport (collarError F ζ hζ U R P H χ₀ χ) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x, collarError F ζ hζ U R P H χ₀ χ x ≤ C := by
  have h₀' : HasCompactSupport (differentialNormSquared F ζ hζ U R P H χ₀) := by
    rw [HasCompactSupport, ← differentialSupport_eq_tsupport]; exact h₀
  have hχ' : ∀ c, HasCompactSupport (differentialNormSquared F ζ hζ U R P H (χ c)) := by
    intro c
    rw [HasCompactSupport, ← differentialSupport_eq_tsupport]; exact hχ c
  have hsum : ∀ s : Finset (CuspIndex F ζ hζ U R P H),
      HasCompactSupport (fun x => ∑ c ∈ s, differentialNormSquared F ζ hζ U R P H (χ c) x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact HasCompactSupport.zero
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hχ' a).add ih
  have hc : HasCompactSupport (collarError F ζ hζ U R P H χ₀ χ) :=
    h₀'.add (hsum Finset.univ)
  have hcont := (collarError_continuous_nonnegative F ζ hζ U R P H χ₀ χ).1
  obtain ⟨C, hC⟩ := hcont.bddAbove_range_of_hasCompactSupport hc
  refine ⟨hc, max C 0, le_max_right _ _, fun x => ?_⟩
  exact (hC (Set.mem_range_self x)).trans (le_max_left _ _)

structure SquareEndPartition (T : ℝ) where
  χ₀ : Cutoff F ζ hζ U R P H
  χ : CuspIndex F ζ hζ U R P H → Cutoff F ζ hζ U R P H
  ρ : Cutoff F ζ hζ U R P H
  A : ℝ
  B : ℝ
  T_lt_A : T < A
  A_lt_B : A < B
  core_range : ∀ x, 0 ≤ χ₀.val x ∧ χ₀.val x ≤ 1
  cusp_range : ∀ c x, 0 ≤ (χ c).val x ∧ (χ c).val x ≤ 1
  square_sum : ∀ x, χ₀.val x ^ 2 + ∑ c, (χ c).val x ^ 2 = 1
  compact_core_support : HasCompactSupport χ₀.val

  cusp_support_in_tail : ∀ c, tsupport (χ c).val ⊆
    KPContActualCollarBuffer.endSet F ζ hζ U R P H T c

  cusp_zero_off_own_end : ∀ c x,
    x ∉ KPContActualCollarBuffer.endSet F ζ hζ U R P H A c → (χ c).val x = 0
  cusp_zero_other_ends : ∀ c c', c ≠ c' → ∀ x,
    x ∈ KPContActualCollarBuffer.endSet F ζ hζ U R P H T c' → (χ c).val x = 0
  cusp_one_high : ∀ c (z : KPCuspCharts.Coordinates F), B ≤ z.2 →
    (χ c).val (KPContActualCollarBuffer.chartLift F ζ hζ U R P H c z) = 1
  core_one_below : ∀ x,
    (∀ c, x ∉ KPContActualCollarBuffer.endSet F ζ hζ U R P H A c) → χ₀.val x = 1
  core_zero_high : ∀ c (z : KPCuspCharts.Coordinates F), B ≤ z.2 →
    χ₀.val (KPContActualCollarBuffer.chartLift F ζ hζ U R P H c z) = 0
  compact_core_differential : IsCompact (differentialSupport F ζ hζ U R P H χ₀)
  compact_cusp_differential : ∀ c,
    IsCompact (differentialSupport F ζ hζ U R P H (χ c))
  error_nonnegative : ∀ x, 0 ≤ collarError F ζ hζ U R P H χ₀ χ x
  error_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, collarError F ζ hζ U R P H χ₀ χ x ≤ C
  compact_error_support : HasCompactSupport (collarError F ζ hζ U R P H χ₀ χ)
  rho_range : ∀ x, 0 ≤ ρ.val x ∧ ρ.val x ≤ 1
  compact_rho_support : HasCompactSupport ρ.val

  rho_one_neighborhood : ∃ V : Set (Base F ζ hζ U), IsOpen V ∧
    tsupport χ₀.val ∪ tsupport (collarError F ζ hζ U R P H χ₀ χ) ⊆ V ∧
    ∀ x ∈ V, ρ.val x = 1
  core_multiplier : SectorMultiplier F ζ hζ U R P H χ₀
  cusp_multiplier : ∀ c, SectorMultiplier F ζ hζ U R P H (χ c)
  rho_multiplier : SectorMultiplier F ζ hζ U R P H ρ
  core_multiplier_contraction : ‖core_multiplier.op‖ ≤ 1
  cusp_multiplier_contraction : ∀ c, ‖(cusp_multiplier c).op‖ ≤ 1
  rho_multiplier_contraction : ‖rho_multiplier.op‖ ≤ 1

  no_ends : IsEmpty (CuspIndex F ζ hζ U R P H) →
    IsCompact (Set.univ : Set (Base F ζ hζ U)) ∧
      (∀ x, χ₀.val x = 1) ∧ (∀ x, ρ.val x = 1)

section ConstructionHelpers

 def angle (A B t : ℝ) := (Real.pi / 2) * Real.smoothTransition ((t-A)/(B-A))
private theorem angle_smooth (A B : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (angle A B) := by
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
private theorem angle_zero {A B t : ℝ} (hAB : A < B) (ht : t ≤ A) : angle A B t = 0 := by
  unfold angle
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (le_of_lt (sub_pos.mpr hAB))), mul_zero]
private theorem angle_one {A B t : ℝ} (hAB : A < B) (ht : B ≤ t) : angle A B t = Real.pi / 2 := by
  unfold angle
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hAB)).mpr (by linarith)), mul_one]
private theorem angle_range (A B t : ℝ) : 0 ≤ angle A B t ∧ angle A B t ≤ Real.pi / 2 := by
  have hp := le_of_lt Real.pi_pos
  constructor
  · exact mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)
  · exact mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)
private theorem sin_range (A B t : ℝ) : 0 ≤ Real.sin (angle A B t) ∧ Real.sin (angle A B t) ≤ 1 := by
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi (angle_range A B t).1 (by have := (angle_range A B t).2; have := Real.pi_pos; linarith), Real.sin_le_one _⟩
private theorem cos_range (A B t : ℝ) : 0 ≤ Real.cos (angle A B t) ∧ Real.cos (angle A B t) ≤ 1 := by
  exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by have := (angle_range A B t).1; have := Real.pi_pos; linarith, (angle_range A B t).2⟩, Real.cos_le_one _⟩

private theorem multiplier_contraction (η : Cutoff F ζ hζ U R P H)
    (hη : ∀ x, |η.val x| ≤ 1) (m : SectorMultiplier F ζ hζ U R P H η) : ‖m.op‖ ≤ 1 := by
  refine m.op.opNorm_le_bound zero_le_one fun u => ?_
  change ‖(m.op u).val‖ ≤ 1 * ‖u.val‖
  rw [one_mul, Lp.norm_def, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top u.val)
  apply eLpNorm_mono_ae (Lp.aestronglyMeasurable (m.op u).val)
  filter_upwards [m.ae_apply u] with x hx
  rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hη _)

 def sumCutoff {ι : Type*} (s : Finset ι) (η : ι → Cutoff F ζ hζ U R P H) : Cutoff F ζ hζ U R P H :=
  ⟨fun x => ∑ i ∈ s, (η i).val x, fun a => by
    choose g hg he using (fun i => (η i).smooth a)
    refine ⟨fun x => ∑ i ∈ s, g i x, ?_, ?_⟩
    · exact ContDiffOn.sum (fun i _ => hg i)
    · intro x; simp only [he]⟩
private theorem differential_zero_of_germ (η : Cutoff F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) (x : omega a) (r : ℝ)
    (he : (fun y => η.val (q a y)) =ᶠ[𝓝 x.val] (fun _ => r)) :
    cutoffDifferential η a x = 0 := by
  have hopen : IsOpen (omega a) := by
    exact a.domain_open.preimage (by
      apply continuous_pi
      intro k
      exact (continuous_apply _).comp (CotangentLogCoframe.A (KPContCotangentActualOverlap.d F)).continuous)
  have hext : liftExtension a (cutoffLift η a) =ᶠ[𝓝 x.val] (fun _ => (r : ℂ)) := by
    filter_upwards [he, hopen.mem_nhds x.property] with y hy hmem
    simp only [liftExtension, dite_eq_left hmem, cutoffLift,hy]
  ext ⟨i,k⟩
  fin_cases k <;> simp [cutoffDifferential, chartDifferential, CotangentLogCoframe.j,
    HyperbolicChart.differential, HyperbolicChart.coordinateDerivative, hext.fderiv_eq]

private theorem endChart_continuous (τ : ℝ) (c : CuspIndex F ζ hζ U R P H) :
    Continuous (KPContActualCollarBuffer.endChart F ζ hζ U R P H τ c) := by
  apply Continuous.comp _ (show Continuous (KPFiniteCuspAtlas.endMap F
    (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative c.1))
    (((H.atlas U).cuspAtlas c.1).cusp c.2)
    (((H.atlas U).cuspAtlas c.1).representative c.2) τ) from ?_)
  · have hh := (H.atlas U).components.continuous.comp (continuous_sigmaMk (i := c.1))
    simpa only [Function.comp_def, (H.atlas U).components_formula] using hh
  · apply Continuous.quotient_lift
    have hact : Continuous (KPCuspSiegel.action F (((H.atlas U).cuspAtlas c.1).representative c.2)) :=
      (by unfold KPCuspSiegel.action KPCuspSiegel.glAction
          exact (KPArch.productAction_contDiff _ _).continuous)
    exact continuous_quotient_mk'.comp
      (hact.comp ((KPCuspCharts.toArch_contDiff F).continuous.comp continuous_subtype_val))
private theorem compact_slab (c : CuspIndex F ζ hζ U R P H) (L B : ℝ) :
    ∃ K : Set (Base F ζ hζ U), IsCompact K ∧
      ∀ z : KPCuspCharts.Coordinates F, z.2 ∈ Set.Icc L B →
        KPContActualCollarBuffer.chartLift F ζ hζ U R P H c z ∈ K := by
  let G := ((H.atlas U).cuspAtlas c.1).geometry c.2
  let S := KPContActualCollarBuffer.Stabilizer F ζ hζ U R P H c
  letI : CompactSpace (KPCuspCharts.CrossQuotient F S) := G.compact_cross
  letI : CompactSpace (Set.Icc L B) := isCompact_iff_compactSpace.mp isCompact_Icc
  let f : KPCuspCharts.CrossQuotient F S × Set.Icc L B → Base F ζ hζ U := fun p =>
    KPContActualCollarBuffer.endChart F ζ hζ U R P H (L-1) c
      (G.highPresentation (L-1) (p.1, ⟨p.2.val, by change L-1 < p.2.val; have := p.2.property.1; linarith⟩))
  have hf : Continuous f := (endChart_continuous F ζ hζ U R P H (L-1) c).comp
    ((G.highPresentation (L-1)).continuous.comp (by fun_prop))
  refine ⟨Set.range f, isCompact_range hf, ?_⟩
  intro z hz
  refine ⟨(Quotient.mk _ z.1, ⟨z.2,hz⟩), ?_⟩
  dsimp only [f]
  rw [G.highPresentation_formula]
  rfl
private theorem end_lift_range (τ : ℝ) (c : CuspIndex F ζ hζ U R P H) :
    KPContActualCollarBuffer.chartLift F ζ hζ U R P H c ''
      {z : KPCuspCharts.Coordinates F | τ < z.2} =
    KPContActualCollarBuffer.endSet F ζ hζ U R P H τ c := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨KPCuspSiegel.projection F _
      (((H.atlas U).cuspAtlas c.1).representative c.2 • KPCuspCharts.toArch F z), ?_, rfl⟩
    refine ⟨_, ⟨KPCuspCharts.toArch F z, ?_, rfl⟩, rfl⟩
    change τ < KPCuspLogShape.meanHeight _ (KPCuspCharts.toArch F z)
    rw [KPCuspCharts.toArch_meanHeight F (((H.atlas U).cuspAtlas c.1).geometry c.2).positive_dimension]
    exact hz
  · rintro ⟨u,⟨w,⟨v,hv,rfl⟩,rfl⟩,rfl⟩
    let z := (KPCuspCharts.toArchHomeomorph F
      (((H.atlas U).cuspAtlas c.1).geometry c.2).positive_dimension).symm v
    refine ⟨z, hv, ?_⟩
    change KPContActualCollarBuffer.chartLift F ζ hζ U R P H c z = _
    simp only [KPContActualCollarBuffer.chartLift]
    congr 2
    exact congrArg (fun w => (((H.atlas U).cuspAtlas c.1).representative c.2 • w))
      ((KPCuspCharts.toArchHomeomorph F _).apply_symm_apply v)
private theorem ends_antitone {s t : ℝ} (hst : s ≤ t)
    (c : CuspIndex F ζ hζ U R P H) :
    KPContActualCollarBuffer.endSet F ζ hζ U R P H t c ⊆
      KPContActualCollarBuffer.endSet F ζ hζ U R P H s c := by
  rw [← end_lift_range F ζ hζ U R P H t c, ← end_lift_range F ζ hζ U R P H s c]
  exact Set.image_mono fun z hz => lt_of_le_of_lt hst hz
private theorem all_ends_open (t : ℝ) (c : CuspIndex F ζ hζ U R P H) :
    IsOpen (KPContActualCollarBuffer.endSet F ζ hζ U R P H t c) := by
  have hop : IsOpenMap (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative c.1)) := by
    have he := (H.atlas U).components.isOpenMap.comp (isOpenMap_sigmaMk (i := c.1))
    simpa only [Function.comp_def, (H.atlas U).components_formula] using he
  exact hop _ (KPFiniteAdelicCuspEnds.component_open_end F _ _ t)
private theorem compact_truncated_core (B : ℝ) :
    IsCompact ((⋃ c : CuspIndex F ζ hζ U R P H,
      KPContActualCollarBuffer.endSet F ζ hζ U R P H B c)ᶜ) := by
  classical
  choose K hK hslab using (fun c : CuspIndex F ζ hζ U R P H =>
    compact_slab F ζ hζ U R P H c (H.atlas U).threshold B)
  let core := (⋃ c : CuspIndex F ζ hζ U R P H,
      KPContActualCollarBuffer.endSet F ζ hζ U R P H (H.atlas U).threshold c)ᶜ
  have hc : IsCompact core := by
    convert (H.atlas U).compact_core using 1
    ext x
    simp only [core, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_diff, Set.mem_univ,
      true_and, KPContActualCollarBuffer.endSet]
    simp only [Sigma.exists]
  have hcompact : IsCompact (core ∪ ⋃ c, K c) := hc.union (isCompact_iUnion hK)
  apply hcompact.of_isClosed_subset
  · exact (isOpen_iUnion (all_ends_open F ζ hζ U R P H B)).isClosed_compl
  · intro x hx
    by_cases hcore : x ∈ core
    · exact Or.inl hcore
    · right
      have hh : x ∈ ⋃ c : CuspIndex F ζ hζ U R P H,
          KPContActualCollarBuffer.endSet F ζ hζ U R P H (H.atlas U).threshold c :=
        not_not.mp hcore
      obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hh
      rw [← end_lift_range F ζ hζ U R P H (H.atlas U).threshold c] at hc
      obtain ⟨z,hz,rfl⟩ := hc
      have hzB : z.2 ≤ B := by
        by_contra hn
        apply hx
        exact Set.mem_iUnion.mpr ⟨c, by rw [← end_lift_range F ζ hζ U R P H B c]; exact ⟨z,lt_of_not_ge hn,rfl⟩⟩
      exact Set.mem_iUnion.mpr ⟨c,hslab c z ⟨hz.le,hzB⟩⟩

private theorem height_tail (D : ℝ) (buf : KPContActualCollarBuffer.CollarBuffer F ζ hζ U R P H D)
    (c : CuspIndex F ζ hζ U R P H) {s : ℝ} (hs : buf.τ ≤ s) (x : Base F ζ hζ U) :
    x ∈ KPContActualCollarBuffer.endSet F ζ hζ U R P H s c ↔
      x ∈ KPContActualCollarBuffer.endSet F ζ hζ U R P H buf.τ c ∧
        s < KPContActualCollarBuffer.height F ζ hζ U R P H buf.τ c x := by
  constructor
  · intro hx
    rw [← end_lift_range F ζ hζ U R P H s c] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    refine ⟨?_, ?_⟩
    · rw [← buf.lift_range c]; exact ⟨z,lt_of_le_of_lt hs hz,rfl⟩
    · rw [buf.height_coordinates c z (lt_of_le_of_lt hs hz)]; exact hz
  · rintro ⟨hx,hheight⟩
    rw [← buf.lift_range c] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    rw [buf.height_coordinates c z hz] at hheight
    rw [← end_lift_range F ζ hζ U R P H s c]
    exact ⟨z,hheight,rfl⟩
private theorem zero_extension_off (D : ℝ) (buf : KPContActualCollarBuffer.CollarBuffer F ζ hζ U R P H D)
    (c : CuspIndex F ζ hζ U R P H) (φ : ℝ → ℝ) {s : ℝ} (hs : buf.τ ≤ s)
    (hφ : ∀ t, t ≤ s → φ t = 0) (x : Base F ζ hζ U)
    (hx : x ∉ KPContActualCollarBuffer.endSet F ζ hζ U R P H s c) :
    KPContActualCollarBuffer.zeroExtension F ζ hζ U R P H buf.τ c φ x = 0 := by
  by_cases he : x ∈ KPContActualCollarBuffer.endSet F ζ hζ U R P H buf.τ c
  · have ht : KPContActualCollarBuffer.height F ζ hζ U R P H buf.τ c x ≤ s := by
      by_contra hn
      exact hx ((height_tail F ζ hζ U R P H D buf c hs x).mpr ⟨he,lt_of_not_ge hn⟩)
    simpa only [KPContActualCollarBuffer.zeroExtension, Set.indicator_of_mem he] using hφ _ ht
  · simp [KPContActualCollarBuffer.zeroExtension,he]
private theorem zero_extension_support_tail (D : ℝ) (buf : KPContActualCollarBuffer.CollarBuffer F ζ hζ U R P H D)
    (c : CuspIndex F ζ hζ U R P H) (φ : ℝ → ℝ) {s t : ℝ}
    (ht : buf.τ ≤ t) (hts : t < s) (hDs : D ≤ s)
    (hφ : ∀ u, u ≤ s → φ u = 0) :
    tsupport (KPContActualCollarBuffer.zeroExtension F ζ hζ U R P H buf.τ c φ) ⊆
      KPContActualCollarBuffer.endSet F ζ hζ U R P H t c := by
  intro x hx
  by_contra hnot
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  by_cases hc : x ∈ closure (KPContActualCollarBuffer.endSet F ζ hζ U R P H buf.τ c)
  · by_cases he : x ∈ KPContActualCollarBuffer.endSet F ζ hζ U R P H buf.τ c
    · have ht' : KPContActualCollarBuffer.height F ζ hζ U R P H buf.τ c x ≤ t := by
        by_contra hn
        exact hnot ((height_tail F ζ hζ U R P H D buf c ht x).mpr ⟨he,lt_of_not_ge hn⟩)
      have hcont := (buf.height_continuous c x he).continuousAt ((buf.open_ends c).mem_nhds he)
      have hsmall := (isOpen_Iio.mem_nhds (lt_of_le_of_lt ht' hts))
      filter_upwards [hcont hsmall, (buf.open_ends c).mem_nhds he] with y hy hmem
      simp only [KPContActualCollarBuffer.zeroExtension,Set.indicator_of_mem hmem,Pi.zero_apply]
      exact hφ _ hy.le
    · have hf : x ∈ frontier (KPContActualCollarBuffer.endSet F ζ hζ U R P H buf.τ c) := by
        rw [frontier, (buf.open_ends c).interior_eq]; exact ⟨hc,he⟩
      obtain ⟨V,hV,hxV,hbound⟩ := buf.boundary_height_buffer c x hf
      filter_upwards [hV.mem_nhds hxV] with y hy
      by_cases hyE : y ∈ KPContActualCollarBuffer.endSet F ζ hζ U R P H buf.τ c
      · simp only [KPContActualCollarBuffer.zeroExtension,Set.indicator_of_mem hyE,Pi.zero_apply]
        exact hφ _ ((hbound y hy hyE).le.trans hDs)
      · simp [KPContActualCollarBuffer.zeroExtension,hyE]
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
    have he : y ∉ KPContActualCollarBuffer.endSet F ζ hζ U R P H buf.τ c := fun he => hy (subset_closure he)
    simp [KPContActualCollarBuffer.zeroExtension,he]

private theorem compact_differential_of_end_plateaus (η : Cutoff F ζ hζ U R P H)
    (B : ℝ) (hp : ∀ c, ∃ r : ℝ, ∀ x ∈ KPContActualCollarBuffer.endSet F ζ hζ U R P H B c,
      η.val x = r) : IsCompact (differentialSupport F ζ hζ U R P H η) := by
  apply (compact_truncated_core F ζ hζ U R P H B).of_isClosed_subset isClosed_closure
  apply closure_minimal _ ((isOpen_iUnion (all_ends_open F ζ hζ U R P H B)).isClosed_compl)
  rintro x ⟨a,y,rfl,hy⟩
  intro hx
  obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hx
  obtain ⟨r,hr⟩ := hp c
  have he : (fun z => η.val (q a z)) =ᶠ[𝓝 y.val] (fun _ => r) := by
    filter_upwards [((all_ends_open F ζ hζ U R P H B c).preimage (continuous_q a)).mem_nhds hc] with z hz
    exact hr _ hz
  exact hy (differential_zero_of_germ F ζ hζ U R P H η a y r he)

 def subCutoff (η ξ : Cutoff F ζ hζ U R P H) : Cutoff F ζ hζ U R P H :=
  ⟨η.val - ξ.val, fun a => by
    obtain ⟨g,hg,he⟩ := η.smooth a
    obtain ⟨k,hk,hke⟩ := ξ.smooth a
    exact ⟨g-k,hg.sub hk,fun x => by simp only [Pi.sub_apply,he,hke]⟩⟩

private theorem extension_other (D : ℝ) (buf : KPContActualCollarBuffer.CollarBuffer F ζ hζ U R P H D)
    {c c' : CuspIndex F ζ hζ U R P H} (hcc : c ≠ c') (φ : ℝ → ℝ)
    (x : Base F ζ hζ U) (hx : x ∈ KPContActualCollarBuffer.endSet F ζ hζ U R P H buf.τ c') :
    KPContActualCollarBuffer.zeroExtension F ζ hζ U R P H buf.τ c φ x = 0 := by
  have hn : x ∉ KPContActualCollarBuffer.endSet F ζ hζ U R P H buf.τ c := by
    intro hc
    exact Set.disjoint_left.mp (buf.disjoint_ends hcc) hc hx
  simp [KPContActualCollarBuffer.zeroExtension,hn]
private theorem extension_sum_at (D : ℝ) (buf : KPContActualCollarBuffer.CollarBuffer F ζ hζ U R P H D)
    (φ : ℝ → ℝ) (c : CuspIndex F ζ hζ U R P H) (x : Base F ζ hζ U)
    (hx : x ∈ KPContActualCollarBuffer.endSet F ζ hζ U R P H buf.τ c) :
    (∑ c', KPContActualCollarBuffer.zeroExtension F ζ hζ U R P H buf.τ c' φ x) =
      φ (KPContActualCollarBuffer.height F ζ hζ U R P H buf.τ c x) := by
  rw [Finset.sum_eq_single c]
  · simp only [KPContActualCollarBuffer.zeroExtension,Set.indicator_of_mem hx]
  · intro b _ hbc
    exact extension_other F ζ hζ U R P H D buf hbc φ x hx
  · simp
private theorem compact_core_from_plateau (η : Cutoff F ζ hζ U R P H) (B : ℝ)
    (hp : ∀ c x, x ∈ KPContActualCollarBuffer.endSet F ζ hζ U R P H B c → η.val x = 0) :
    HasCompactSupport η.val := by
  apply (compact_truncated_core F ζ hζ U R P H B).of_isClosed_subset (isClosed_tsupport η.val)
  apply closure_minimal _ ((isOpen_iUnion (all_ends_open F ζ hζ U R P H B)).isClosed_compl)
  intro x hx hn
  obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hn
  exact hx (hp c x hc)

private theorem differentialSupport_in_core (η : Cutoff F ζ hζ U R P H)
    (B : ℝ) (hp : ∀ c, ∃ r : ℝ, ∀ x ∈ KPContActualCollarBuffer.endSet F ζ hζ U R P H B c,
      η.val x = r) : differentialSupport F ζ hζ U R P H η ⊆
      (⋃ c : CuspIndex F ζ hζ U R P H, KPContActualCollarBuffer.endSet F ζ hζ U R P H B c)ᶜ := by
  apply closure_minimal _ ((isOpen_iUnion (all_ends_open F ζ hζ U R P H B)).isClosed_compl)
  rintro x ⟨a,y,rfl,hy⟩ hx
  obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hx
  obtain ⟨r,hr⟩ := hp c
  have he : (fun z => η.val (q a z)) =ᶠ[𝓝 y.val] (fun _ => r) := by
    filter_upwards [((all_ends_open F ζ hζ U R P H B c).preimage (continuous_q a)).mem_nhds hc] with z hz
    exact hr _ hz
  exact hy (differential_zero_of_germ F ζ hζ U R P H η a y r he)
private theorem norm_zero_off_differentialSupport (η : Cutoff F ζ hζ U R P H)
    (x : Base F ζ hζ U) (hx : x ∉ differentialSupport F ζ hζ U R P H η) :
    differentialNormSquared F ζ hζ U R P H η x = 0 := by
  rw [differentialSupport_eq_tsupport] at hx
  exact image_eq_zero_of_notMem_tsupport hx
private theorem error_support_core (χ₀ : Cutoff F ζ hζ U R P H)
    (χ : CuspIndex F ζ hζ U R P H → Cutoff F ζ hζ U R P H) (B : ℝ)
    (h₀ : ∀ c, ∃ r : ℝ, ∀ x ∈ KPContActualCollarBuffer.endSet F ζ hζ U R P H B c, χ₀.val x = r)
    (hχ : ∀ k c, ∃ r : ℝ, ∀ x ∈ KPContActualCollarBuffer.endSet F ζ hζ U R P H B c, (χ k).val x = r) :
    tsupport (collarError F ζ hζ U R P H χ₀ χ) ⊆
      (⋃ c : CuspIndex F ζ hζ U R P H, KPContActualCollarBuffer.endSet F ζ hζ U R P H B c)ᶜ := by
  apply closure_minimal _ ((isOpen_iUnion (all_ends_open F ζ hζ U R P H B)).isClosed_compl)
  intro x hx hhigh
  have hn₀ : x ∉ differentialSupport F ζ hζ U R P H χ₀ :=
    fun hh => differentialSupport_in_core F ζ hζ U R P H χ₀ B h₀ hh hhigh
  have hnχ : ∀ k, x ∉ differentialSupport F ζ hζ U R P H (χ k) :=
    fun k hh => differentialSupport_in_core F ζ hζ U R P H (χ k) B (hχ k) hh hhigh
  apply hx
  simp only [collarError, norm_zero_off_differentialSupport F ζ hζ U R P H χ₀ x hn₀,
    norm_zero_off_differentialSupport F ζ hζ U R P H (χ _) x (hnχ _), Finset.sum_const_zero, add_zero]

private theorem closure_end_inside (D : ℝ) (buf : KPContActualCollarBuffer.CollarBuffer F ζ hζ U R P H D)
    (c : CuspIndex F ζ hζ U R P H) (s t : ℝ) (hDs : D ≤ s) (hst : s < t) :
    closure (KPContActualCollarBuffer.endSet F ζ hζ U R P H t c) ⊆
      KPContActualCollarBuffer.endSet F ζ hζ U R P H s c := by
  let m := (s+t)/2
  let φ := fun u => Real.smoothTransition ((u-m)/(t-m))
  have hsm : s < m := by dsimp [m]; linarith
  have hmt : m < t := by dsimp [m]; linarith
  have hzero : ∀ u, u ≤ m → φ u = 0 := by
    intro u hu
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sub_nonneg.mpr hmt.le))
  apply Set.Subset.trans (closure_mono ?_) (zero_extension_support_tail F ζ hζ U R P H D buf c φ
    (buf.below_cutoff.le.trans hDs) hsm (hDs.trans hsm.le) hzero)
  intro x hx
  have hh := (height_tail F ζ hζ U R P H D buf c (buf.below_cutoff.le.trans (hDs.trans hst.le)) x).mp hx
  change KPContActualCollarBuffer.zeroExtension F ζ hζ U R P H buf.τ c φ x ≠ 0
  simp only [KPContActualCollarBuffer.zeroExtension, Set.indicator_of_mem hh.1]
  have hone : φ (KPContActualCollarBuffer.height F ζ hζ U R P H buf.τ c x) = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hmt)).mpr (by linarith [hh.2]))
  rw [hone]; exact one_ne_zero
private theorem core_in_open_lower (D : ℝ) (buf : KPContActualCollarBuffer.CollarBuffer F ζ hζ U R P H D)
    (s t : ℝ) (hDs : D ≤ s) (hst : s < t) :
    (⋃ c : CuspIndex F ζ hζ U R P H, KPContActualCollarBuffer.endSet F ζ hζ U R P H s c)ᶜ ⊆
      (⋃ c : CuspIndex F ζ hζ U R P H, closure (KPContActualCollarBuffer.endSet F ζ hζ U R P H t c))ᶜ := by
  intro x hx hh
  obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hh
  exact hx (Set.mem_iUnion.mpr ⟨c,closure_end_inside F ζ hζ U R P H D buf c s t hDs hst hc⟩)

end ConstructionHelpers

section Constant

def oneCutoff : Cutoff F ζ hζ U R P H :=
  ⟨fun _ => 1, fun a => ⟨fun _ => 1, contDiffOn_const, fun _ => rfl⟩⟩

private theorem oneCutoff_differential (a : ActualChart (U := U) (H := H)) (x : omega a) :
    cutoffDifferential (oneCutoff F ζ hζ U R P H) a x = 0 := by
  have hopen : IsOpen (omega a) := by
    exact a.domain_open.preimage (by
      apply continuous_pi
      intro k
      exact (continuous_apply _).comp
        (CotangentLogCoframe.A (KPContCotangentActualOverlap.d F)).continuous)
  have he : liftExtension a (cutoffLift (oneCutoff F ζ hζ U R P H) a) =ᶠ[𝓝 x.val]
      (fun _ => (1:ℂ)) := by
    filter_upwards [hopen.mem_nhds x.property] with y hy
    simp [liftExtension, cutoffLift, oneCutoff, hy]
  have hd := he.fderiv_eq (𝕜 := ℝ)

  ext i
  rcases i with ⟨i,k⟩
  fin_cases k <;>
    simp [cutoffDifferential, chartDifferential, HyperbolicChart.differential,
      HyperbolicChart.coordinateDerivative, CotangentLogCoframe.j, hd]

private theorem oneCutoff_norm :
    differentialNormSquared F ζ hζ U R P H (oneCutoff F ζ hζ U R P H) = 0 := by
  symm
  apply (Classical.choose_spec
    (differentialNormSquared_descends F ζ hζ U R P H (oneCutoff F ζ hζ U R P H))).2
  refine ⟨continuous_const, ?_⟩
  intro a x
  simp only [Pi.zero_apply, oneCutoff_differential, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]

private theorem oneCutoff_support :
    differentialSupport F ζ hζ U R P H (oneCutoff F ζ hζ U R P H) = ∅ := by
  rw [differentialSupport_eq_tsupport, oneCutoff_norm]
  exact tsupport_zero

def oneMultiplier : SectorMultiplier F ζ hζ U R P H (oneCutoff F ζ hζ U R P H) where
  op := ContinuousLinearMap.id ℂ _
  ae_apply := fun u => Filter.Eventually.of_forall (fun x => by
    simp only [ContinuousLinearMap.id_apply, oneCutoff, one_mul, Complex.ofReal_one])
  test_commutes := by
    intro f
    have he : scalarMultiply (oneCutoff F ζ hζ U R P H) f = f := by
      apply Subtype.ext
      funext a x
      simp [scalarMultiply, cutoffLift, oneCutoff]
    rw [he]
    rfl
  ordinary_central_invariant := fun _ _ => rfl
  genuine_unchanged := by
    intro f ε x
    simpa only [oneCutoff, Complex.ofReal_one, one_mul,
      KPContSectorCoveredQuotientVocabulary.chi_coe] using f.property ε x

theorem squareEndPartition_no_ends (T : ℝ) [IsEmpty (CuspIndex F ζ hζ U R P H)] :
    Nonempty (SquareEndPartition F ζ hζ U R P H T) := by
  have hcompact : IsCompact (Set.univ : Set (Base F ζ hζ U)) := by
    have hends : (⋃ i : Fin (H.atlas U).componentCount, ⋃ a : Fin ((H.atlas U).cuspAtlas i).cuspCount,
        KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative i) ''
          KPFiniteCuspAtlas.endSet F
            (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))
            (((H.atlas U).cuspAtlas i).representative a) (H.atlas U).threshold) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨i, hx⟩ := Set.mem_iUnion.mp hx
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
      exact isEmptyElim (⟨i,a⟩ : CuspIndex F ζ hζ U R P H)
    simpa only [hends, Set.diff_empty] using (H.atlas U).compact_core
  let η := oneCutoff F ζ hζ U R P H
  let χ : CuspIndex F ζ hζ U R P H → Cutoff F ζ hζ U R P H := fun c => isEmptyElim c
  have herror : collarError F ζ hζ U R P H η χ = 0 := by
    funext x
    simp [collarError, η, oneCutoff_norm]
  have hηcompact : HasCompactSupport η.val := by
    apply hcompact.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _)
  have hop : ‖(oneMultiplier F ζ hζ U R P H).op‖ ≤ 1 := by
    apply ((oneMultiplier F ζ hζ U R P H).op).opNorm_le_bound (by norm_num)
    intro u
    change ‖u‖ ≤ 1 * ‖u‖
    simp
  refine ⟨{ χ₀ := η
            χ := χ
            ρ := η
            A := T + 1
            B := T + 2

            T_lt_A := by linarith
            A_lt_B := by linarith
            core_range := fun x => by simp [η, oneCutoff]
            cusp_range := fun c => isEmptyElim c
            square_sum := fun x => by simp [η, oneCutoff]
            compact_core_support := hηcompact
            cusp_support_in_tail := fun c => isEmptyElim c
            cusp_zero_off_own_end := fun c => isEmptyElim c
            cusp_zero_other_ends := fun c => isEmptyElim c
            cusp_one_high := fun c => isEmptyElim c
            core_one_below := fun _ _ => rfl
            core_zero_high := fun c => isEmptyElim c
            compact_core_differential := by
              dsimp only [η]
              rw [oneCutoff_support]
              exact isCompact_empty
            compact_cusp_differential := fun c => isEmptyElim c
            error_nonnegative := fun x => by rw [herror]; exact le_rfl
            error_bounded := ⟨0, le_rfl, fun x => by rw [herror]; exact le_rfl⟩
            compact_error_support := by rw [herror]; exact HasCompactSupport.zero
            rho_range := fun x => by simp [η, oneCutoff]
            compact_rho_support := hηcompact
            rho_one_neighborhood := ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun _ _ => rfl⟩
            core_multiplier := oneMultiplier F ζ hζ U R P H
            cusp_multiplier := fun c => isEmptyElim c
            rho_multiplier := oneMultiplier F ζ hζ U R P H
            core_multiplier_contraction := hop
            cusp_multiplier_contraction := fun c => isEmptyElim c
            rho_multiplier_contraction := hop
            no_ends := fun _ => ⟨hcompact, fun _ => rfl, fun _ => rfl⟩ }⟩
end Constant

section RadialConstruction
 def radialCutoff (D : ℝ) (buf : KPContActualCollarBuffer.CollarBuffer F ζ hζ U R P H D)
    (c : CuspIndex F ζ hζ U R P H) (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hz : ∀ t, t ≤ D → φ t = 0) : Cutoff F ζ hζ U R P H :=
  Classical.choose (KPContActualRadialCutoff.exists_smooth_zero_extension F ζ hζ U R P H D buf c φ hφ hz)
private theorem radialCutoff_val (D : ℝ) (buf : KPContActualCollarBuffer.CollarBuffer F ζ hζ U R P H D)
    (c : CuspIndex F ζ hζ U R P H) (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hz : ∀ t, t ≤ D → φ t = 0) :
    (radialCutoff F ζ hζ U R P H D buf c φ hφ hz).val =
      KPContActualCollarBuffer.zeroExtension F ζ hζ U R P H buf.τ c φ :=
  (Classical.choose_spec (KPContActualRadialCutoff.exists_smooth_zero_extension F ζ hζ U R P H D buf c φ hφ hz)).1
 def complementRadial (D : ℝ) (buf : KPContActualCollarBuffer.CollarBuffer F ζ hζ U R P H D)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hz : ∀ t, t ≤ D → φ t = 0) : Cutoff F ζ hζ U R P H :=
  subCutoff F ζ hζ U R P H (oneCutoff F ζ hζ U R P H)
    (sumCutoff F ζ hζ U R P H Finset.univ (fun c => radialCutoff F ζ hζ U R P H D buf c φ hφ hz))
private theorem complementRadial_val (D : ℝ) (buf : KPContActualCollarBuffer.CollarBuffer F ζ hζ U R P H D)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hz : ∀ t, t ≤ D → φ t = 0) (x : Base F ζ hζ U) :
    (complementRadial F ζ hζ U R P H D buf φ hφ hz).val x =
      1 - ∑ c, KPContActualCollarBuffer.zeroExtension F ζ hζ U R P H buf.τ c φ x := by
  simp only [complementRadial,subCutoff,oneCutoff,sumCutoff,Pi.sub_apply,radialCutoff_val]
private theorem complementRadial_on_end (D : ℝ) (buf : KPContActualCollarBuffer.CollarBuffer F ζ hζ U R P H D)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hz : ∀ t, t ≤ D → φ t = 0)
    (c : CuspIndex F ζ hζ U R P H) (x : Base F ζ hζ U)
    (hx : x ∈ KPContActualCollarBuffer.endSet F ζ hζ U R P H buf.τ c) :
    (complementRadial F ζ hζ U R P H D buf φ hφ hz).val x =
      1 - φ (KPContActualCollarBuffer.height F ζ hζ U R P H buf.τ c x) := by
  rw [complementRadial_val, extension_sum_at F ζ hζ U R P H D buf φ c x hx]
private theorem complementRadial_one_off (D : ℝ) (buf : KPContActualCollarBuffer.CollarBuffer F ζ hζ U R P H D)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hz : ∀ t, t ≤ D → φ t = 0)
    (s : ℝ) (hs : D ≤ s) (hzs : ∀ t, t ≤ s → φ t = 0) (x : Base F ζ hζ U)
    (hx : ∀ c, x ∉ KPContActualCollarBuffer.endSet F ζ hζ U R P H s c) :
    (complementRadial F ζ hζ U R P H D buf φ hφ hz).val x = 1 := by
  rw [complementRadial_val]
  have he : ∀ c, KPContActualCollarBuffer.zeroExtension F ζ hζ U R P H buf.τ c φ x = 0 :=
    fun c => zero_extension_off F ζ hζ U R P H D buf c φ (buf.below_cutoff.le.trans hs) hzs x (hx c)
  simp only [he,Finset.sum_const_zero,sub_zero]
private theorem complementRadial_range (D : ℝ) (buf : KPContActualCollarBuffer.CollarBuffer F ζ hζ U R P H D)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hz : ∀ t, t ≤ D → φ t = 0)
    (hr : ∀ t, 0 ≤ φ t ∧ φ t ≤ 1) (x : Base F ζ hζ U) :
    0 ≤ (complementRadial F ζ hζ U R P H D buf φ hφ hz).val x ∧
      (complementRadial F ζ hζ U R P H D buf φ hφ hz).val x ≤ 1 := by
  by_cases he : ∃ c, x ∈ KPContActualCollarBuffer.endSet F ζ hζ U R P H buf.τ c
  · obtain ⟨c,hc⟩ := he
    rw [complementRadial_on_end F ζ hζ U R P H D buf φ hφ hz c x hc]
    have := hr (KPContActualCollarBuffer.height F ζ hζ U R P H buf.τ c x)
    constructor <;> linarith
  · have hx : ∀ c, x ∉ KPContActualCollarBuffer.endSet F ζ hζ U R P H D c := by
      intro c hc; exact he ⟨c, ends_antitone F ζ hζ U R P H buf.below_cutoff.le c hc⟩
    rw [complementRadial_one_off F ζ hζ U R P H D buf φ hφ hz D le_rfl hz x hx]
    exact ⟨zero_le_one,le_rfl⟩

private theorem complementRadial_high (D : ℝ) (buf : KPContActualCollarBuffer.CollarBuffer F ζ hζ U R P H D)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hz : ∀ t, t ≤ D → φ t = 0)
    (B : ℝ) (hDB : D ≤ B) (hone : ∀ t, B ≤ t → φ t = 1)
    (c : CuspIndex F ζ hζ U R P H) (x : Base F ζ hζ U)
    (hx : x ∈ KPContActualCollarBuffer.endSet F ζ hζ U R P H B c) :
    (complementRadial F ζ hζ U R P H D buf φ hφ hz).val x = 0 := by
  have hh := (height_tail F ζ hζ U R P H D buf c (buf.below_cutoff.le.trans hDB) x).mp hx
  rw [complementRadial_on_end F ζ hζ U R P H D buf φ hφ hz c x hh.1, hone _ hh.2.le, sub_self]
private theorem radial_range (D : ℝ) (buf : KPContActualCollarBuffer.CollarBuffer F ζ hζ U R P H D)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hz : ∀ t, t ≤ D → φ t = 0)
    (hr : ∀ t, 0 ≤ φ t ∧ φ t ≤ 1)
    (c : CuspIndex F ζ hζ U R P H) (x : Base F ζ hζ U) :
    0 ≤ (radialCutoff F ζ hζ U R P H D buf c φ hφ hz).val x ∧
      (radialCutoff F ζ hζ U R P H D buf c φ hφ hz).val x ≤ 1 := by
  rw [radialCutoff_val]
  by_cases he : x ∈ KPContActualCollarBuffer.endSet F ζ hζ U R P H buf.τ c
  · simpa only [KPContActualCollarBuffer.zeroExtension, Set.indicator_of_mem he] using hr (KPContActualCollarBuffer.height F ζ hζ U R P H buf.τ c x)
  · simp [KPContActualCollarBuffer.zeroExtension,he]
private theorem radial_plateau (D : ℝ) (buf : KPContActualCollarBuffer.CollarBuffer F ζ hζ U R P H D)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hz : ∀ t, t ≤ D → φ t = 0)
    (B : ℝ) (hDB : D ≤ B) (hone : ∀ t, B ≤ t → φ t = 1)
    (c : CuspIndex F ζ hζ U R P H) :
    ∀ c', ∃ r : ℝ, ∀ x ∈ KPContActualCollarBuffer.endSet F ζ hζ U R P H B c',
      (radialCutoff F ζ hζ U R P H D buf c φ hφ hz).val x = r := by
  intro c'
  by_cases hc : c = c'
  · subst c'
    refine ⟨1,fun x hx => ?_⟩
    rw [radialCutoff_val]
    have hh := (height_tail F ζ hζ U R P H D buf c (buf.below_cutoff.le.trans hDB) x).mp hx
    simp only [KPContActualCollarBuffer.zeroExtension, Set.indicator_of_mem hh.1]
    exact hone _ hh.2.le
  · refine ⟨0,fun x hx => ?_⟩
    rw [radialCutoff_val]
    exact extension_other F ζ hζ U R P H D buf hc φ x
      (ends_antitone F ζ hζ U R P H (buf.below_cutoff.le.trans hDB) c' hx)

private theorem sin_profile_smooth (A B : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun t => Real.sin (angle A B t)) :=
  Real.contDiff_sin.comp (angle_smooth A B)
private theorem cos_complement_smooth (A B : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun t => 1 - Real.cos (angle A B t)) :=
  contDiff_const.sub (Real.contDiff_cos.comp (angle_smooth A B))
private theorem transition_smooth (A B : ℝ) : ContDiff ℝ (⊤ : ℕ∞)
    (fun t => Real.smoothTransition ((t-A)/(B-A))) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
private theorem cos_complement_zero {A B : ℝ} (hAB : A < B) : ∀ t, t ≤ A → 1 - Real.cos (angle A B t) = 0 := by
  intro t ht; rw [angle_zero hAB ht,Real.cos_zero,sub_self]
private theorem sin_profile_zero {A B : ℝ} (hAB : A < B) : ∀ t, t ≤ A → Real.sin (angle A B t) = 0 := by
  intro t ht; rw [angle_zero hAB ht,Real.sin_zero]
private theorem cos_complement_one {A B : ℝ} (hAB : A < B) : ∀ t, B ≤ t → 1 - Real.cos (angle A B t) = 1 := by
  intro t ht; rw [angle_one hAB ht,Real.cos_pi_div_two,sub_zero]
private theorem sin_profile_one {A B : ℝ} (hAB : A < B) : ∀ t, B ≤ t → Real.sin (angle A B t) = 1 := by
  intro t ht; rw [angle_one hAB ht,Real.sin_pi_div_two]
private theorem cos_complement_range (A B : ℝ) : ∀ t, 0 ≤ 1 - Real.cos (angle A B t) ∧ 1 - Real.cos (angle A B t) ≤ 1 := by
  intro t; have := cos_range A B t; constructor <;> linarith
private theorem cutoff_core_support (η : Cutoff F ζ hζ U R P H) (B : ℝ)
    (hp : ∀ c x, x ∈ KPContActualCollarBuffer.endSet F ζ hζ U R P H B c → η.val x = 0) :
    tsupport η.val ⊆ (⋃ c : CuspIndex F ζ hζ U R P H, KPContActualCollarBuffer.endSet F ζ hζ U R P H B c)ᶜ := by
  apply closure_minimal _ ((isOpen_iUnion (all_ends_open F ζ hζ U R P H B)).isClosed_compl)
  intro x hx hn
  obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hn
  exact hx (hp c x hc)
private theorem radial_at_coordinate (D : ℝ) (buf : KPContActualCollarBuffer.CollarBuffer F ζ hζ U R P H D)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hz : ∀ t, t ≤ D → φ t = 0)
    (c : CuspIndex F ζ hζ U R P H) (z : KPCuspCharts.Coordinates F) (hzheight : buf.τ < z.2) :
    (radialCutoff F ζ hζ U R P H D buf c φ hφ hz).val
      (KPContActualCollarBuffer.chartLift F ζ hζ U R P H c z) = φ z.2 := by
  rw [radialCutoff_val]
  have he : KPContActualCollarBuffer.chartLift F ζ hζ U R P H c z ∈
      KPContActualCollarBuffer.endSet F ζ hζ U R P H buf.τ c := by
    rw [← buf.lift_range c]; exact ⟨z,hzheight,rfl⟩
  simp only [KPContActualCollarBuffer.zeroExtension, Set.indicator_of_mem he,
    buf.height_coordinates c z hzheight]

private theorem square_sum_radial (D : ℝ) (buf : KPContActualCollarBuffer.CollarBuffer F ζ hζ U R P H D)
    (A B : ℝ) (hAB : A < B) (hDA : D ≤ A) (x : Base F ζ hζ U) :
    (complementRadial F ζ hζ U R P H D buf (fun t => 1 - Real.cos (angle A B t))
      (cos_complement_smooth A B) (fun t ht => cos_complement_zero hAB t (ht.trans hDA))).val x ^ 2 +
    ∑ c, (radialCutoff F ζ hζ U R P H D buf c (fun t => Real.sin (angle A B t))
      (sin_profile_smooth A B) (fun t ht => sin_profile_zero hAB t (ht.trans hDA))).val x ^ 2 = 1 := by
  by_cases he : ∃ c, x ∈ KPContActualCollarBuffer.endSet F ζ hζ U R P H buf.τ c
  · obtain ⟨c,hc⟩ := he
    rw [complementRadial_on_end F ζ hζ U R P H D buf _ _ _ c x hc]
    have heq : ∑ k, (radialCutoff F ζ hζ U R P H D buf k (fun t => Real.sin (angle A B t))
        (sin_profile_smooth A B) (fun t ht => sin_profile_zero hAB t (ht.trans hDA))).val x ^ 2 =
        Real.sin (angle A B (KPContActualCollarBuffer.height F ζ hζ U R P H buf.τ c x)) ^ 2 := by
      rw [Finset.sum_eq_single c]
      · rw [radialCutoff_val]
        simp only [KPContActualCollarBuffer.zeroExtension,Set.indicator_of_mem hc]
      · intro k _ hkc
        rw [radialCutoff_val,extension_other F ζ hζ U R P H D buf hkc _ x hc]
        norm_num
      · simp
    rw [heq]
    have hid := Real.sin_sq_add_cos_sq (angle A B (KPContActualCollarBuffer.height F ζ hζ U R P H buf.τ c x))
    nlinarith
  · have hn : ∀ c, x ∉ KPContActualCollarBuffer.endSet F ζ hζ U R P H buf.τ c := fun c hc => he ⟨c,hc⟩
    rw [complementRadial_val]
    simp only [radialCutoff_val, KPContActualCollarBuffer.zeroExtension,Set.indicator_of_notMem (hn _)]
    norm_num

set_option maxHeartbeats 800000 in
private theorem construct_with_buffer (T : ℝ)
    (buf : KPContActualCollarBuffer.CollarBuffer F ζ hζ U R P H T) :
    Nonempty (SquareEndPartition F ζ hζ U R P H T) := by
  classical
  let A := T+1
  let B := T+2
  have hTA : T < A := by dsimp [A]; linarith
  have hAB : A < B := by dsimp [A,B]; linarith
  have hTB : T ≤ B := hTA.le.trans hAB.le
  let φ := fun t => Real.sin (angle A B t)
  let ψ := fun t => 1 - Real.cos (angle A B t)
  have hφ := sin_profile_smooth A B
  have hψ := cos_complement_smooth A B
  have hzφ : ∀ t, t ≤ T → φ t = 0 := fun t ht => sin_profile_zero hAB t (ht.trans hTA.le)
  have hzψ : ∀ t, t ≤ T → ψ t = 0 := fun t ht => cos_complement_zero hAB t (ht.trans hTA.le)
  let χ := fun c => radialCutoff F ζ hζ U R P H T buf c φ hφ hzφ
  let χ₀ := complementRadial F ζ hζ U R P H T buf ψ hψ hzψ
  have hcoreRange := complementRadial_range F ζ hζ U R P H T buf ψ hψ hzψ (cos_complement_range A B)
  have hcuspRange := radial_range F ζ hζ U R P H T buf φ hφ hzφ (sin_range A B)
  have hcoreHigh : ∀ c x, x ∈ KPContActualCollarBuffer.endSet F ζ hζ U R P H B c → χ₀.val x = 0 :=
    complementRadial_high F ζ hζ U R P H T buf ψ hψ hzψ B hTB (cos_complement_one hAB)
  have hcorePlat : ∀ c, ∃ r : ℝ, ∀ x ∈ KPContActualCollarBuffer.endSet F ζ hζ U R P H B c, χ₀.val x = r :=
    fun c => ⟨0,hcoreHigh c⟩
  have hcuspPlat := radial_plateau F ζ hζ U R P H T buf φ hφ hzφ B hTB (sin_profile_one hAB)
  have hd₀ := compact_differential_of_end_plateaus F ζ hζ U R P H χ₀ B hcorePlat
  have hdχ := fun c => compact_differential_of_end_plateaus F ζ hζ U R P H (χ c) B (hcuspPlat c)
  obtain ⟨herr,C,hC,hbound⟩ := collarError_compact_bounded F ζ hζ U R P H χ₀ χ hd₀ hdχ
  let L := B+1
  let M := L+1
  have hBL : B < L := by dsimp [L]; linarith
  have hLM : L < M := by dsimp [M]; linarith
  have hTL : T ≤ L := hTB.trans hBL.le
  let θ := fun t => Real.smoothTransition ((t-L)/(M-L))
  have hθ := transition_smooth L M
  have hzθL : ∀ t, t ≤ L → θ t = 0 := by
    intro t ht
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hLM.le))
  have hzθ : ∀ t, t ≤ T → θ t = 0 := fun t ht => hzθL t (ht.trans hTL)
  have honeθ : ∀ t, M ≤ t → θ t = 1 := by
    intro t ht
    exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hLM)).mpr (by linarith))
  let ρ := complementRadial F ζ hζ U R P H T buf θ hθ hzθ
  have hρRange := complementRadial_range F ζ hζ U R P H T buf θ hθ hzθ
    (fun t => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩)
  have hρHigh := complementRadial_high F ζ hζ U R P H T buf θ hθ hzθ M (hTL.trans hLM.le) honeθ
  obtain ⟨m₀⟩ := KPContActualSectorMultiplier.boundedSectorMultiplier F ζ hζ U R P H χ₀ 1 zero_le_one
    (fun x => by rw [abs_of_nonneg (hcoreRange x).1]; exact (hcoreRange x).2)
  have hmχ := fun c => KPContActualSectorMultiplier.boundedSectorMultiplier F ζ hζ U R P H (χ c) 1 zero_le_one
    (fun x => by rw [abs_of_nonneg (hcuspRange c x).1]; exact (hcuspRange c x).2)
  let mχ := fun c => Classical.choice (hmχ c)
  obtain ⟨mρ⟩ := KPContActualSectorMultiplier.boundedSectorMultiplier F ζ hζ U R P H ρ 1 zero_le_one
    (fun x => by rw [abs_of_nonneg (hρRange x).1]; exact (hρRange x).2)
  refine ⟨{ χ₀ := χ₀, χ := χ, ρ := ρ, A := A, B := B,
            T_lt_A := hTA, A_lt_B := hAB, core_range := hcoreRange, cusp_range := hcuspRange,
            square_sum := square_sum_radial F ζ hζ U R P H T buf A B hAB hTA.le,
            compact_core_support := compact_core_from_plateau F ζ hζ U R P H χ₀ B hcoreHigh,
            cusp_support_in_tail := ?_, cusp_zero_off_own_end := ?_, cusp_zero_other_ends := ?_,
            cusp_one_high := ?_, core_one_below := ?_, core_zero_high := ?_,
            compact_core_differential := hd₀, compact_cusp_differential := hdχ,
            error_nonnegative := (collarError_continuous_nonnegative F ζ hζ U R P H χ₀ χ).2,
            error_bounded := ⟨C,hC,hbound⟩, compact_error_support := herr,
            rho_range := hρRange, compact_rho_support := compact_core_from_plateau F ζ hζ U R P H ρ M hρHigh,
            rho_one_neighborhood := ?_, core_multiplier := m₀, cusp_multiplier := mχ, rho_multiplier := mρ,
            core_multiplier_contraction := multiplier_contraction F ζ hζ U R P H χ₀
              (fun x => by rw [abs_of_nonneg (hcoreRange x).1]; exact (hcoreRange x).2) m₀,
            cusp_multiplier_contraction := fun c => multiplier_contraction F ζ hζ U R P H (χ c)
              (fun x => by rw [abs_of_nonneg (hcuspRange c x).1]; exact (hcuspRange c x).2) (mχ c),
            rho_multiplier_contraction := multiplier_contraction F ζ hζ U R P H ρ
              (fun x => by rw [abs_of_nonneg (hρRange x).1]; exact (hρRange x).2) mρ,
            no_ends := ?_ }⟩
  · intro c
    rw [radialCutoff_val]
    exact zero_extension_support_tail F ζ hζ U R P H T buf c φ buf.below_cutoff.le hTA hTA.le (sin_profile_zero hAB)
  · intro c x hx
    rw [radialCutoff_val]
    exact zero_extension_off F ζ hζ U R P H T buf c φ (buf.below_cutoff.le.trans hTA.le) (sin_profile_zero hAB) x hx
  · intro c c' hcc x hx
    rw [radialCutoff_val]
    exact extension_other F ζ hζ U R P H T buf hcc φ x
      (ends_antitone F ζ hζ U R P H buf.below_cutoff.le c' hx)
  · intro c z hz
    rw [radial_at_coordinate F ζ hζ U R P H T buf φ hφ hzφ c z
      (lt_of_lt_of_le (buf.below_cutoff.trans_le hTB) hz)]
    exact sin_profile_one hAB z.2 hz
  · intro x hx
    exact complementRadial_one_off F ζ hζ U R P H T buf ψ hψ hzψ A hTA.le (cos_complement_zero hAB) x hx
  · intro c z hz
    have hτz : buf.τ < z.2 := lt_of_lt_of_le (buf.below_cutoff.trans_le hTB) hz
    rw [complementRadial_on_end F ζ hζ U R P H T buf ψ hψ hzψ c _
      (by rw [← buf.lift_range c]; exact ⟨z,hτz,rfl⟩), buf.height_coordinates c z hτz]
    change 1 - (1 - Real.cos (angle A B z.2)) = 0
    rw [cos_complement_one hAB z.2 hz,sub_self]
  · let V := (⋃ c : CuspIndex F ζ hζ U R P H,
      closure (KPContActualCollarBuffer.endSet F ζ hζ U R P H L c))ᶜ
    refine ⟨V, (isClosed_iUnion_of_finite (fun c => isClosed_closure)).isOpen_compl, ?_, ?_⟩
    · apply Set.Subset.trans _ (core_in_open_lower F ζ hζ U R P H T buf B L hTB hBL)
      exact Set.union_subset
        (cutoff_core_support F ζ hζ U R P H χ₀ B hcoreHigh)
        (error_support_core F ζ hζ U R P H χ₀ χ B hcorePlat hcuspPlat)
    · intro x hx
      apply complementRadial_one_off F ζ hζ U R P H T buf θ hθ hzθ L hTL hzθL x
      intro c hc
      exact hx (Set.mem_iUnion.mpr ⟨c,subset_closure hc⟩)
  · intro hemp
    letI := hemp
    have hcore : ∀ x, χ₀.val x = 1 := by
      intro x
      rw [complementRadial_val]
      simp
    have hρ : ∀ x, ρ.val x = 1 := by
      intro x
      rw [complementRadial_val]
      simp
    have hc := (H.atlas U).compact_core
    have he : (⋃ i : Fin (H.atlas U).componentCount,
        ⋃ a : Fin ((H.atlas U).cuspAtlas i).cuspCount,
        KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative i) ''
        KPFiniteCuspAtlas.endSet F (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))
          (((H.atlas U).cuspAtlas i).representative a) (H.atlas U).threshold) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hi
      exact isEmptyElim (⟨i,a⟩ : CuspIndex F ζ hζ U R P H)
    rw [he,Set.diff_empty] at hc
    exact ⟨hc,hcore,hρ⟩

end RadialConstruction

end DedekindZetaZeroFree.KPContActualSquareEndPartition

namespace DedekindZetaZeroFree

theorem kp_cont_actual_square_end_partition
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (T : ℝ) (hT : KPContActualSquareEndPartition.AboveEndStarts F ζ hζ U R P H T) :
    Nonempty (KPContActualSquareEndPartition.SquareEndPartition F ζ hζ U R P H T) := by
  classical
  by_cases he : IsEmpty (KPContActualSquareEndPartition.CuspIndex F ζ hζ U R P H)
  · letI := he
    exact KPContActualSquareEndPartition.squareEndPartition_no_ends F ζ hζ U R P H T
  · have hc : Nonempty (KPContActualSquareEndPartition.CuspIndex F ζ hζ U R P H) :=
      not_isEmpty_iff.mp he
    obtain ⟨c⟩ := hc
    have hthreshold : (H.atlas U).threshold < T := by
      rw [← (H.atlas U).common_threshold c.1]
      exact hT c
    obtain ⟨buf⟩ := kp_cont_actual_collar_buffer F ζ hζ U R P H realization T hthreshold
    exact KPContActualSquareEndPartition.construct_with_buffer F ζ hζ U R P H T buf

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.CuspSections.MeanZeroProjection
section







noncomputable section
open scoped Classical NumberField Topology BigOperators ENNReal
open NumberField MeasureTheory

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualMeanZeroSection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable (a : KPContFlatCuspIncomingEvaluation.Cusps F ζ hζ C R P H U)
def actualEnd : KPMeanZeroWeightedEnergy.End F ζ hζ H.totallyComplex
 (KPContFlatCuspIncomingEvaluation.atlasLevel F ζ hζ C R P H U) where
 atlas := KPContFlatCuspIncomingEvaluation.atlas F ζ hζ C R P H U
 component := a.1
 cusp := a.2

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable (hι : Function.Injective ι) (f : ℂ → S)
variable (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
theorem parameterScalar_zero_coordinates (s:ℂ) (p:KPCuspCharts.Coordinates F) :
 KPContActualChamberMeanZeroAdapter.parameterScalar F ζ hζ C R P H U a ι f 0 s
   (KPCuspCharts.toArch F p) =
 KPContActualChamberMeanZeroAdapter.meanZeroJetSheet F ζ hζ C R P H U a ι f 0 s p.2 p.1.1 p.1.2 1 := by
 simp only [KPContActualChamberMeanZeroAdapter.parameterScalar,iteratedDerivWithin_zero,
   KPContActualChamberMeanZeroAdapter.meanZero]
 change KPContActualChamberMeanZeroAdapter.meanZeroJetSheet F ζ hζ C R P H U a ι f 0 s
   (((KPCuspCharts.toArchHomeomorph F (KPContFlatCuspIncomingEvaluation.geometry F ζ hζ C R P H U a).positive_dimension).symm
     ((KPCuspCharts.toArchHomeomorph F (KPContFlatCuspIncomingEvaluation.geometry F ζ hζ C R P H U a).positive_dimension) p)).2)
   (((KPCuspCharts.toArchHomeomorph F (KPContFlatCuspIncomingEvaluation.geometry F ζ hζ C R P H U a).positive_dimension).symm
     ((KPCuspCharts.toArchHomeomorph F (KPContFlatCuspIncomingEvaluation.geometry F ζ hζ C R P H U a).positive_dimension) p)).1.1)
   (((KPCuspCharts.toArchHomeomorph F (KPContFlatCuspIncomingEvaluation.geometry F ζ hζ C R P H U a).positive_dimension).symm
     ((KPCuspCharts.toArchHomeomorph F (KPContFlatCuspIncomingEvaluation.geometry F ζ hζ C R P H U a).positive_dimension) p)).1.2) 1 = _
 rw [Homeomorph.symm_apply_apply]

open KPContFlatCuspIncomingEvaluation
private theorem inv_fix {a c:ℂ} (ha:a≠0) (h:a*c=c) : a⁻¹*c=c := by
 calc a⁻¹*c = a⁻¹*(a*c) := congrArg (a⁻¹ * ·) h.symm
      _ = c := by rw [← mul_assoc,inv_mul_cancel₀ ha,one_mul]
private theorem average_fix {I:Type*} [Fintype I] [Nonempty I] (w:I→ℂ) (c:ℂ)
 (hw:∀i,w i*c=c) : ((Fintype.card I:ℂ)⁻¹*∑i,w i)*c=c := by
 rw [mul_assoc,Finset.sum_mul]
 simp_rw [hw]
 simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
 rw [← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),one_mul]
theorem projectedScalar_reconstruct (c:ℂ)
 (hdeck : ∀l:(parabolic F ζ hζ C R P H U a).L,
  (KPCuspGenuineMonodromy.chi F ζ hζ (rho F ζ hζ C R P H U a
    ((parabolic F ζ hζ C R P H U a).inclusion (Multiplicative.ofAdd l))) : ℂ)*c=c)
 (hcentral : ∀η:KPContSectorPhaseComponentCharts.centralLevel F ζ hζ (atlasLevel F ζ hζ C R P H U),
  (KPCuspGenuineMonodromy.chi F ζ hζ η.val : ℂ)*c=c) :
 projectedScalar F ζ hζ C R P H U a (fun ε => (KPCuspGenuineMonodromy.chi F ζ hζ ε:ℂ)*c)=c := by
 letI := Fintype.ofFinite (rootsOfUnity 3 F)
 letI := (monodromy F ζ hζ C R P H U a).finite_deck
 letI := Fintype.ofFinite (TranslationDeck F ζ hζ C R P H U a)
 letI := Fintype.ofFinite (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ (atlasLevel F ζ hζ C R P H U))
 have hs : ((Fintype.card (rootsOfUnity 3 F):ℂ)⁻¹ * ∑ε:rootsOfUnity 3 F,
   (KPCuspGenuineMonodromy.chi F ζ hζ ε:ℂ)⁻¹*((KPCuspGenuineMonodromy.chi F ζ hζ ε:ℂ)*c)) = c := by
   simp only [←mul_assoc,inv_mul_cancel₀ (Units.ne_zero _),one_mul]
   simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
   rw [←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),one_mul]
 unfold projectedScalar
 rw [hs,mul_assoc]
 rw [average_fix _ c (fun η => inv_fix (Units.ne_zero _) (hcentral η))]
 apply average_fix
 intro q
 unfold deckCoefficient
 apply inv_fix (Units.ne_zero _)
 exact hdeck (Quotient.out q)

variable (s:ℂ) (hs:s∈KPContActualChamberNormalSeries.V)
variable (t:ℝ) (b:KPCuspCharts.Shape F)
include hι hf hs in
theorem actualCuspSheet_sheet_identity (x:KPCuspCharts.Horizontal F) (ε:rootsOfUnity 3 F) :
 KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t x b ε =
 (KPCuspGenuineMonodromy.chi F ζ hζ ε:ℂ)*
 KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t x b 1 := by
 have hce : cuspGroup F ζ hζ C R P H U a t x b ε =
   KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * cuspGroup F ζ hζ C R P H U a t x b 1 := by
   unfold cuspGroup localGroup finiteRepresentative
   simp only [map_one,one_mul]
   have hcomm (g:KPGlobalTorusFunctionData.G F ζ hζ) : g * KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε =
      KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * g :=
     Subgroup.mem_center_iff.mp (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨ε,rfl⟩) g
   change _ * (_ * (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * _ * _)) = _
   simp only [←mul_assoc]
   rw [hcomm]
   simp only [mul_assoc]
   rfl
 simp only [KPContActualChamberCasimirJets.cuspSheet,KPContActualChamberCasimirJets.jet,iteratedDerivWithin_zero,hce]
 exact (KPContActualChamberNormalSeries.covariance F ζ hζ U ι f hι hf s hs).2.1 ε _
include hι hf hs in
theorem actualCuspSheet_rawMean_deck_fixed (l:(parabolic F ζ hζ C R P H U a).L) :
 (KPCuspGenuineMonodromy.chi F ζ hζ (rho F ζ hζ C R P H U a
    ((parabolic F ζ hζ C R P H U a).inclusion (Multiplicative.ofAdd l))) : ℂ)*
 (∫z:KernelTorus F ζ hζ C R P H U a,
   KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t (Quotient.out z) b 1
   ∂KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a) =
 (∫z:KernelTorus F ζ hζ C R P H U a,
   KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t (Quotient.out z) b 1
   ∂KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a) := by
 letI := KPContActualChamberOutgoingAdapter.kernelTorus_borelSpace F ζ hζ C R P H U a
 letI := KPContinuation.ChamberOutgoingSource.actual_fiberMeasure_isAddHaarMeasure F ζ hζ C R P H U a
 let φ : KernelTorus F ζ hζ C R P H U a → ℂ := fun z =>
   KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t (Quotient.out z) b 1
 have hm (z:KernelTorus F ζ hζ C R P H U a) : φ (z + QuotientAddGroup.mk (KPCuspCharts.embedding F l.val)) =
   (KPCuspGenuineMonodromy.chi F ζ hζ (rho F ζ hζ C R P H U a
    ((parabolic F ζ hζ C R P H U a).inclusion (Multiplicative.ofAdd l))) : ℂ)*φ z := by
   dsimp only [φ]
   change KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t
     (Quotient.out (z + QuotientAddGroup.mk (KPCuspCharts.embedding F l.val))) b 1 =
     (KPCuspGenuineMonodromy.chi F ζ hζ (rho F ζ hζ C R P H U a
       ((parabolic F ζ hζ C R P H U a).inclusion (Multiplicative.ofAdd l))) : ℂ)*
       KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t (Quotient.out z) b 1
   rw [← KPContinuation.ChamberModerateGrowth.actualCuspSheet_translation F ζ hζ C R P H U ι hι f hf a s hs l]
   apply KPContinuation.ChamberModerateGrowth.actualCuspSheet_kernel_representative F ζ hζ C R P H U ι hι f hf a s hs
   calc
     _ = z + QuotientAddGroup.mk (KPCuspCharts.embedding F l.val) := Quotient.out_eq _
     _ = QuotientAddGroup.mk (Quotient.out z + KPCuspCharts.embedding F l.val) := by
       rw [QuotientAddGroup.mk_add]
       congr 1
       exact (Quotient.out_eq z).symm
 rw [← integral_const_mul]
 change (∫z, _ * φ z ∂_) = ∫z,φ z ∂_
 simp_rw [←hm]
 exact integral_add_right_eq_self _ _
include hι hf hs in
theorem actualCuspSheet_central_fixed (η:KPContSectorPhaseComponentCharts.centralLevel F ζ hζ (atlasLevel F ζ hζ C R P H U))
 (x:KPCuspCharts.Horizontal F) :
 (KPCuspGenuineMonodromy.chi F ζ hζ η.val:ℂ)*
 KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t x b 1 =
 KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t x b 1 := by
 let c := KPCuspGenuineMonodromy.central F ζ hζ η.val
 have hc : c ∈ (atlasLevel F ζ hζ C R P H U).toOpenSubgroup := η.property
 have hu : c.val ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U := by
   rw [EisensteinSmoothGerms.ScalarSource.level_matching F ζ hζ U]
   exact ⟨c,hc,rfl⟩
 let g := cuspGroup F ζ hζ C R P H U a t x b 1
 have hcomm : g * KPSmoothLocalQuotientCharts.centreMap F ζ hζ η.val =
    KPSmoothLocalQuotientCharts.centreMap F ζ hζ η.val * g :=
   Subgroup.mem_center_iff.mp (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨η.val,rfl⟩) g
 change _ * KPContActualChamberNormalSeries.E F ζ hζ U ι f s g =
   KPContActualChamberNormalSeries.E F ζ hζ U ι f s g
 calc
   _ = KPContActualChamberNormalSeries.E F ζ hζ U ι f s
     (KPSmoothLocalQuotientCharts.centreMap F ζ hζ η.val * g) :=
     ((KPContActualChamberNormalSeries.covariance F ζ hζ U ι f hι hf s hs).2.1 η.val g).symm
   _ = KPContActualChamberNormalSeries.E F ζ hζ U ι f s
     (g * KPSmoothLocalQuotientCharts.centreMap F ζ hζ η.val) := congrArg _ hcomm.symm
   _ = _ := (KPContActualChamberNormalSeries.covariance F ζ hζ U ι f hι hf s hs).2.2.1 g ⟨c.val,hu⟩

include hι hf hs in

theorem actualCuspSheet_rawMean_central_fixed
    (η : KPContSectorPhaseComponentCharts.centralLevel F ζ hζ (atlasLevel F ζ hζ C R P H U)) :
    (KPCuspGenuineMonodromy.chi F ζ hζ η.val : ℂ) *
      (∫ z : KernelTorus F ζ hζ C R P H U a,
        KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t (Quotient.out z) b 1
        ∂KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a) =
      ∫ z : KernelTorus F ζ hζ C R P H U a,
        KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t (Quotient.out z) b 1
        ∂KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  exact actualCuspSheet_central_fixed F ζ hζ C R P H U a ι hι f hf s hs t b η (Quotient.out z)

include hι hf hs in

theorem actualCuspSheet_projection_eq_rawMean :
    (KPContActualChamberCasimirJets.cuspProjection F ζ hζ C R P H U ι f a
      (KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a) 0 s t b).val 0 =
    ∫ z : KernelTorus F ζ hζ C R P H U a,
      KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t (Quotient.out z) b 1
      ∂KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a := by
  unfold KPContActualChamberCasimirJets.cuspProjection
  rw [zeroProjection_formula]
  have he (ε : rootsOfUnity 3 F) :
      (∫ z : KernelTorus F ζ hζ C R P H U a,
        KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t (Quotient.out z) b ε
        ∂KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a) =
      (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
      (∫ z : KernelTorus F ζ hζ C R P H U a,
        KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t (Quotient.out z) b 1
        ∂KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a) := by
    calc
      _ = ∫ z : KernelTorus F ζ hζ C R P H U a,
          (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
            KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t (Quotient.out z) b 1
            ∂KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a := by
        apply integral_congr_ae
        filter_upwards [] with z
        exact actualCuspSheet_sheet_identity F ζ hζ C R P H U a ι hι f hf s hs t b (Quotient.out z) ε
      _ = _ := integral_const_mul _ _
  rw [funext he]
  exact projectedScalar_reconstruct F ζ hζ C R P H U a _
    (actualCuspSheet_rawMean_deck_fixed F ζ hζ C R P H U a ι hι f hf s hs t b)
    (actualCuspSheet_rawMean_central_fixed F ζ hζ C R P H U a ι hι f hf s hs t b)

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualMeanZeroSection

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.CuspSections.MeanMonodromy
section






section
noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualMeanZeroSection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable (cusp : KPContFlatCuspIncomingEvaluation.Cusps F ζ hζ C R P H U)
open KPContFlatCuspIncomingEvaluation

theorem actual_monodromy_preserves_fiberMeasure (s : stabilizer F ζ hζ C R P H U cusp) :
 MeasurePreserving ((monodromy F ζ hζ C R P H U cusp).monodromy s)
 (KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U cusp)
 (KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U cusp) := by
 let D := parabolic F ζ hζ C R P H U cusp
 let M0 := monodromy F ζ hζ C R P H U cusp
 let μ := KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U cusp
 letI := KPContActualChamberOutgoingAdapter.kernelTorus_borelSpace F ζ hζ C R P H U cusp
 letI := M0.compact
 letI := KPContinuation.ChamberOutgoingSource.actual_fiberMeasure_isAddHaarMeasure F ζ hζ C R P H U cusp
 letI := KPContActualChamberOutgoingAdapter.fiber_probability F ζ hζ C R P H U cusp
 let M := M0.monodromy s
 let e : KernelTorus F ζ hζ C R P H U cusp ≃ₜ KernelTorus F ζ hζ C R P H U cusp :=
   M.trans (Homeomorph.addRight (-M 0))
 have hadd : ∀x y,e (x+y)=e x+e y := by
   intro x y
   induction x using Quotient.inductionOn with | h x =>
     induction y using Quotient.inductionOn with | h y =>
       obtain ⟨A,hA,hc⟩ := D.upper s.val s.property
       change M (QuotientAddGroup.mk x + QuotientAddGroup.mk y) + -M 0 =
         (M (QuotientAddGroup.mk x)+ -M 0)+(M (QuotientAddGroup.mk y)+ -M 0)
       simp only [←sub_eq_add_neg]
       rw [←QuotientAddGroup.mk_add]
       have hz : (0:KernelTorus F ζ hζ C R P H U cusp) = QuotientAddGroup.mk (0:KPCuspCharts.Horizontal F) := rfl
       simp only [M,hz,M0.monodromy_formula s A _ hA hc]
       simp only [Pi.zero_apply,mul_zero,zero_add]
       rw [←QuotientAddGroup.mk_sub,←QuotientAddGroup.mk_sub,←QuotientAddGroup.mk_sub,←QuotientAddGroup.mk_add]
       congr 1
       ext i
       simp only [Pi.sub_apply,Pi.add_apply]
       ring
 let a : KernelTorus F ζ hζ C R P H U cusp ≃ₜ+ KernelTorus F ζ hζ C R P H U cusp :=
   ⟨{e.toEquiv with map_add':=hadd},e.continuous,e.symm.continuous⟩
 letI : (μ.map a).IsAddHaarMeasure := a.isAddHaarMeasure_map μ
 letI : IsProbabilityMeasure (μ.map a) := (Measure.isProbabilityMeasure_map_iff a.continuous.measurable.aemeasurable).mpr inferInstance
 have ha : MeasurePreserving a μ μ := ⟨a.continuous.measurable,Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
 have hp := (measurePreserving_add_right μ (M 0)).comp ha
 convert hp using 1
 ext z
 change M z = (M z + -M 0)+M 0
 abel
end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualMeanZeroSection

end

end

section
noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualMeanZeroSection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open KPContFlatCuspIncomingEvaluation
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable (a : Cusps F ζ hζ C R P H U)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable (hι : Function.Injective ι) (f : ℂ → S)
variable (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
variable (s:ℂ) (hs:s∈KPContActualChamberNormalSeries.V) (t:ℝ) (b:KPCuspCharts.Shape F)
include hι hf hs in
theorem actualCuspSheet_rawMean_unit_covariance (h:stabilizer F ζ hζ C R P H U a) :
 let D := parabolic F ζ hζ C R P H U a
 let b' := b + KPCuspLogShape.logarithm F H.totallyComplex D.E D.integralUnits (Additive.ofMul (D.ratio h))
 (∫z:KernelTorus F ζ hζ C R P H U a,
   KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t (Quotient.out z) b' 1
   ∂KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a) =
 (KPCuspGenuineMonodromy.chi F ζ hζ (rho F ζ hζ C R P H U a h):ℂ)*
 (∫z:KernelTorus F ζ hζ C R P H U a,
   KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t (Quotient.out z) b 1
   ∂KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a) := by
 dsimp only
 let D := parabolic F ζ hζ C R P H U a
 let b' := b + KPCuspLogShape.logarithm F H.totallyComplex D.E D.integralUnits (Additive.ofMul (D.ratio h))
 let M := (monodromy F ζ hζ C R P H U a).monodromy h
 let φ : KPCuspCharts.Shape F → KernelTorus F ζ hζ C R P H U a → ℂ := fun b z =>
   KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t (Quotient.out z) b 1
 have hm (z:KernelTorus F ζ hζ C R P H U a) : φ b' (M z) =
   (KPCuspGenuineMonodromy.chi F ζ hζ (rho F ζ hζ C R P H U a h):ℂ)*φ b z := by
   obtain ⟨A,hA,hc⟩ := D.upper h h.property
   let x := Quotient.out z
   let x' : KPCuspCharts.Horizontal F := fun i => KPCuspCharts.embedding F ((D.ratio h:Fˣ):F) i*x i + KPCuspCharts.embedding F (A 0 1/A 1 1) i
   have hx : (QuotientAddGroup.mk x : KernelTorus F ζ hζ C R P H U a) = z := Quotient.out_eq _
   have hmx : M z = QuotientAddGroup.mk x' := by
     rw [←hx]
     exact (monodromy F ζ hζ C R P H U a).monodromy_formula h A x hA hc
   have hp : (geometry F ζ hζ C R P H U a).crossAction h (x,b) = (x',b') := by
     rw [(geometry F ζ hζ C R P H U a).crossAction_formula h A hA hc]
     rfl
   have hcov := KPContinuation.ChamberModerateGrowth.actualCuspSheet_crossAction F ζ hζ C R P H U ι hι f hf a s hs h t (x,b) 1
   rw [hp] at hcov
   dsimp only [φ]
   have hrep := KPContinuation.ChamberModerateGrowth.actualCuspSheet_kernel_representative F ζ hζ C R P H U ι hι f hf a s hs t
     (Quotient.out (M z)) x' b' 1 ((Quotient.out_eq (M z)).trans hmx)
   exact hrep.trans hcov
 have hmp := actual_monodromy_preserves_fiberMeasure F ζ hζ C R P H U a h
 letI := KPContActualChamberOutgoingAdapter.kernelTorus_borelSpace F ζ hζ C R P H U a
 change (∫z,φ b' z ∂_) = _
 rw [← hmp.integral_comp M.toMeasurableEquiv.measurableEmbedding (φ b')]
 change (∫z,φ b' (M z) ∂_) = _
 simp_rw [hm]
 exact integral_const_mul _ _
include hι hf hs in

theorem actualMeanZeroSheet_crossAction
    (h : stabilizer F ζ hζ C R P H U a) (x : KPCuspCharts.Horizontal F) :
    KPContActualChamberMeanZeroAdapter.meanZeroJetSheet F ζ hζ C R P H U a ι f 0 s t
      ((geometry F ζ hζ C R P H U a).crossAction h (x,b)).1
      ((geometry F ζ hζ C R P H U a).crossAction h (x,b)).2 1 =
    (KPCuspGenuineMonodromy.chi F ζ hζ (rho F ζ hζ C R P H U a h) : ℂ) *
      KPContActualChamberMeanZeroAdapter.meanZeroJetSheet F ζ hζ C R P H U a ι f 0 s t x b 1 := by
  obtain ⟨A, hA, hc⟩ := (parabolic F ζ hζ C R P H U a).upper h h.property
  have hp := (geometry F ζ hζ C R P H U a).crossAction_formula h A hA hc (x,b)
  unfold KPContActualChamberMeanZeroAdapter.meanZeroJetSheet
  simp only [map_one, Units.val_one, one_mul]
  rw [KPContinuation.ChamberModerateGrowth.actualCuspSheet_crossAction F ζ hζ C R P H U ι hι f hf a s hs]
  have hcst (z : KernelTorus F ζ hζ C R P H U a) (b : KPCuspCharts.Shape F) :
      (KPContActualChamberCasimirJets.cuspProjection F ζ hζ C R P H U ι f a
        (KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a) 0 s t b).val z =
      (KPContActualChamberCasimirJets.cuspProjection F ζ hζ C R P H U ι f a
        (KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a) 0 s t b).val 0 :=
    (KPContActualChamberCasimirJets.cuspProjection F ζ hζ C R P H U ι f a
      (KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a) 0 s t b).property.2 z
  dsimp only [KPContActualChamberMeanZeroAdapter.fiberMeasure]
  simp_rw [hcst]
  rw [actualCuspSheet_projection_eq_rawMean F ζ hζ C R P H U a ι hι f hf s hs t,
    actualCuspSheet_projection_eq_rawMean F ζ hζ C R P H U a ι hι f hf s hs t]
  rw [hp]
  change _ - (∫ z, KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t
    (Quotient.out z) (b + KPCuspLogShape.logarithm F H.totallyComplex
      (parabolic F ζ hζ C R P H U a).E (parabolic F ζ hζ C R P H U a).integralUnits
      (Additive.ofMul ((parabolic F ζ hζ C R P H U a).ratio h))) 1 ∂_) = _
  have hv := actualCuspSheet_rawMean_unit_covariance F ζ hζ C R P H U a ι hι f hf s hs t b h
  change _ - (∫ z : KernelTorus F ζ hζ C R P H U a,
    KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t
      (Quotient.out z) (b + KPCuspLogShape.logarithm F H.totallyComplex
        (parabolic F ζ hζ C R P H U a).E (parabolic F ζ hζ C R P H U a).integralUnits
        (Additive.ofMul ((parabolic F ζ hζ C R P H U a).ratio h))) 1
        ∂KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a) = _
  rw [hv]
  ring

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualMeanZeroSection

end

end

end
