-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0443
public import DZ436.P0240
public import DZ436.P0247
public import DZ436.P0447
public import DZ436.P0228
public import DZ436.P0429
public import DZ436.P0434
public import DZ436.P0442
public import DZ436.P0381
public import DZ436.P0455

@[expose] public section

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.ProfiledDyadicBlock
section








namespace DedekindZetaZeroFree.RMDyadicSieveAggregation
noncomputable section
open scoped NumberField BigOperators Classical
open ThetaBranch ThetaPhaseSeparation

variable {F : Type} [Field F] [NumberField F]

private theorem classes_finite (A : SArithmeticData F) : Finite A.V := by
  have hn (n : ℕ) (h : n = 2 ∨ n = 3) : Finite (A.LocalPowerClasses n) := by
    have hnpos : n ≠ 0 := by rcases h with rfl | rfl <;> norm_num
    have hc := A.Vn_card F n h
    have : Finite (SArithmeticData.Vn F A n) := Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ hnpos)
    exact Finite.of_equiv _ (Equiv.sumPiEquivProdPi (fun v : A.Place => PowerQuotient (A.Completion v)ˣ n))
  letI := hn 2 (Or.inl rfl)
  letI := hn 3 (Or.inr rfl)
  exact Finite.of_equiv _ A.localSixthPowerCRT.symm.toEquiv

private theorem finiteMinkowski {I J : Type*} [Fintype I]
    (s : Finset J) (a : J → I → ℂ) :
    Real.sqrt (∑ i, ‖∑ j ∈ s, a j i‖ ^ 2) ≤
      ∑ j ∈ s, Real.sqrt (∑ i, ‖a j i‖ ^ 2) := by
  let v : J → EuclideanSpace ℂ I := fun j => WithLp.toLp 2 (a j)
  have he : (WithLp.toLp 2 (fun i => ∑ j ∈ s, a j i) : EuclideanSpace ℂ I) =
      ∑ j ∈ s, v j := by
    ext i
    simp [v]
  calc
    _ = ‖(WithLp.toLp 2 (fun i => ∑ j ∈ s, a j i) : EuclideanSpace ℂ I)‖ := by
      simpa only [PiLp.toLp_apply] using
        (EuclideanSpace.norm_eq (WithLp.toLp 2 (fun i => ∑ j ∈ s, a j i) :
          EuclideanSpace ℂ I)).symm
    _ = ‖∑ j ∈ s, v j‖ := congrArg norm he
    _ ≤ ∑ j ∈ s, ‖v j‖ := norm_sum_le _ _
    _ = _ := by simp only [v, EuclideanSpace.norm_eq, PiLp.toLp_apply]

theorem frozen_scalar_norm_le (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (L : Fˣ →* ℂ) (hL : ∀ x : Fˣ, ‖L x‖ = 1) (T : Frozen A) :
    ‖omega A G U σ ψ L T / (A.exteriorNorm T.n : ℂ)‖ ≤
      betaIdeal (RMSeparatedExpansion.activeSupport A T) T.a.val /
        A.exteriorNorm T.n := by
  have hn : 0 < A.exteriorNorm T.n :=
    lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ T.n.property.1)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  exact (RMSeparatedExpansion.factors_norm_le_betaIdeal A G U σ ψ hψ L hL T T.h T.f).1

theorem frozen_profileArgument_dyadic (A : SArithmeticData F) (T : Frozen A)
    (d c : A.Exterior) (Z C D : ℝ) (hC : 0 < C) (hD : 0 < D) :
    profileArgument A T d c Z =
      (Z * A.exteriorNorm T.a * A.exteriorNorm T.n ^ 3 * C /
        (D ^ 2 * A.exteriorNorm T.f ^ 2)) *
        (A.exteriorNorm c / C) * (A.exteriorNorm d / D) ^ (-2 : ℤ) := by
  have hd : 0 < A.exteriorNorm d :=
    lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ d.property.1)
  have hf : 0 < A.exteriorNorm T.f :=
    lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ T.f.property.1)
  simp only [profileArgument, zpow_neg, zpow_ofNat]
  field_simp
  <;> ring

theorem frozen_summand_sieve_form (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (H : A.V → ℝ → ℂ)
    (𝓕 : QuadraticHeckeFamily F A.cS)
    (h𝓕 : ∀ d c : ExteriorSquarefreeIdeal A.cS,
      (𝓕.χ c.val.val) d.val.val = quadraticPairing A G σ d.val c.val)
    (T : Frozen A) (d c : ExteriorSquarefreeIdeal A.cS)
    (sd sc : G.B) (hd : RMSeparatedExpansion.rowClass A G d.val = sd)
    (hc : RMSeparatedExpansion.rowClass A G c.val = sc)
    (Φ : ℝ → ℂ) (hΦ : H (profileIndex A G U T sd sc) = Φ)
    (Z C D : ℝ) (hC : 0 < C) (hD : 0 < D) :
    RMSeparatedExpansion.summand A G U σ ψ L H T d.val c Z =
      if d.val.val ⊔ (T.h.val * T.n.val) = ⊤ ∧ c.val.val ⊔ T.f.val = ⊤ then
        (omega A G U σ ψ L T / (A.exteriorNorm T.n : ℂ)) *
          rho A G U σ ψ L T d.val *
          (lambda A G U σ ψ L T c.val *
            Complex.ofReal ((A.exteriorNorm c.val) ^ (-(1 / 2 : ℝ))) *
            (𝓕.χ c.val.val) d.val.val *
            Φ ((Z * A.exteriorNorm T.a * A.exteriorNorm T.n ^ 3 * C /
                (D ^ 2 * A.exteriorNorm T.f ^ 2)) *
              (A.exteriorNorm c.val / C) * (A.exteriorNorm d.val / D) ^ (-2 : ℤ)))
      else 0 := by
  have he : H (RMSeparatedExpansion.termClass A G U T d.val c.val) = Φ := by
    simpa only [RMSeparatedExpansion.termClass, hd, hc] using hΦ
  have hcn : 0 < A.exteriorNorm c.val :=
    lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ c.val.property.1)
  have hn : 0 < A.exteriorNorm T.n :=
    lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ T.n.property.1)
  have hs : 0 < Real.sqrt (A.exteriorNorm c.val) := Real.sqrt_pos.mpr hcn
  have hp : (A.exteriorNorm c.val) ^ (-(1 / 2 : ℝ)) =
      (Real.sqrt (A.exteriorNorm c.val))⁻¹ := by
    rw [Real.rpow_neg hcn.le, Real.sqrt_eq_rpow]
  rw [RMSeparatedExpansion.summand, he,
    frozen_profileArgument_dyadic A T _ _ Z C D hC hD,
    separatedCoefficient, ← h𝓕 d c, hp]
  simp only [rowMask, columnMask, Complex.ofReal_inv]
  split_ifs <;> simp_all <;> field_simp <;> ring

theorem frozen_row_window_finite (A : SArithmeticData F) (h : A.Exterior) (D : ℝ) :
    {d : ExteriorSquarefreeIdeal A.cS |
      D ≤ A.exteriorNorm d.val ∧ A.exteriorNorm d.val < 2 * D ∧
        d.val.val ⊔ h.val = ⊤}.Finite := by
  let f : ExteriorSquarefreeIdeal A.cS → NonzeroIdeal F :=
    fun d => ⟨d.val.val, d.val.property.1⟩
  apply Set.Finite.of_injOn (f := f) (t := normBoundedIdeals F (2 * D))
  · intro d hd
    exact hd.2.1.le
  · intro d _ e _ hde
    exact Subtype.ext (Subtype.ext (congrArg (fun i : NonzeroIdeal F => i.val) hde))
  · exact normBoundedIdeals_finite F (2 * D)

theorem frozen_row_finsum_eq_sum (A : SArithmeticData F) (h : A.Exterior)
    (D : ℝ) (g : ExteriorSquarefreeIdeal A.cS → ℝ) :
    (∑ᶠ d : {d : ExteriorSquarefreeIdeal A.cS |
      D ≤ A.exteriorNorm d.val ∧ A.exteriorNorm d.val < 2 * D ∧
        d.val.val ⊔ h.val = ⊤}, g d.val) =
      ∑ d ∈ (frozen_row_window_finite A h D).toFinset, g d := by
  rw [finsum_subtype_eq_finsum_cond]
  exact finsum_mem_eq_finite_toFinset_sum g (frozen_row_window_finite A h D)

theorem frozen_profile_scale_pos (A : SArithmeticData F) (T : Frozen A)
    (Z C D : ℝ) (hZ : 0 < Z) (hC : 0 < C) (hD : 0 < D) :
    0 < Z * A.exteriorNorm T.a * A.exteriorNorm T.n ^ 3 * C /
      (D ^ 2 * A.exteriorNorm T.f ^ 2) := by
  have ha : 0 < A.exteriorNorm T.a :=
    lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ T.a.property.1)
  have hn : 0 < A.exteriorNorm T.n :=
    lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ T.n.property.1)
  have hf : 0 < A.exteriorNorm T.f :=
    lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ T.f.property.1)
  positivity

 def liftColumn (A : SArithmeticData F) (f : ExteriorSquarefreeIdeal A.cS → ℂ)
    (I : Ideal (𝓞 F)) : ℂ :=
  if h : ∃ d : ExteriorSquarefreeIdeal A.cS, d.val.val = I then f h.choose else 0
private theorem liftColumn_apply (A : SArithmeticData F)
    (f : ExteriorSquarefreeIdeal A.cS → ℂ) (d : ExteriorSquarefreeIdeal A.cS) :
    liftColumn A f d.val.val = f d := by
  have h : ∃ e : ExteriorSquarefreeIdeal A.cS, e.val.val = d.val.val := ⟨d, rfl⟩
  have he : h.choose = d := Subtype.ext (Subtype.ext h.choose_spec)
  simp only [liftColumn, dif_pos h, he]
private theorem liftColumn_norm_le (A : SArithmeticData F)
    (f : ExteriorSquarefreeIdeal A.cS → ℂ) (hf : ∀ d, ‖f d‖ ≤ 1) :
    ∀ I, ‖liftColumn A f I‖ ≤ 1 := by
  intro I
  dsimp [liftColumn]
  split_ifs <;> simp_all

theorem frozen_exterior_profiled_hgl
     (A : SArithmeticData F)
    (𝓕 : QuadraticHeckeFamily F A.cS)
    (J : Type) [Fintype J] (Φ : J → ℝ → ℂ)
    (hΦ : RMFourierProfile.UniformLogBounds Φ) (b : ℝ) (hb : 0 < b) :
    ∃ M : ℝ, 0 < M ∧ ∀ (j : J) (C D v : ℝ)
      (cs rs : Finset (ExteriorSquarefreeIdeal A.cS))
      (lam ρ : ExteriorSquarefreeIdeal A.cS → ℂ),
      1 ≤ C → 1 ≤ D → 0 < v →
      (∀ c ∈ cs, C ≤ A.exteriorNorm c.val ∧ A.exteriorNorm c.val < 2 * C) →
      (∀ d ∈ rs, D ≤ A.exteriorNorm d.val ∧ A.exteriorNorm d.val < 2 * D) →
      (∀ c, ‖lam c‖ ≤ 1) → (∀ d, ‖ρ d‖ ≤ 1) →
      Real.sqrt (∑ d ∈ rs, ‖ρ d * ∑ c ∈ cs,
        lam c * Complex.ofReal ((A.exteriorNorm c.val) ^ (-(1 / 2 : ℝ))) *
          (𝓕.χ c.val.val) d.val.val *
          Φ j (v * (A.exteriorNorm c.val / C) *
            (A.exteriorNorm d.val / D) ^ (-2 : ℤ))‖ ^ 2) ≤
        M * (D * C) ^ (b / 2) * Real.sqrt (D + C) := by
  obtain ⟨M, hM, hbound⟩ := RMMaskedDyadic.finite_profiled_hgl F A.zeta12
    A.primitive_zeta12 A.cS 𝓕 J Φ hΦ b hb
  refine ⟨M, hM, ?_⟩
  intro j C D v cs rs lam ρ hC hD hv hcs hrs hlam hρ
  let f : ExteriorSquarefreeIdeal A.cS → Ideal (𝓞 F) := fun d => d.val.val
  have hf : Function.Injective f := fun d e h => Subtype.ext (Subtype.ext h)
  have hc : ∀ I ∈ cs.image f, Squarefree I ∧ I ⊔ A.cS = ⊤ ∧
      C ≤ (Ideal.absNorm I : ℝ) ∧ (Ideal.absNorm I : ℝ) < 2 * C := by
    intro I hI
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hI
    exact ⟨c.property, c.val.property.2, hcs c hc⟩
  have hr : ∀ I ∈ rs.image f, Squarefree I ∧ I ⊔ A.cS = ⊤ ∧
      D ≤ (Ideal.absNorm I : ℝ) ∧ (Ideal.absNorm I : ℝ) < 2 * D := by
    intro I hI
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hI
    exact ⟨d.property, d.val.property.2, hrs d hd⟩
  have h := hbound j C D v (cs.image f) (rs.image f) (liftColumn A lam)
    (liftColumn A ρ) hC hD hv hc hr (liftColumn_norm_le A lam hlam)
    (liftColumn_norm_le A ρ hρ)
  rw [Finset.sum_image hf.injOn] at h
  simp_rw [Finset.sum_image hf.injOn] at h
  dsimp only [f] at h
  simp_rw [liftColumn_apply] at h
  exact h

set_option maxHeartbeats 1000000 in
theorem frozen_sliced_dyadic_bound
    (A : SArithmeticData F) (G : AllowedRecipe A) (U : UnitRepresentatives A)
    (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (L : A.UnitQuotient → Fˣ →* ℂ)
    (hL : ∀ (u : A.UnitQuotient) (x : Fˣ), ‖L u x‖ = 1)
    (H : A.UnitQuotient → A.V → ℝ → ℂ)
    (hH : RMSeparatedExpansion.FiniteProfileFamily A H)
    (𝓕 : QuadraticHeckeFamily F A.cS)
    (h𝓕 : ∀ d c : ExteriorSquarefreeIdeal A.cS,
      (𝓕.χ c.val.val) d.val.val = quadraticPairing A G σ d.val c.val)
    (b : ℝ) (hb : 0 < b) :
    ∃ M : ℝ, 0 < M ∧ ∀ (u : A.UnitQuotient) (T : Frozen A)
      (sd sc : G.B) (Z C D : ℝ)
      (cs rs : Finset (ExteriorSquarefreeIdeal A.cS)),
      0 < Z → 1 ≤ C → 1 ≤ D →
      (∀ c ∈ cs, RMSeparatedExpansion.rowClass A G c.val = sc ∧
        C ≤ A.exteriorNorm c.val ∧ A.exteriorNorm c.val < 2 * C) →
      (∀ d ∈ rs, RMSeparatedExpansion.rowClass A G d.val = sd ∧
        D ≤ A.exteriorNorm d.val ∧ A.exteriorNorm d.val < 2 * D) →
      Real.sqrt (∑ d ∈ rs, ‖∑ c ∈ cs,
        RMSeparatedExpansion.summand A G U σ ψ (L u) (H u) T d.val c Z‖ ^ 2) ≤
        M * (betaIdeal (RMSeparatedExpansion.activeSupport A T) T.a.val /
          A.exteriorNorm T.n) *
          Real.rpow (D * C) (b / 2) * Real.sqrt (D + C) := by
  obtain ⟨I, P, hcover, hC2, hdecay⟩ := hH
  have hp : RMFourierProfile.UniformLogBounds P := ⟨hC2, hdecay⟩
  obtain ⟨M, hM, hbound⟩ := frozen_exterior_profiled_hgl A 𝓕 I P hp b hb
  refine ⟨M, hM, ?_⟩
  intro u T sd sc Z C D cs rs hZ hC hD hcs hrs
  have hCp : 0 < C := by linarith
  have hDp : 0 < D := by linarith
  obtain ⟨j, hj⟩ := hcover u (profileIndex A G U T sd sc)
  let v := Z * A.exteriorNorm T.a * A.exteriorNorm T.n ^ 3 * C /
    (D ^ 2 * A.exteriorNorm T.f ^ 2)
  let W : ℂ := omega A G U σ ψ (L u) T / (A.exteriorNorm T.n : ℂ)
  let R : ExteriorSquarefreeIdeal A.cS → ℂ := fun d =>
    if d.val.val ⊔ (T.h.val * T.n.val) = ⊤ then rho A G U σ ψ (L u) T d.val else 0
  let K : ExteriorSquarefreeIdeal A.cS → ℂ := fun c =>
    if c.val.val ⊔ T.f.val = ⊤ then lambda A G U σ ψ (L u) T c.val else 0
  have hR : ∀ d, ‖R d‖ ≤ 1 := by
    intro d
    dsimp [R]
    split_ifs
    · exact (RMSeparatedExpansion.factors_norm_le_betaIdeal A G U σ ψ hψ (L u)
        (hL u) T d.val T.f).2.1
    · simp
  have hK : ∀ c, ‖K c‖ ≤ 1 := by
    intro c
    dsimp [K]
    split_ifs
    · exact (RMSeparatedExpansion.factors_norm_le_betaIdeal A G U σ ψ hψ (L u)
        (hL u) T T.h c.val).2.2
    · simp
  let k : ExteriorSquarefreeIdeal A.cS → ExteriorSquarefreeIdeal A.cS → ℂ :=
    fun c d => K c * Complex.ofReal ((A.exteriorNorm c.val) ^ (-(1 / 2 : ℝ))) *
      (𝓕.χ c.val.val) d.val.val *
      P j (v * (A.exteriorNorm c.val / C) * (A.exteriorNorm d.val / D) ^ (-2 : ℤ))
  have he (d) (hd : d ∈ rs) (c) (hc : c ∈ cs) :
      RMSeparatedExpansion.summand A G U σ ψ (L u) (H u) T d.val c Z =
        W * R d * k c d := by
    rw [frozen_summand_sieve_form A G U σ ψ (L u) (H u) 𝓕 h𝓕 T d c sd sc
      (hrs d hd).1 (hcs c hc).1 (P j) hj Z C D hCp hDp]
    dsimp [W, R, K, k, v]
    split_ifs <;> simp_all
  have hes (d) (hd : d ∈ rs) :
      (∑ c ∈ cs, RMSeparatedExpansion.summand A G U σ ψ (L u) (H u) T d.val c Z) =
        W * (R d * ∑ c ∈ cs, k c d) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    rw [he d hd c hc, mul_assoc]
  have hm : (∑ d ∈ rs, ‖∑ c ∈ cs,
      RMSeparatedExpansion.summand A G U σ ψ (L u) (H u) T d.val c Z‖ ^ 2) =
      ‖W‖ ^ 2 * ∑ d ∈ rs, ‖R d * ∑ c ∈ cs, k c d‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [hes d hd, norm_mul, mul_pow]
  have hs : Real.sqrt (∑ d ∈ rs, ‖∑ c ∈ cs,
      RMSeparatedExpansion.summand A G U σ ψ (L u) (H u) T d.val c Z‖ ^ 2) =
      ‖W‖ * Real.sqrt (∑ d ∈ rs, ‖R d * ∑ c ∈ cs, k c d‖ ^ 2) := by
    rw [hm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hB := hbound j C D v cs rs K R hC hD
    (frozen_profile_scale_pos A T Z C D hZ hCp hDp)
    (fun c hc => (hcs c hc).2) (fun d hd => (hrs d hd).2) hK hR
  have hW := frozen_scalar_norm_le A G U σ ψ hψ (L u) (hL u) T
  rw [hs]
  calc
    _ ≤ ‖W‖ * (M * (D * C) ^ (b / 2) * Real.sqrt (D + C)) :=
      mul_le_mul_of_nonneg_left hB (norm_nonneg _)
    _ ≤ (betaIdeal (RMSeparatedExpansion.activeSupport A T) T.a.val /
      A.exteriorNorm T.n) * (M * (D * C) ^ (b / 2) * Real.sqrt (D + C)) :=
      mul_le_mul_of_nonneg_right hW (by positivity)
    _ = _ := by simp only [Real.rpow_eq_pow]; ring

theorem frozen_dyadic_block_bound
    (A : SArithmeticData F) (G : AllowedRecipe A) (U : UnitRepresentatives A)
    (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (L : A.UnitQuotient → Fˣ →* ℂ)
    (hL : ∀ (u : A.UnitQuotient) (x : Fˣ), ‖L u x‖ = 1)
    (H : A.UnitQuotient → A.V → ℝ → ℂ)
    (hH : RMSeparatedExpansion.FiniteProfileFamily A H)
    (𝓕 : QuadraticHeckeFamily F A.cS)
    (h𝓕 : ∀ d c : ExteriorSquarefreeIdeal A.cS,
      (𝓕.χ c.val.val) d.val.val = quadraticPairing A G σ d.val c.val)
    (b : ℝ) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (u : A.UnitQuotient) (h : A.Exterior)
        (T : {T : Frozen A // T.h = h}) (Z C D : ℝ)
        (s : Finset (RMSeparatedExpansion.Index A h)),
        0 < Z → 1 ≤ C → 1 ≤ D →
        (∀ i ∈ s, i.1 = T ∧
          C ≤ A.exteriorNorm i.2.val ∧ A.exteriorNorm i.2.val < 2 * C) →
        Real.sqrt (∑ᶠ d : {d : ExteriorSquarefreeIdeal A.cS |
          D ≤ A.exteriorNorm d.val ∧ A.exteriorNorm d.val < 2 * D ∧
            d.val.val ⊔ h.val = ⊤},
          ‖∑ i ∈ s,
            RMSeparatedExpansion.summand A G U σ ψ (L u) (H u)
              i.1.val d.val.val i.2 Z‖ ^ 2) ≤
          K * (betaIdeal (RMSeparatedExpansion.activeSupport A T.val) T.val.a.val /
            A.exteriorNorm T.val.n) *
            Real.rpow (D * C) (b / 2) * Real.sqrt (D + C) := by
  letI : Finite A.V := classes_finite A
  letI : Fintype G.B := Fintype.ofFinite _
  obtain ⟨M, hM, hbound⟩ := frozen_sliced_dyadic_bound A G U σ ψ hψ L hL H hH 𝓕 h𝓕 b hb
  refine ⟨(Fintype.card (G.B × G.B) : ℝ) * M, by positivity, ?_⟩
  intro u h T Z C D s hZ hC hD hs
  let cs := s.image (fun i => i.2)
  let rs := (frozen_row_window_finite A h D).toFinset
  let f : ExteriorSquarefreeIdeal A.cS → ExteriorSquarefreeIdeal A.cS → ℂ :=
    fun d c => RMSeparatedExpansion.summand A G U σ ψ (L u) (H u) T.val d.val c Z
  have hinj : Set.InjOn (fun i : RMSeparatedExpansion.Index A h => i.2) s := by
    intro i hi j hj he
    exact Prod.ext ((hs i hi).1.trans (hs j hj).1.symm) he
  have hsum (d : ExteriorSquarefreeIdeal A.cS) :
      (∑ i ∈ s, RMSeparatedExpansion.summand A G U σ ψ (L u) (H u)
        i.1.val d.val i.2 Z) = ∑ c ∈ cs, f d c := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [f, (hs i hi).1]
  have hcs (c) (hc : c ∈ cs) :
      C ≤ A.exteriorNorm c.val ∧ A.exteriorNorm c.val < 2 * C := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    exact (hs i hi).2
  have hrs (d) (hd : d ∈ rs) :
      D ≤ A.exteriorNorm d.val ∧ A.exteriorNorm d.val < 2 * D := by
    exact ⟨((frozen_row_window_finite A h D).mem_toFinset.mp hd).1,
      ((frozen_row_window_finite A h D).mem_toFinset.mp hd).2.1⟩
  letI : Fintype rs := inferInstance
  let a : G.B × G.B → ExteriorSquarefreeIdeal A.cS → ℂ := fun q d =>
    if RMSeparatedExpansion.rowClass A G d.val = q.1 then
      ∑ c ∈ cs.filter (fun c => RMSeparatedExpansion.rowClass A G c.val = q.2), f d c
    else 0
  have ha (d : ExteriorSquarefreeIdeal A.cS) : (∑ c ∈ cs, f d c) = ∑ q, a q d := by
    simp only [a, Fintype.sum_prod_type, Finset.sum_filter]
    simp
    rw [Finset.sum_comm]
    simp
  have hq (q : G.B × G.B) : Real.sqrt (∑ d : rs, ‖a q d.val‖ ^ 2) ≤
      M * (betaIdeal (RMSeparatedExpansion.activeSupport A T.val) T.val.a.val /
        A.exteriorNorm T.val.n) * Real.rpow (D * C) (b / 2) * Real.sqrt (D + C) := by
    have hbq := hbound u T.val q.1 q.2 Z C D
      (cs.filter (fun c => RMSeparatedExpansion.rowClass A G c.val = q.2))
      (rs.filter (fun d => RMSeparatedExpansion.rowClass A G d.val = q.1))
      hZ hC hD
      (fun c hc => ⟨(Finset.mem_filter.mp hc).2, hcs c (Finset.mem_filter.mp hc).1⟩)
      (fun d hd => ⟨(Finset.mem_filter.mp hd).2, hrs d (Finset.mem_filter.mp hd).1⟩)
    have he : (∑ d : rs, ‖a q d.val‖ ^ 2) =
        ∑ d ∈ rs.filter (fun d => RMSeparatedExpansion.rowClass A G d.val = q.1),
          ‖∑ c ∈ cs.filter (fun c => RMSeparatedExpansion.rowClass A G c.val = q.2),
            RMSeparatedExpansion.summand A G U σ ψ (L u) (H u) T.val d.val c Z‖ ^ 2 := by
      rw [Finset.sum_coe_sort rs (fun d => ‖a q d‖ ^ 2), Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases he : RMSeparatedExpansion.rowClass A G d.val = q.1
      · simp only [a, f, he, if_true]
      · simp only [a, he, if_false, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    rw [he]
    exact hbq
  rw [frozen_row_finsum_eq_sum A h D (fun d =>
    ‖∑ i ∈ s, RMSeparatedExpansion.summand A G U σ ψ (L u) (H u)
      i.1.val d.val i.2 Z‖ ^ 2)]
  simp_rw [hsum]
  change Real.sqrt (∑ d ∈ rs, ‖∑ c ∈ cs, f d c‖ ^ 2) ≤ _
  rw [← Finset.sum_coe_sort]
  simp_rw [ha]
  apply (finiteMinkowski Finset.univ (fun q (d : rs) => a q d.val)).trans
  calc
    _ ≤ ∑ q : G.B × G.B, M *
        (betaIdeal (RMSeparatedExpansion.activeSupport A T.val) T.val.a.val /
          A.exteriorNorm T.val.n) * Real.rpow (D * C) (b / 2) * Real.sqrt (D + C) :=
      Finset.sum_le_sum (fun q _ => hq q)
    _ = _ := by simp; ring

end
end DedekindZetaZeroFree.RMDyadicSieveAggregation

end

-- Begin source: DedekindZetaZeroFree.Moments.Reflected.DyadicBranchAggregation
section









section

namespace DedekindZetaZeroFree.RMDyadicSieveAggregation
noncomputable section
open scoped NumberField BigOperators Classical
open ThetaBranch ThetaPhaseSeparation

variable {F : Type} [Field F] [NumberField F]

private theorem unit_finite (A : SArithmeticData F) : Finite A.UnitQuotient := by
  letI := SArithmeticData.sunitSixthPowerQuotient_finite F A
  exact Finite.of_equiv (PowerQuotient A.Rˣ 6)
    (LocalFieldTheory.nthPowerQuotientEquivOfMulEquiv A.U A.Rˣ 6 A.unitEquiv).symm.toEquiv

 abbrev Active (A : SArithmeticData F) (h : A.Exterior) :=
  {f : ExteriorSquarefreeIdeal A.cS // f.val.val ∈ activeSquarefreeDivisors h.val}

private theorem active_finite (A : SArithmeticData F) (h : A.Exterior) :
    Finite (Active A h) := by
  apply Finite.of_injective (fun f : Active A h =>
    (⟨f.val.val.val, f.property⟩ : {f // f ∈ activeSquarefreeDivisors h.val}))
  intro i j hij
  have he : i.val.val.val = j.val.val.val := congrArg
    (fun f : {f // f ∈ activeSquarefreeDivisors h.val} => f.val) hij
  exact Subtype.ext (Subtype.ext (Subtype.ext he))

private theorem beta_zero {A : SArithmeticData F} (f : ExteriorSquarefreeIdeal A.cS)
    (a : supportedExteriorIdeals f) : betaIdealTerm f 0 a = betaIdeal f a.val.val := by
  simp [betaIdealTerm]

private theorem norm_bounds {A : SArithmeticData F} (a c n : A.Exterior)
    {R : ℝ} (hr : rowNorm a c n ≤ R) :
    idealNorm c.val ≤ R ∧ idealNorm n.val ≤ R := by
  have ha := idealNorm_ge_one a.val a.property.1
  have hc := idealNorm_ge_one c.val c.property.1
  have hn := idealNorm_ge_one n.val n.property.1
  have hn3 : 1 ≤ idealNorm n.val ^ 3 := one_le_pow₀ hn
  have hnn : idealNorm n.val ≤ idealNorm n.val ^ 3 := by
    calc idealNorm n.val = idealNorm n.val * 1 ^ 2 := by ring
         _ ≤ idealNorm n.val * idealNorm n.val ^ 2 := by gcongr
         _ = _ := by ring
  change idealNorm a.val * idealNorm c.val * idealNorm n.val ^ 3 ≤ R at hr
  constructor
  · apply le_trans _ hr
    calc idealNorm c.val = 1 * idealNorm c.val * 1 := by ring
         _ ≤ idealNorm a.val * idealNorm c.val * idealNorm n.val ^ 3 := by gcongr
  · apply le_trans hnn
    apply le_trans _ hr
    calc idealNorm n.val ^ 3 = 1 * 1 * idealNorm n.val ^ 3 := by ring
         _ ≤ idealNorm a.val * idealNorm c.val * idealNorm n.val ^ 3 := by gcongr

private theorem dyad_count (R : ℝ) (hR : 1 ≤ R) :
    (Nat.log 2 ⌊R⌋₊ + 1 : ℝ) ≤ Real.log (2 * R) / Real.log 2 := by
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfloor : ⌊R⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hR)
    omega
  have hp : (2 : ℝ) ^ Nat.log 2 ⌊R⌋₊ ≤ R := by
    calc
      (2 : ℝ) ^ Nat.log 2 ⌊R⌋₊ ≤ (⌊R⌋₊ : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 hfloor
      _ ≤ R := Nat.floor_le hRp.le
  have hl := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ Nat.log 2 ⌊R⌋₊) hp
  rw [Real.log_pow] at hl
  rw [le_div_iff₀ hlog2, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hRp.ne']
  nlinarith

private theorem active_sum_le (A : SArithmeticData F) (h : A.Exterior)
    (K b : ℝ) (hK : activeEulerSum h.val 0 ≤ K * Real.rpow (idealNorm h.val) b) :
    (∑' f : Active A h, eulerIdeal f.val 0) ≤ K * Real.rpow (idealNorm h.val) b := by
  letI := active_finite A h
  letI := Fintype.ofFinite (Active A h)
  rw [tsum_fintype]
  apply le_trans (b := activeEulerSum h.val 0) _ hK
  apply Finset.sum_le_sum_of_injOn (fun f : Active A h => f.val.val.val)
  · intro i _ j _ hij
    exact Subtype.ext (Subtype.ext (Subtype.ext hij))
  · intro f hf
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hf
    exact i.property
  · intro f _
    exact le_of_eq (activeEulerFactor_eq_eulerIdeal f.val 0).symm
  · intro f hf _
    exact activeEulerFactor_nonneg f
      ((mem_activeSquarefreeDivisors_iff h.val h.property.1 f).mp hf).1 0 (le_refl 0)

theorem frozen_dyadic_weight_bound (A : SArithmeticData F)
    (b : ℝ) (hb : 0 < b) :
    ∃ M : ℝ, 0 < M ∧ ∀ (h : A.Exterior) (R : ℝ)
      (s : Finset (RMSeparatedExpansion.Index A h)), 1 ≤ R →
      (∀ i ∈ s, rowNorm i.1.val.a i.2.val i.1.val.n ≤ R) →
      (∑ j ∈ s.image (fun i => (i.1, Nat.log 2 (Ideal.absNorm i.2.val.val))),
        betaIdeal (RMSeparatedExpansion.activeSupport A j.1.val) j.1.val.a.val /
          A.exteriorNorm j.1.val.n) ≤
        M * Real.rpow (A.exteriorNorm h) b * Real.log (2 * R) ^ 2 := by
  letI := unit_finite A
  letI := Fintype.ofFinite A.UnitQuotient
  obtain ⟨Ka, hKa, ha⟩ := active_subpower (F := F) b hb
  obtain ⟨K, Kn, hK, hKn, hn⟩ := ideal_counting_harmonic_bounds F
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Cu : ℝ := Nat.card A.UnitQuotient + 1
  have hCu : 0 < Cu := by dsimp [Cu]; positivity
  refine ⟨Ka * Kn * Cu / Real.log 2, by positivity, ?_⟩
  intro h R s hR hs
  letI := active_finite A h
  letI := Fintype.ofFinite (Active A h)
  let N := ↥((Set.univ : Set (NonzeroIdeal F)) ∩ normBoundedIdeals F R)
  letI : Finite N := ((normBoundedIdeals_finite F R).subset Set.inter_subset_right).to_subtype
  letI := Fintype.ofFinite N
  let L := Nat.log 2 ⌊R⌋₊ + 1
  let Y := N × A.UnitQuotient × Fin L
  let J := Σ f : Active A h, Y × supportedExteriorIdeals f.val
  let g : Y → ℝ := fun y => (idealNorm y.1.val.val)⁻¹
  let W : J → ℝ := fun j => g j.2.1 * betaIdealTerm j.1.val 0 j.2.2
  have hg : ∀ y, 0 ≤ g y := by intro y; dsimp [g]; unfold idealNorm; positivity
  have hw : ∀ j, 0 ≤ W j := by
    intro j
    exact mul_nonneg (hg _) (betaIdealTerm_nonneg _ 0 (le_refl 0) _)
  have hws : Summable W := by
    apply (summable_sigma_of_nonneg hw).mpr
    refine ⟨?_, Summable.of_finite⟩
    intro f
    apply (summable_prod_of_nonneg (fun j => hw ⟨f, j⟩)).mpr
    exact ⟨fun y => (betaIdealTerm_summable f.val 0 (le_refl 0)).mul_left (g y),
      Summable.of_finite⟩
  have hwt : (∑' j, W j) =
      (∑' f : Active A h, eulerIdeal f.val 0) * (∑' y, g y) := by
    rw [hws.tsum_sigma]
    have he (f : Active A h) :
        (∑' z : Y × supportedExteriorIdeals f.val, W ⟨f, z⟩) =
          eulerIdeal f.val 0 * (∑' y, g y) := by
      have hz : Summable (fun z : Y × supportedExteriorIdeals f.val => W ⟨f,z⟩) :=
        ((summable_sigma_of_nonneg hw).mp hws).1 f
      rw [hz.tsum_prod]
      simp only [W, tsum_mul_left, betaIdealTerm_tsum _ 0 (le_refl 0)]
      rw [tsum_mul_right, mul_comm]
    simp only [he, tsum_mul_right]
  have hgt : (∑' y, g y) =
      (Nat.card A.UnitQuotient : ℝ) * L * idealHarmonicSum (Set.univ : Set (NonzeroIdeal F)) R := by
    rw [(Summable.of_finite (f := g)).tsum_prod]
    have he (n : N) : (∑' z : A.UnitQuotient × Fin L, g (n,z)) =
        (Nat.card A.UnitQuotient : ℝ) * L * (idealNorm n.val.val)⁻¹ := by
      simp [g, tsum_fintype, Fintype.sum_prod_type, ← Nat.card_eq_fintype_card,
        Nat.card_fin, nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
    simp only [he, tsum_mul_left]
    rfl
  let t := s.image (fun i => (i.1, Nat.log 2 (Ideal.absNorm i.2.val.val)))
  let e : t → J := fun j =>
    ⟨⟨RMSeparatedExpansion.activeSupport A j.val.1.val,
      (mem_activeSquarefreeDivisors_iff h.val h.property.1 _).mpr
        ⟨j.val.1.val.f.property.1, j.val.1.val.f_squarefree,
          by simpa only [RMSeparatedExpansion.activeSupport, j.val.1.property] using j.val.1.val.f_divides_radical⟩⟩,
      ((⟨⟨j.val.1.val.n.val, j.val.1.val.n.property.1⟩, by
        obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp j.property
        have hn' := (norm_bounds i.1.val.a i.2.val i.1.val.n (hs i hi)).2
        refine ⟨Set.mem_univ _, ?_⟩
        change idealNorm j.val.1.val.n.val ≤ R
        simpa only [← hij] using hn'⟩,
        j.val.1.val.epsilon, ⟨j.val.2, by
          obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp j.property
          have hc' := (norm_bounds i.1.val.a i.2.val i.1.val.n (hs i hi)).1
          have hk := Nat.log_monotone (b := 2) (Nat.le_floor hc')
          change j.val.2 < Nat.log 2 ⌊R⌋₊ + 1
          simpa only [← hij] using Nat.lt_succ_of_le hk⟩),
        ⟨j.val.1.val.a, j.val.1.val.a_supported⟩)⟩
  have hei : Function.Injective e := by
    intro i j hij
    have hf : i.val.1.val.f = j.val.1.val.f :=
      congrArg (fun x : J => x.1.val.val) hij
    have ha' : i.val.1.val.a = j.val.1.val.a :=
      congrArg (fun x : J => x.2.2.val) hij
    have hn' : i.val.1.val.n = j.val.1.val.n := by
      apply Subtype.ext
      exact congrArg (fun x : J => x.2.1.1.val.val) hij
    have hu : i.val.1.val.epsilon = j.val.1.val.epsilon :=
      congrArg (fun x : J => x.2.1.2.1) hij
    have hk : i.val.2 = j.val.2 :=
      congrArg (fun x : J => x.2.1.2.2.val) hij
    have ht : i.val.1.val = j.val.1.val := by
      have hh : i.val.1.val.h = j.val.1.val.h :=
        i.val.1.property.trans j.val.1.property.symm
      generalize i.val.1.val = T at *
      generalize j.val.1.val = S at *
      cases T; cases S; simp_all
    exact Subtype.ext (Prod.ext (Subtype.ext ht) hk)
  have hew (j : t) :
      betaIdeal (RMSeparatedExpansion.activeSupport A j.val.1.val) j.val.1.val.a.val /
        A.exteriorNorm j.val.1.val.n = W (e j) := by
    simp only [W, e, g, beta_zero]
    change _ / idealNorm _ = (idealNorm _)⁻¹ * _
    rw [div_eq_mul_inv, mul_comm]
  have hsum : (∑ j ∈ t,
      betaIdeal (RMSeparatedExpansion.activeSupport A j.1.val) j.1.val.a.val /
        A.exteriorNorm j.1.val.n) ≤ ∑' j, W j := by
    rw [← t.sum_coe_sort]
    rw [← tsum_fintype (L := SummationFilter.unconditional t)]
    apply Summable.tsum_le_tsum_of_inj e hei (fun j _ => hw j)
      (fun j => le_of_eq (hew j)) Summable.of_finite hws
  have hfbound := active_sum_le A h Ka b (ha h.val h.property.1 0 (le_refl 0)).1
  have hnbound := (hn (Set.univ : Set (NonzeroIdeal F))).2.2 R hR
  have hhb : 0 ≤ idealHarmonicSum (Set.univ : Set (NonzeroIdeal F)) R :=
    tsum_nonneg (fun _ => by unfold idealNorm; positivity)
  have hlog : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
  have hL : (L : ℝ) ≤ Real.log (2 * R) / Real.log 2 := by simpa [L] using dyad_count R hR
  change (∑ j ∈ t, _) ≤ _
  apply hsum.trans
  rw [hwt, hgt]
  calc
    _ ≤ (Ka * Real.rpow (idealNorm h.val) b) *
        (Cu * (Real.log (2 * R) / Real.log 2) * (Kn * Real.log (2 * R))) := by
      apply mul_le_mul hfbound _ (mul_nonneg (by positivity) hhb)
        (mul_nonneg hKa.le (Real.rpow_nonneg (by unfold idealNorm; positivity) _))
      apply mul_le_mul _ hnbound hhb (by positivity)
      apply mul_le_mul (by dsimp [Cu]; linarith) hL (by positivity) hCu.le
    _ = _ := by change _ = Ka * Kn * Cu / Real.log 2 * Real.rpow (idealNorm h.val) b * _; ring

end
end DedekindZetaZeroFree.RMDyadicSieveAggregation

end

section

namespace DedekindZetaZeroFree.RMRetainedAggregation
noncomputable section
open scoped NumberField BigOperators Classical
open ThetaBranch ThetaPhaseSeparation

variable {F : Type} [Field F] [NumberField F]

def branchNorm (A : SArithmeticData F) {h : A.Exterior}
    (i : RMSeparatedExpansion.Index A h) : ℝ :=
  rowNorm i.1.val.a i.2.val i.1.val.n

def cutoff (Z P D θ : ℝ) : ℝ :=
  8 * Real.rpow Z θ * D ^ 2 * P / Z

def retainedIndex (A : SArithmeticData F) (h : A.Exterior) (R₀ : ℝ) :
    Set (RMSeparatedExpansion.Index A h) :=
  {i | branchNorm A i ≤ R₀}

def retainedSummand (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (H : A.V → ℝ → ℂ)
    (h d : A.Exterior) (Z R₀ : ℝ) (i : RMSeparatedExpansion.Index A h) : ℂ :=
  if i ∈ retainedIndex A h R₀ then
    RMSeparatedExpansion.summand A G U σ ψ L H i.1.val d i.2 Z
  else 0

def retained (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (H : A.V → ℝ → ℂ)
    (h d : A.Exterior) (Z R₀ : ℝ) : ℂ :=
  ∑ᶠ i : RMSeparatedExpansion.Index A h,
    retainedSummand A G U σ ψ L H h d Z R₀ i

def rowDyad (A : SArithmeticData F) (h : A.Exterior) (D : ℝ) :
    Set (ExteriorSquarefreeIdeal A.cS) :=
  {d | D ≤ A.exteriorNorm d.val ∧ A.exteriorNorm d.val < 2 * D ∧
    d.val.val ⊔ h.val = ⊤}

def rowSquareMass (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (H : A.V → ℝ → ℂ)
    (h : A.Exterior) (Z D R₀ : ℝ) : ℝ :=
  ∑ᶠ d : rowDyad A h D,
    ‖retained A G U σ ψ L H h d.val.val Z R₀‖ ^ 2

def totalSquareMass (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (H : A.V → ℝ → ℂ)
    (Z P D R₀ : ℝ) : ℝ :=
  ∑ᶠ h : exteriorPowerfulDyad A.cS P,
    rowSquareMass A G U σ ψ L H h.val Z D R₀

private theorem frozen_ext (A : SArithmeticData F) (T S : Frozen A)
    (hh : T.h = S.h) (hf : T.f.val = S.f.val) (ha : T.a.val = S.a.val)
    (hn : T.n.val = S.n.val) (he : T.epsilon = S.epsilon) : T = S := by
  have hf' : T.f = S.f := Subtype.ext hf
  have ha' : T.a = S.a := Subtype.ext ha
  have hn' : T.n = S.n := Subtype.ext hn
  cases T
  cases S
  simp_all

theorem retainedIndex_finite (A : SArithmeticData F) (h : A.Exterior) (R₀ : ℝ) :
    (retainedIndex A h R₀).Finite := by
  letI := SArithmeticData.sunitSixthPowerQuotient_finite F A
  letI : Finite A.UnitQuotient := Finite.of_equiv (PowerQuotient A.Rˣ 6)
    (LocalFieldTheory.nthPowerQuotientEquivOfMulEquiv A.U A.Rˣ 6 A.unitEquiv).symm.toEquiv
  let encode : RMSeparatedExpansion.Index A h →
      Ideal (𝓞 F) × NonzeroIdeal F × NonzeroIdeal F × NonzeroIdeal F × A.UnitQuotient :=
    fun i => (i.1.val.f.val, ⟨i.1.val.a.val, i.1.val.a.property.1⟩,
      ⟨i.1.val.n.val, i.1.val.n.property.1⟩,
      ⟨i.2.val.val, i.2.val.property.1⟩, i.1.val.epsilon)
  apply Set.Finite.of_injOn (f := encode)
    (t := (↑(activeSquarefreeDivisors h.val) : Set (Ideal (𝓞 F))) ×ˢ
      normBoundedIdeals F R₀ ×ˢ normBoundedIdeals F R₀ ×ˢ
      normBoundedIdeals F R₀ ×ˢ Set.univ)
  · intro i hi
    have ha := idealNorm_ge_one i.1.val.a.val i.1.val.a.property.1
    have hn := idealNorm_ge_one i.1.val.n.val i.1.val.n.property.1
    have hc := idealNorm_ge_one i.2.val.val i.2.val.property.1
    have hn3 : 1 ≤ idealNorm i.1.val.n.val ^ 3 := by
      simpa using (one_le_pow₀ hn : 1 ≤ idealNorm i.1.val.n.val ^ 3)
    have hnn : idealNorm i.1.val.n.val ≤ idealNorm i.1.val.n.val ^ 3 := by
      calc idealNorm i.1.val.n.val = idealNorm i.1.val.n.val * 1 ^ 2 := by ring
           _ ≤ idealNorm i.1.val.n.val * idealNorm i.1.val.n.val ^ 2 := by gcongr
           _ = _ := by ring
    change idealNorm i.1.val.a.val * idealNorm i.2.val.val *
      idealNorm i.1.val.n.val ^ 3 ≤ R₀ at hi
    have hac : 1 ≤ idealNorm i.1.val.a.val * idealNorm i.2.val.val := by nlinarith
    have hab : idealNorm i.1.val.a.val ≤ R₀ := by nlinarith
    have hcb : idealNorm i.2.val.val ≤ R₀ := by nlinarith
    have hnb : idealNorm i.1.val.n.val ≤ R₀ := by nlinarith
    refine ⟨?_, hab, hnb, hcb, Set.mem_univ _⟩
    apply (mem_activeSquarefreeDivisors_iff h.val h.property.1 _).mpr
    exact ⟨i.1.val.f.property.1, i.1.val.f_squarefree,
      i.1.property ▸ i.1.val.f_divides_radical⟩
  · intro i _ j _ hij
    have hf := congrArg (fun x => x.1) hij
    have ha := congrArg (fun x => x.2.1.val) hij
    have hn := congrArg (fun x => x.2.2.1.val) hij
    have hc := congrArg (fun x => x.2.2.2.1.val) hij
    have he := congrArg (fun x => x.2.2.2.2) hij
    have hh : i.1.val.h = j.1.val.h := i.1.property.trans j.1.property.symm
    apply Prod.ext
    · exact Subtype.ext (frozen_ext A _ _ hh hf ha hn he)
    · exact Subtype.ext (Subtype.ext hc)
  · exact (Set.toFinite _).prod ((normBoundedIdeals_finite F R₀).prod
      ((normBoundedIdeals_finite F R₀).prod
        ((normBoundedIdeals_finite F R₀).prod (Set.finite_univ))))

theorem retainedSummand_finite_support (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (H : A.V → ℝ → ℂ)
    (h d : A.Exterior) (Z R₀ : ℝ) :
    (Function.support (retainedSummand A G U σ ψ L H h d Z R₀)).Finite := by
  apply (retainedIndex_finite A h R₀).subset
  intro i hi
  by_contra hn
  exact hi (by simp [retainedSummand, hn])

theorem retained_eq_tsum (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (H : A.V → ℝ → ℂ)
    (h d : A.Exterior) (Z R₀ : ℝ) :
    retained A G U σ ψ L H h d Z R₀ =
      ∑' i : RMSeparatedExpansion.Index A h,
        retainedSummand A G U σ ψ L H h d Z R₀ i := by
  exact (tsum_eq_finsum (retainedSummand_finite_support A G U σ ψ L H h d Z R₀)).symm

theorem retained_eq_zero_of_cutoff_lt_one (A : SArithmeticData F)
    (G : AllowedRecipe A) (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (H : A.V → ℝ → ℂ)
    (h d : A.Exterior) (Z R₀ : ℝ) (hR₀ : R₀ < 1) :
    retained A G U σ ψ L H h d Z R₀ = 0 := by
  have hzero : ∀ i : RMSeparatedExpansion.Index A h,
      retainedSummand A G U σ ψ L H h d Z R₀ i = 0 := by
    intro i
    have ha := idealNorm_ge_one i.1.val.a.val i.1.val.a.property.1
    have hn := idealNorm_ge_one i.1.val.n.val i.1.val.n.property.1
    have hc := idealNorm_ge_one i.2.val.val i.2.val.property.1
    have hi : 1 ≤ branchNorm A i := by
      unfold branchNorm rowNorm
      calc (1 : ℝ) = 1 * 1 * 1 ^ 3 := by norm_num
           _ ≤ _ := by gcongr
    have hi' : i ∉ retainedIndex A h R₀ := not_le.mpr (hR₀.trans_le hi)
    simp [retainedSummand, hi']
  simp [retained, hzero]

theorem rowDyad_finite (A : SArithmeticData F) (h : A.Exterior) (D : ℝ) :
    (rowDyad A h D).Finite := by
  let f : ExteriorSquarefreeIdeal A.cS → NonzeroIdeal F :=
    fun d => ⟨d.val.val, d.val.property.1⟩
  apply Set.Finite.of_injOn (f := f) (t := normBoundedIdeals F (2 * D))
  · intro d hd
    exact hd.2.1.le
  · intro d _ e _ hde
    exact Subtype.ext (Subtype.ext (congrArg (fun i : NonzeroIdeal F => i.val) hde))
  · exact normBoundedIdeals_finite F (2 * D)

theorem finiteMinkowski {I J : Type*} [Fintype I]
    (s : Finset J) (a : J → I → ℂ) :
    Real.sqrt (∑ i, ‖∑ j ∈ s, a j i‖ ^ 2) ≤
      ∑ j ∈ s, Real.sqrt (∑ i, ‖a j i‖ ^ 2) := by
  let v : J → EuclideanSpace ℂ I := fun j => WithLp.toLp 2 (a j)
  have he : (WithLp.toLp 2 (fun i => ∑ j ∈ s, a j i) : EuclideanSpace ℂ I) =
      ∑ j ∈ s, v j := by
    ext i
    simp [v]
  calc
    _ = ‖(WithLp.toLp 2 (fun i => ∑ j ∈ s, a j i) : EuclideanSpace ℂ I)‖ := by
      simpa only [PiLp.toLp_apply] using
        (EuclideanSpace.norm_eq (WithLp.toLp 2 (fun i => ∑ j ∈ s, a j i) :
          EuclideanSpace ℂ I)).symm
    _ = ‖∑ j ∈ s, v j‖ := congrArg norm he
    _ ≤ ∑ j ∈ s, ‖v j‖ := norm_sum_le _ _
    _ = _ := by simp only [v, EuclideanSpace.norm_eq, PiLp.toLp_apply]

theorem retained_eq_finite_sum (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (H : A.V → ℝ → ℂ)
    (h d : A.Exterior) (Z R : ℝ) :
    retained A G U σ ψ L H h d Z R =
      ∑ i ∈ (retainedIndex_finite A h R).toFinset,
        RMSeparatedExpansion.summand A G U σ ψ L H i.1.val d i.2 Z := by
  rw [retained, finsum_eq_sum_of_support_subset
    (s := (retainedIndex_finite A h R).toFinset)]
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Set.Finite.mem_toFinset] at hi
    simp [retainedSummand, hi]
  · intro i hi
    change i ∈ (retainedIndex_finite A h R).toFinset
    apply (retainedIndex_finite A h R).mem_toFinset.mpr
    by_contra hn
    exact hi (by simp [retainedSummand, hn])

theorem retained_eq_regrouped {J : Type*} (A : SArithmeticData F)
    (G : AllowedRecipe A) (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (H : A.V → ℝ → ℂ)
    (h d : A.Exterior) (Z R : ℝ) (g : RMSeparatedExpansion.Index A h → J) :
    retained A G U σ ψ L H h d Z R =
      ∑ j ∈ ((retainedIndex_finite A h R).toFinset.image g),
        ∑ i ∈ ((retainedIndex_finite A h R).toFinset.filter (fun i => g i = j)),
          RMSeparatedExpansion.summand A G U σ ψ L H i.1.val d i.2 Z := by
  rw [retained_eq_finite_sum]
  exact (Finset.sum_fiberwise_of_maps_to
    (fun i hi => Finset.mem_image_of_mem g hi) _).symm

theorem retained_l2_regrouped_triangle {J : Type*} (A : SArithmeticData F)
    (G : AllowedRecipe A) (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (H : A.V → ℝ → ℂ)
    (h : A.Exterior) (Z D R : ℝ) (g : RMSeparatedExpansion.Index A h → J) :
    Real.sqrt (rowSquareMass A G U σ ψ L H h Z D R) ≤
      ∑ j ∈ ((retainedIndex_finite A h R).toFinset.image g),
        Real.sqrt (∑ᶠ d : rowDyad A h D,
          ‖∑ i ∈ ((retainedIndex_finite A h R).toFinset.filter (fun i => g i = j)),
            RMSeparatedExpansion.summand A G U σ ψ L H i.1.val d.val.val i.2 Z‖ ^ 2) := by
  letI := (rowDyad_finite A h D).fintype
  simp only [rowSquareMass, finsum_eq_sum_of_fintype,
    retained_eq_regrouped (g := g)]
  exact finiteMinkowski _ _

theorem column_log_dyad (A : SArithmeticData F)
    (c : ExteriorSquarefreeIdeal A.cS) :
    (2 : ℝ) ^ Nat.log 2 (Ideal.absNorm c.val.val) ≤ A.exteriorNorm c.val ∧
      A.exteriorNorm c.val < 2 * (2 : ℝ) ^ Nat.log 2 (Ideal.absNorm c.val.val) := by
  have hc : Ideal.absNorm c.val.val ≠ 0 := by
    intro hc0
    exact c.val.property.1 (Ideal.absNorm_eq_zero_iff.mp hc0)
  change (2 : ℝ) ^ Nat.log 2 (Ideal.absNorm c.val.val) ≤ (Ideal.absNorm c.val.val : ℝ) ∧
    (Ideal.absNorm c.val.val : ℝ) < 2 * (2 : ℝ) ^ Nat.log 2 (Ideal.absNorm c.val.val)
  constructor
  · exact_mod_cast Nat.pow_log_le_self 2 hc
  · have hb := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Ideal.absNorm c.val.val)
    rw [pow_succ, mul_comm] at hb
    exact_mod_cast hb

theorem retained_column_norm_le (A : SArithmeticData F) {h : A.Exterior}
    (i : RMSeparatedExpansion.Index A h) (R : ℝ) (hi : i ∈ retainedIndex A h R) :
    A.exteriorNorm i.2.val ≤ R := by
  have ha := idealNorm_ge_one i.1.val.a.val i.1.val.a.property.1
  have hn := idealNorm_ge_one i.1.val.n.val i.1.val.n.property.1
  have hc := idealNorm_ge_one i.2.val.val i.2.val.property.1
  have hn3 : 1 ≤ idealNorm i.1.val.n.val ^ 3 := one_le_pow₀ hn
  change idealNorm i.1.val.a.val * idealNorm i.2.val.val *
    idealNorm i.1.val.n.val ^ 3 ≤ R at hi
  change idealNorm i.2.val.val ≤ R
  apply le_trans ?_ hi
  calc
    idealNorm i.2.val.val = 1 * idealNorm i.2.val.val * 1 := by ring
    _ ≤ idealNorm i.1.val.a.val * idealNorm i.2.val.val *
      idealNorm i.1.val.n.val ^ 3 := by gcongr

theorem retained_column_dyad_le (A : SArithmeticData F) {h : A.Exterior}
    (i : RMSeparatedExpansion.Index A h) (R : ℝ) (hi : i ∈ retainedIndex A h R) :
    (2 : ℝ) ^ Nat.log 2 (Ideal.absNorm i.2.val.val) ≤ R :=
  (column_log_dyad A i.2).1.trans (retained_column_norm_le A i R hi)

def frozenDyadKey (A : SArithmeticData F) (h : A.Exterior)
    (i : RMSeparatedExpansion.Index A h) : {T : Frozen A // T.h = h} × ℕ :=
  (i.1, Nat.log 2 (Ideal.absNorm i.2.val.val))

def QuadraticFamilyCompatibility (A : SArithmeticData F) (G : AllowedRecipe A)
    (σ : F →+* ℂ) (𝓕 : QuadraticHeckeFamily F A.cS) : Prop :=
  ∀ d c : ExteriorSquarefreeIdeal A.cS,
    (𝓕.χ c.val.val) d.val.val = quadraticPairing A G σ d.val c.val

theorem frozen_scalar_norm_bound (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (L : Fˣ →* ℂ) (hL : ∀ x : Fˣ, ‖L x‖ = 1) (T : Frozen A) :
    ‖omega A G U σ ψ L T / (A.exteriorNorm T.n : ℂ)‖ ≤
      betaIdeal (RMSeparatedExpansion.activeSupport A T) T.a.val /
        A.exteriorNorm T.n := by
  have hn := idealNorm_ge_one T.n.val T.n.property.1
  have hb := (RMSeparatedExpansion.factors_norm_le_betaIdeal
    A G U σ ψ hψ L hL T T.n T.n).1
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  exact div_le_div_of_nonneg_right hb (by linarith)

theorem sieve_majorant_mono (D C R b : ℝ) (hD : 0 ≤ D)
    (hC : 0 ≤ C) (hCR : C ≤ R) (hb : 0 ≤ b) :
    (D * C) ^ (b / 2) * Real.sqrt (D + C) ≤
      (D * R) ^ (b / 2) * Real.sqrt (D + R) := by
  have hR := hC.trans hCR
  apply mul_le_mul
  · exact Real.rpow_le_rpow (mul_nonneg hD hC)
      (mul_le_mul_of_nonneg_left hCR hD) (by positivity)
  · exact Real.sqrt_le_sqrt (by linarith)
  · exact Real.sqrt_nonneg _
  · exact Real.rpow_nonneg (mul_nonneg hD hR) _

theorem retained_l2_bound
    (A : SArithmeticData F) (G : AllowedRecipe A) (U : UnitRepresentatives A)
    (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (L : A.UnitQuotient → Fˣ →* ℂ)
    (hL : ∀ (u : A.UnitQuotient) (x : Fˣ), ‖L u x‖ = 1)
    (H : A.UnitQuotient → A.V → ℝ → ℂ)
    (hH : RMSeparatedExpansion.FiniteProfileFamily A H)
    (𝓕 : QuadraticHeckeFamily F A.cS)
    (h𝓕 : QuadraticFamilyCompatibility A G σ 𝓕)
    (b₁ b₂ : ℝ) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (u : A.UnitQuotient) (Z P D θ : ℝ),
        2 ≤ Z → 1 ≤ P → 1 ≤ D → 0 < θ →
        1 ≤ cutoff Z P D θ →
        ∀ h : A.Exterior, h ∈ exteriorPowerfulDyad A.cS P →
          Real.sqrt (rowSquareMass A G U σ ψ (L u) (H u) h Z D
            (cutoff Z P D θ)) ≤
          K * Real.rpow (A.exteriorNorm h) b₁ *
            Real.log (2 * cutoff Z P D θ) ^ 2 *
            Real.sqrt (D + cutoff Z P D θ) *
            Real.rpow (D * cutoff Z P D θ) (b₂ / 2) := by
  classical
  obtain ⟨K, hK, hblock⟩ := RMDyadicSieveAggregation.frozen_dyadic_block_bound
     A G U σ ψ hψ L hL H hH 𝓕 h𝓕 b₂ hb₂
  obtain ⟨M, hM, hweight⟩ := RMDyadicSieveAggregation.frozen_dyadic_weight_bound
    A b₁ hb₁
  refine ⟨K * M, mul_pos hK hM, ?_⟩
  intro u Z P D θ hZ hP hD hθ hR h hh
  letI : DecidableEq ({T : Frozen A // T.h = h} × ℕ) := Classical.decEq _
  let R := cutoff Z P D θ
  let s := (retainedIndex_finite A h R).toFinset
  let g := frozenDyadKey A h
  have hs (i) (hi : i ∈ s) : i ∈ retainedIndex A h R :=
    (retainedIndex_finite A h R).mem_toFinset.mp hi
  have hw := hweight h R s hR (fun i hi => hs i hi)
  have hw' : (∑ j ∈ s.image g,
      betaIdeal (RMSeparatedExpansion.activeSupport A j.1.val) j.1.val.a.val /
        A.exteriorNorm j.1.val.n) ≤
      M * (A.exteriorNorm h) ^ b₁ * Real.log (2 * R) ^ 2 := by
    apply le_trans (b := _) _ hw
    apply le_of_eq
    apply Finset.sum_congr
    · ext j
      simp only [Finset.mem_image, g, frozenDyadKey]
    · intro j hj
      rfl
  calc
    Real.sqrt (rowSquareMass A G U σ ψ (L u) (H u) h Z D R) ≤
        ∑ j ∈ s.image g,
          Real.sqrt (∑ᶠ d : rowDyad A h D,
            ‖∑ i ∈ s.filter (fun i => g i = j),
              RMSeparatedExpansion.summand A G U σ ψ (L u) (H u)
                i.1.val d.val.val i.2 Z‖ ^ 2) :=
      by simpa only [s] using
        (retained_l2_regrouped_triangle A G U σ ψ (L u) (H u) h Z D R g)
    _ ≤ ∑ j ∈ s.image g,
        K * (betaIdeal (RMSeparatedExpansion.activeSupport A j.1.val) j.1.val.a.val /
          A.exteriorNorm j.1.val.n) * (D * R) ^ (b₂ / 2) * Real.sqrt (D + R) := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp hj
      let C : ℝ := 2 ^ j.2
      have hC : 1 ≤ C := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hCR : C ≤ R := by
        have he : Nat.log 2 (Ideal.absNorm i.2.val.val) = j.2 :=
          congrArg Prod.snd hij
        simpa only [C, he] using retained_column_dyad_le A i R (hs i hi)
      have hslice : ∀ i ∈ s.filter (fun i => g i = j),
          i.1 = j.1 ∧ C ≤ A.exteriorNorm i.2.val ∧
            A.exteriorNorm i.2.val < 2 * C := by
        intro i hi
        have he := (Finset.mem_filter.mp hi).2
        have ht : i.1 = j.1 := congrArg Prod.fst he
        have hk : Nat.log 2 (Ideal.absNorm i.2.val.val) = j.2 :=
          congrArg Prod.snd he
        exact ⟨ht, by simpa only [C, hk] using (column_log_dyad A i.2).1,
          by simpa only [C, hk] using (column_log_dyad A i.2).2⟩
      have hb := hblock u h j.1 Z C D (s.filter (fun i => g i = j))
        (by linarith) hC hD hslice
      apply hb.trans
      have hscalar : 0 ≤ betaIdeal (RMSeparatedExpansion.activeSupport A j.1.val)
          j.1.val.a.val / A.exteriorNorm j.1.val.n :=
        (norm_nonneg _).trans (frozen_scalar_norm_bound A G U σ ψ hψ (L u) (hL u) j.1.val)
      calc
        K * (betaIdeal (RMSeparatedExpansion.activeSupport A j.1.val) j.1.val.a.val /
            A.exteriorNorm j.1.val.n) * (D * C) ^ (b₂ / 2) * Real.sqrt (D + C) =
          (K * (betaIdeal (RMSeparatedExpansion.activeSupport A j.1.val) j.1.val.a.val /
            A.exteriorNorm j.1.val.n)) *
              ((D * C) ^ (b₂ / 2) * Real.sqrt (D + C)) := by ring
        _ ≤ (K * (betaIdeal (RMSeparatedExpansion.activeSupport A j.1.val) j.1.val.a.val /
            A.exteriorNorm j.1.val.n)) *
              ((D * R) ^ (b₂ / 2) * Real.sqrt (D + R)) :=
          mul_le_mul_of_nonneg_left
            (sieve_majorant_mono D C R b₂ (by linarith) (by linarith) hCR hb₂.le)
            (mul_nonneg hK.le hscalar)
        _ = _ := by ring
    _ = K * (∑ j ∈ s.image g,
        betaIdeal (RMSeparatedExpansion.activeSupport A j.1.val) j.1.val.a.val /
          A.exteriorNorm j.1.val.n) * (D * R) ^ (b₂ / 2) * Real.sqrt (D + R) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
    _ ≤ K * (M * (A.exteriorNorm h) ^ b₁ * Real.log (2 * R) ^ 2) *
        (D * R) ^ (b₂ / 2) * Real.sqrt (D + R) := by
      gcongr
    _ = (K * M) * (A.exteriorNorm h) ^ b₁ * Real.log (2 * R) ^ 2 *
        Real.sqrt (D + R) * (D * R) ^ (b₂ / 2) := by ring

private theorem bound_square (K P D R b₁ b₂ : ℝ)
    (hP : 0 < P) (hD : 0 < D) (hR : 0 < R) :
    (K * (2 * P) ^ b₁ * Real.log (2 * R) ^ 2 * Real.sqrt (D + R) *
      (D * R) ^ (b₂ / 2)) ^ 2 =
      K ^ 2 * (2 * P) ^ (2 * b₁) * Real.log (2 * R) ^ 4 *
        (D + R) * (D * R) ^ b₂ := by
  simp only [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 2 * P),
    ← Real.rpow_mul_natCast (by positivity : 0 ≤ D * R),
    Real.sq_sqrt (by positivity : 0 ≤ D + R)]
  convert rfl using 1 <;> ring

theorem retained_total_square_bound
    (A : SArithmeticData F) (G : AllowedRecipe A) (U : UnitRepresentatives A)
    (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (L : A.UnitQuotient → Fˣ →* ℂ)
    (hL : ∀ (u : A.UnitQuotient) (x : Fˣ), ‖L u x‖ = 1)
    (H : A.UnitQuotient → A.V → ℝ → ℂ)
    (hH : RMSeparatedExpansion.FiniteProfileFamily A H)
    (𝓕 : QuadraticHeckeFamily F A.cS)
    (h𝓕 : QuadraticFamilyCompatibility A G σ 𝓕)
    (b₁ b₂ : ℝ) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    ∃ K' : ℝ, 0 < K' ∧
      ∀ (u : A.UnitQuotient) (Z P D θ : ℝ),
        2 ≤ Z → 1 ≤ P → 1 ≤ D → 0 < θ →
        1 ≤ cutoff Z P D θ →
        totalSquareMass A G U σ ψ (L u) (H u) Z P D (cutoff Z P D θ) ≤
          K' * Real.rpow P (1 / 2 + 2 * b₁) *
            Real.log (2 * cutoff Z P D θ) ^ 4 *
            (D + cutoff Z P D θ) * Real.rpow (D * cutoff Z P D θ) b₂ := by
  obtain ⟨K, hK, hb⟩ := retained_l2_bound A G U σ ψ hψ L hL H hH 𝓕 h𝓕
    b₁ b₂ hb₁ hb₂
  obtain ⟨C, hC, hc⟩ := exterior_powerful_dyad_count_bound F
  refine ⟨C * K ^ 2 * Real.rpow 2 (2 * b₁),
    mul_pos (mul_pos hC (sq_pos_of_pos hK)) (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro u Z P D θ hZ hP hD hθ hR
  let R := cutoff Z P D θ
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hPp : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hDp : 0 < D := lt_of_lt_of_le zero_lt_one hD
  let M := K ^ 2 * (2 * P) ^ (2 * b₁) * Real.log (2 * R) ^ 4 *
    (D + R) * (D * R) ^ b₂
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hrow (h : exteriorPowerfulDyad A.cS P) :
      rowSquareMass A G U σ ψ (L u) (H u) h.val Z D R ≤ M := by
    have hbound := hb u Z P D θ hZ hP hD hθ hR h.val h.property
    have hnorm : (A.exteriorNorm h.val) ^ b₁ ≤ (2 * P) ^ b₁ :=
      Real.rpow_le_rpow (by have := idealNorm_ge_one h.val.val h.val.property.1; linarith)
        h.property.2.2.le hb₁.le
    have hlog : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
    have hb' : Real.sqrt (rowSquareMass A G U σ ψ (L u) (H u) h.val Z D R) ≤
        K * (2 * P) ^ b₁ * Real.log (2 * R) ^ 2 * Real.sqrt (D + R) *
          (D * R) ^ (b₂ / 2) := by
      change Real.sqrt (rowSquareMass A G U σ ψ (L u) (H u) h.val Z D R) ≤
        K * (A.exteriorNorm h.val) ^ b₁ * Real.log (2 * R) ^ 2 *
          Real.sqrt (D + R) * (D * R) ^ (b₂ / 2) at hbound
      apply hbound.trans
      gcongr
    have hmass : 0 ≤ rowSquareMass A G U σ ψ (L u) (H u) h.val Z D R :=
      finsum_nonneg (fun _ => sq_nonneg _)
    have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr hb'
    rw [Real.sq_sqrt hmass, bound_square K P D R b₁ b₂ hPp hDp hRp] at hsq
    exact hsq
  letI := (exteriorPowerfulDyad_finite A.cS P).fintype
  have hcard : (Fintype.card (exteriorPowerfulDyad A.cS P) : ℝ) ≤ C * Real.sqrt P := by
    simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using
      hc A.cS A.cS_ne_zero P hP
  calc
    totalSquareMass A G U σ ψ (L u) (H u) Z P D R =
        ∑ h : exteriorPowerfulDyad A.cS P,
          rowSquareMass A G U σ ψ (L u) (H u) h.val Z D R :=
      finsum_eq_sum_of_fintype _
    _ ≤ ∑ _h : exteriorPowerfulDyad A.cS P, M := Finset.sum_le_sum (fun h _ => hrow h)
    _ = (Fintype.card (exteriorPowerfulDyad A.cS P) : ℝ) * M := by
      simp [nsmul_eq_mul]
    _ ≤ (C * Real.sqrt P) * M := mul_le_mul_of_nonneg_right hcard hM
    _ = C * K ^ 2 * Real.rpow 2 (2 * b₁) * Real.rpow P (1 / 2 + 2 * b₁) *
        Real.log (2 * R) ^ 4 * (D + R) * Real.rpow (D * R) b₂ := by
      dsimp [M]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hPp.le,
        Real.sqrt_eq_rpow, Real.rpow_add hPp]
      ring

end
end DedekindZetaZeroFree.RMRetainedAggregation

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Reflected.BoundedNormExpansionBounds
section







section

namespace DedekindZetaZeroFree.RepresentationTheory.RMParameterAbsorption
noncomputable section
open scoped NumberField BigOperators Classical
open ThetaBranch RMSeparatedExpansion

variable {F : Type} [Field F] [NumberField F]

private theorem idealSymbol_norm_le_one (A : SArithmeticData F) (σ : F →+* ℂ)
    (I : A.Exterior) (x : Fˣ) : ‖ThetaPhaseSeparation.idealSymbol A σ I x‖ ≤ 1 := by
  unfold ThetaPhaseSeparation.idealSymbol
  rw [norm_prod]
  apply Finset.prod_le_one₀
  · intro p _; exact norm_nonneg _
  · intro p _
    unfold symbol
    let q := supportPrime A I p
    let χ := residueCharacter A σ q
    let a := unitResidue q.val x
    change ‖χ a‖ ≤ 1
    by_cases ha : a = 0
    · simp [ha, MulChar.map_zero]
    · letI : Fintype (DHCubic.Residue F q.val) := Fintype.ofFinite _
      have hn := Complex.norm_eq_one_of_mem_rootsOfUnity
        (χ.apply_mem_rootsOfUnity (Units.mk0 a ha))
      simpa using hn.le

private theorem separatedCoefficient_norm_bound
    (A : SArithmeticData F) (G : AllowedRecipe A) (U : UnitRepresentatives A)
    (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (L : Fˣ →* ℂ) (hL : ∀ x, ‖L x‖ = 1)
    (T : ThetaPhaseSeparation.Frozen A) (d c : A.Exterior) :
    ‖ThetaPhaseSeparation.separatedCoefficient A G U σ ψ L T d c‖ ≤
      betaIdeal (activeSupport A T) T.a.val /
        (Real.sqrt (A.exteriorNorm c) * A.exteriorNorm T.n) := by
  have hc : 0 < A.exteriorNorm c := lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ c.property.1)
  have hn : 0 < A.exteriorNorm T.n := lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ T.n.property.1)
  have hbeta : 0 ≤ betaIdeal (activeSupport A T) T.a.val := by
    have h := factors_norm_le_betaIdeal A G U σ ψ hψ L hL T d c
    exact (norm_nonneg _).trans h.1
  have hf := factors_norm_le_betaIdeal A G U σ ψ hψ L hL T d c
  have hs := idealSymbol_norm_le_one A σ d (G.generator c)
  rw [separatedCoefficient_support A G U σ ψ L T d c]
  split_ifs
  · simp only [norm_div, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hn, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ ≤ betaIdeal (activeSupport A T) T.a.val * 1 * 1 * 1 ^ 3 := by
        gcongr
        · exact hf.1
        · exact hf.2.1
        · exact hf.2.2
      _ = _ := by ring
  · simp only [norm_zero]
    positivity

private theorem summand_positiveRowWeight_bound
    (A : SArithmeticData F) (G : AllowedRecipe A) (U : UnitRepresentatives A)
    (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (L : Fˣ →* ℂ) (hL : ∀ x, ‖L x‖ = 1)
    (H : A.V → ℝ → ℂ) (K : ℝ) (hK : 0 < K)
    (hH : ∀ v x, 0 < x → ‖H v x‖ ≤ K / x)
    (T : ThetaPhaseSeparation.Frozen A) (d : A.Exterior)
    (c : ExteriorSquarefreeIdeal A.cS) (Z : ℝ) (hZ : 0 < Z) :
    ‖summand A G U σ ψ L H T d c Z‖ ≤
      (K * (A.exteriorNorm d ^ 2 * A.exteriorNorm T.f ^ 2) / Z) *
        positiveRowWeight (activeSupport A T) 1
          (⟨T.a, T.a_supported⟩, c, T.n) := by
  have ha : 0 < A.exteriorNorm T.a :=
    lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ T.a.property.1)
  have hc : 0 < A.exteriorNorm c.val :=
    lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ c.val.property.1)
  have hn : 0 < A.exteriorNorm T.n :=
    lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ T.n.property.1)
  have hd : 0 < A.exteriorNorm d :=
    lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ d.property.1)
  have hf : 0 < A.exteriorNorm T.f :=
    lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ T.f.property.1)
  have hx : 0 < ThetaPhaseSeparation.profileArgument A T d c.val Z := by
    unfold ThetaPhaseSeparation.profileArgument; positivity
  have hcoeff := separatedCoefficient_norm_bound A G U σ ψ hψ L hL T d c.val
  have hb : 0 ≤ betaIdeal (activeSupport A T) T.a.val :=
    (norm_nonneg _).trans (factors_norm_le_betaIdeal A G U σ ψ hψ L hL T d c.val).1
  have hprofile := hH (termClass A G U T d c.val)
    (ThetaPhaseSeparation.profileArgument A T d c.val Z) hx
  unfold summand
  rw [norm_mul]
  calc
    _ ≤ (betaIdeal (activeSupport A T) T.a.val /
        (Real.sqrt (A.exteriorNorm c.val) * A.exteriorNorm T.n)) *
        (K / ThetaPhaseSeparation.profileArgument A T d c.val Z) := by
      exact mul_le_mul hcoeff hprofile (norm_nonneg _) (by positivity)
    _ = _ := by
      unfold positiveRowWeight ThetaPhaseSeparation.profileArgument rowNorm
      change _ = (K * (A.exteriorNorm d ^ 2 * A.exteriorNorm T.f ^ 2) / Z) *
        (betaIdeal (activeSupport A T) T.a.val *
          (A.exteriorNorm T.a * A.exteriorNorm c.val * A.exteriorNorm T.n ^ 3) ^ (-1 : ℝ) /
          (Real.sqrt (A.exteriorNorm c.val) * A.exteriorNorm T.n))
      rw [Real.rpow_neg_one]
      have hsc : 0 < Real.sqrt (A.exteriorNorm c.val) := Real.sqrt_pos.mpr hc
      field_simp

 abbrev CompactMajorantIndex (A : SArithmeticData F) (h : A.Exterior) :=
  (f : {f : ExteriorSquarefreeIdeal A.cS //
      f.val.val ∈ activeSquarefreeDivisors h.val}) ×
    (A.UnitQuotient × PositiveRowIndex f.val)

 def compactMajorantIndexMap (A : SArithmeticData F) (h : A.Exterior) :
    Index A h → CompactMajorantIndex A h := fun i =>
  ⟨⟨activeSupport A i.1.val,
      (mem_activeSquarefreeDivisors_iff h.val h.property.1 _).mpr
        ⟨i.1.val.f.property.1, i.1.val.f_squarefree,
          by simpa only [activeSupport, i.1.property] using i.1.val.f_divides_radical⟩⟩,
    i.1.val.epsilon, ⟨i.1.val.a, i.1.val.a_supported⟩, i.2, i.1.val.n⟩

private theorem compactMajorantIndexMap_injective (A : SArithmeticData F) (h : A.Exterior) :
    Function.Injective (compactMajorantIndexMap A h) := by
  intro i j hij
  have hf : i.1.val.f = j.1.val.f := by
    have hh := congrArg (fun k : CompactMajorantIndex A h => k.1.val.val) hij
    exact hh
  have he : i.1.val.epsilon = j.1.val.epsilon := by
    have hh := congrArg (fun k : CompactMajorantIndex A h => k.2.1) hij
    exact hh
  have ha : i.1.val.a = j.1.val.a := by
    have hh := congrArg (fun k : CompactMajorantIndex A h => k.2.2.1.val) hij
    exact hh
  have hc : i.2 = j.2 := by
    have hh := congrArg (fun k : CompactMajorantIndex A h => k.2.2.2.1) hij
    exact hh
  have hn : i.1.val.n = j.1.val.n := by
    have hh := congrArg (fun k : CompactMajorantIndex A h => k.2.2.2.2) hij
    exact hh
  have hh : i.1.val.h = j.1.val.h := i.1.property.trans j.1.property.symm
  have hT : i.1.val = j.1.val := by
    generalize hi : i.1.val = Ti at hf he ha hn hh ⊢
    generalize hj : j.1.val = Tj at hf he ha hn hh ⊢
    cases Ti
    cases Tj
    simp_all
  exact Prod.ext (Subtype.ext hT) hc

private theorem positiveRowWeight_nonneg {A : SArithmeticData F} (f : ExteriorSquarefreeIdeal A.cS)
    (x : PositiveRowIndex f) : 0 ≤ positiveRowWeight f 1 x := by
  have hb := betaIdealTerm_nonneg f 0 (by norm_num) x.1
  simp only [betaIdealTerm, neg_zero] at hb
  change 0 ≤ betaIdeal f x.1.val.val * (idealNorm x.1.val.val) ^ (0 : ℝ) at hb
  simp only [Real.rpow_zero, mul_one] at hb
  unfold positiveRowWeight
  have ha := idealNorm_ge_one _ x.1.val.property.1
  have hc := idealNorm_ge_one _ x.2.1.val.property.1
  have hn := idealNorm_ge_one _ x.2.2.property.1
  unfold rowNorm
  apply div_nonneg
  · exact mul_nonneg hb (Real.rpow_nonneg (by positivity) _)
  · positivity

private theorem unitQuotient_finite (A : SArithmeticData F) : Finite A.UnitQuotient := by
  letI := SArithmeticData.sunitSixthPowerQuotient_finite F A
  exact Finite.of_equiv (PowerQuotient A.Rˣ 6)
    (LocalFieldTheory.nthPowerQuotientEquivOfMulEquiv A.U A.Rˣ 6 A.unitEquiv).symm.toEquiv

private theorem compactActive_finite (A : SArithmeticData F) (h : A.Exterior) :
    Finite {f : ExteriorSquarefreeIdeal A.cS //
      f.val.val ∈ activeSquarefreeDivisors h.val} := by
  let e : {f : ExteriorSquarefreeIdeal A.cS // f.val.val ∈ activeSquarefreeDivisors h.val} →
      {f : Ideal (𝓞 F) // f ∈ activeSquarefreeDivisors h.val} :=
    fun f => ⟨f.val.val.val, f.property⟩
  have he : Function.Injective e := by
    intro f g hh
    have hv : f.val.val.val = g.val.val.val := congrArg (fun k => k.val) hh
    exact Subtype.ext (Subtype.ext (Subtype.ext hv))
  exact Finite.of_injective e he

set_option maxHeartbeats 1200000 in

private theorem compactWeightedMajorant_summable (A : SArithmeticData F) (h : A.Exterior) :
    Summable (fun k : CompactMajorantIndex A h =>
      A.exteriorNorm k.1.val.val ^ 2 * positiveRowWeight k.1.val 1 k.2.2) := by
  letI := unitQuotient_finite A
  letI := Fintype.ofFinite A.UnitQuotient
  let T := {f : ExteriorSquarefreeIdeal A.cS // f.val.val ∈ activeSquarefreeDivisors h.val}
  letI : Finite T := compactActive_finite A h
  letI : Fintype T := Fintype.ofFinite _
  let W : (f : T) → (A.UnitQuotient × PositiveRowIndex f.val) → ℝ :=
    fun f k => A.exteriorNorm f.val.val ^ 2 * positiveRowWeight f.val 1 k.2
  have hw : ∀ f k, 0 ≤ W f k := fun f k =>
    mul_nonneg (sq_nonneg _) (positiveRowWeight_nonneg (A := A) f.val k.2)
  have hf : ∀ f, Summable (W f) := by
    intro f
    have hs := (positiveRowWeight_summable_le f.val 1 (by norm_num)).1
    have hs' := hs.mul_left (A.exteriorNorm f.val.val ^ 2)
    exact (summable_prod_of_nonneg (hw f)).2
      ⟨fun _ => hs', (hasSum_fintype _).summable⟩
  have he : Summable (fun k : (f : T) × (A.UnitQuotient × PositiveRowIndex f.val) => W k.1 k.2) := by
    apply (summable_sigma_of_nonneg (f := fun k : (f : T) × (A.UnitQuotient × PositiveRowIndex f.val) => W k.1 k.2)
      (fun k => hw k.1 k.2)).2
    exact ⟨hf, (hasSum_fintype _).summable⟩
  simpa only [T, W, CompactMajorantIndex] using he

 def compactRowMajorant (A : SArithmeticData F) (h : A.Exterior) : ℝ :=
  ∑' k : CompactMajorantIndex A h,
    A.exteriorNorm k.1.val.val ^ 2 * positiveRowWeight k.1.val 1 k.2.2

 private theorem compactRowMajorant_nonneg (A : SArithmeticData F) (h : A.Exterior) :
    0 ≤ compactRowMajorant A h :=
  tsum_nonneg (fun k => mul_nonneg (sq_nonneg _) (positiveRowWeight_nonneg (A := A) k.1.val k.2.2))

private theorem expansion_compactRowMajorant_bound
    (A : SArithmeticData F) (G : AllowedRecipe A) (U : UnitRepresentatives A)
    (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (L : Fˣ →* ℂ) (hL : ∀ x, ‖L x‖ = 1)
    (H : A.V → ℝ → ℂ) (K : ℝ) (hK : 0 < K)
    (hH : ∀ v x, 0 < x → ‖H v x‖ ≤ K / x)
    (h d : A.Exterior) (Z : ℝ) (hZ : 0 < Z) :
    ‖expansion A G U σ ψ L H h d Z‖ ≤
      (K * A.exteriorNorm d ^ 2 / Z) * compactRowMajorant A h := by
  let W : CompactMajorantIndex A h → ℝ := fun k =>
    A.exteriorNorm k.1.val.val ^ 2 * positiveRowWeight k.1.val 1 k.2.2
  let c : ℝ := K * A.exteriorNorm d ^ 2 / Z
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hW : Summable W := compactWeightedMajorant_summable A h
  have hW0 : ∀ k, 0 ≤ W k := fun k =>
    mul_nonneg (sq_nonneg _) (positiveRowWeight_nonneg (A := A) k.1.val k.2.2)
  let e := compactMajorantIndexMap A h
  have he : Function.Injective e := compactMajorantIndexMap_injective A h
  have hs := (hW.comp_injective he).mul_left c
  have hb : ∀ i : Index A h,
      ‖summand A G U σ ψ L H i.1.val d i.2 Z‖ ≤ c * W (e i) := by
    intro i
    have hi := summand_positiveRowWeight_bound A G U σ ψ hψ L hL H K hK hH i.1.val d i.2 Z hZ
    convert hi using 1 <;> dsimp [c, W, e, compactMajorantIndexMap, activeSupport] <;> ring
  have hn : Summable (fun i : Index A h => ‖summand A G U σ ψ L H i.1.val d i.2 Z‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs
  unfold expansion
  calc
    _ ≤ ∑' i : Index A h, ‖summand A G U σ ψ L H i.1.val d i.2 Z‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' i : Index A h, c * W (e i) := hn.tsum_le_tsum hb hs
    _ ≤ ∑' k, c * W k := tsum_comp_le_tsum_of_inj (hW.mul_left c)
      (fun k => mul_nonneg hc (hW0 k)) he
    _ = _ := by rw [tsum_mul_left]; rfl

theorem bounded_norm_expansion
    (A : SArithmeticData F) (G : AllowedRecipe A) (U : UnitRepresentatives A)
    (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (L : A.UnitQuotient → Fˣ →* ℂ)
    (hL : ∀ (u : A.UnitQuotient) (x : Fˣ), ‖L u x‖ = 1)
    (H : A.UnitQuotient → A.V → ℝ → ℂ)
    (Kprofile : ℝ) (hKprofile : 0 < Kprofile)
    (hH : ∀ u v x, 0 < x → ‖H u v x‖ ≤ Kprofile / x)
    (X : ℝ) (hX : 0 < X) :
    ∃ B : ℝ, 0 < B ∧ ∀ (Z : ℝ), 1 ≤ Z →
      ∀ (u : A.UnitQuotient) (h d : A.Exterior),
        A.exteriorNorm h ≤ X → A.exteriorNorm d ≤ X →
        ‖expansion A G U σ ψ (L u) (H u) h d Z‖ ≤ B := by
  let e : A.Exterior → NonzeroIdeal F := fun I => ⟨I.val, I.property.1⟩
  have he : Function.Injective e := by
    intro I J h
    exact Subtype.ext (congrArg (fun k : NonzeroIdeal F => k.val) h)
  have hs : {h : A.Exterior | A.exteriorNorm h ≤ X}.Finite := by
    exact (normBoundedIdeals_finite F X).preimage he.injOn
  let s : Finset A.Exterior := hs.toFinset
  let C : ℝ := ∑ h ∈ s, compactRowMajorant A h
  have hC : 0 ≤ C := Finset.sum_nonneg (fun h _ => compactRowMajorant_nonneg A h)
  refine ⟨1 + Kprofile * X ^ 2 * C, by positivity, ?_⟩
  intro Z hZ u h d hh hd
  have hZ0 : 0 < Z := lt_of_lt_of_le zero_lt_one hZ
  have hd0 : 0 ≤ A.exteriorNorm d :=
    zero_le_one.trans (idealNorm_ge_one _ d.property.1)
  have hr : compactRowMajorant A h ≤ C := by
    exact Finset.single_le_sum (fun k _ => compactRowMajorant_nonneg A k)
      (hs.mem_toFinset.mpr hh)
  have hc : Kprofile * A.exteriorNorm d ^ 2 / Z ≤ Kprofile * X ^ 2 := by
    calc
      _ ≤ Kprofile * A.exteriorNorm d ^ 2 := div_le_self (by positivity) hZ
      _ ≤ Kprofile * X ^ 2 := by gcongr
  have hb := expansion_compactRowMajorant_bound A G U σ ψ hψ
    (L u) (hL u) (H u) Kprofile hKprofile (hH u) h d Z hZ0
  calc
    _ ≤ (Kprofile * A.exteriorNorm d ^ 2 / Z) * compactRowMajorant A h := hb
    _ ≤ Kprofile * X ^ 2 * C :=
      mul_le_mul hc hr (compactRowMajorant_nonneg A h) (by positivity)
    _ ≤ 1 + Kprofile * X ^ 2 * C := by linarith

end
end DedekindZetaZeroFree.RepresentationTheory.RMParameterAbsorption

end

section

namespace DedekindZetaZeroFree.RMParameterAbsorption
noncomputable section
open scoped NumberField BigOperators Classical
open ThetaBranch RMSeparatedExpansion

theorem scalar_parameter_absorption (M Cstar ε : ℝ)
    (hM : 1 < M) (hCstar : 0 < Cstar) (hε : 0 < ε) :
    ∃ θ b₁ b₂ b₃ b decayOrder K : ℝ,
      0 < θ ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧ 0 < b ∧
      1 < decayOrder ∧ 0 < K ∧
      θ + 2 * M * b₁ + (3 * M - 1 + θ) * b₂ + b₃ < ε ∧
      2 * M * b + 4 * M - 2 - 2 * θ * (decayOrder - 1) < ε ∧
      ∀ (Z P D : ℝ), 2 ≤ Z → 1 ≤ P → 1 ≤ D →
        P * D ≤ Cstar * Real.rpow Z M →
        (let R₀ := RMTailCutoff.threshold Z P D θ
         (1 ≤ R₀ →
           Real.rpow P ((1 / 2 : ℝ) + 2 * b₁) *
               Real.log (2 * R₀) ^ 4 * (D + R₀) * Real.rpow (D * R₀) b₂ ≤
             K * Real.rpow Z ε * Real.sqrt P * (D + D ^ 2 * P / Z)) ∧
         Real.rpow P ((1 / 2 : ℝ) + 2 * b) * D *
             (RMTailCutoff.length Z P D) ^ 2 *
             Real.rpow (RMTailCutoff.gain Z P D θ) (-2 * (decayOrder - 1)) ≤
           K * Real.rpow Z ε * Real.sqrt P * D) := by
  let t : ℝ := min (1 / 10) (ε / (100 * (M + 1) ^ 2))
  have ht : 0 < t := by
    dsimp [t]
    apply lt_min (by norm_num) (div_pos hε (by positivity))
  have ht1 : t ≤ 1 / 10 := min_le_left _ _
  have hte : 100 * t * (M + 1) ^ 2 ≤ ε := by
    have hden : 0 < 100 * (M + 1) ^ 2 := by positivity
    have hh : t ≤ ε / (100 * (M + 1) ^ 2) := min_le_right _ _
    apply (le_div_iff₀ hden).mp at hh
    nlinarith
  let t₃ : ℝ := 4 * (2 * M + t) * t
  have ht₃ : 0 < t₃ := by dsimp [t₃]; positivity
  let B : ℝ := 1 + (2 * M * t + 4 * M + 1) / (2 * t)
  have hB : 1 < B := by
    dsimp [B]
    have : 0 < (2 * M * t + 4 * M + 1) / (2 * t) := by positivity
    linarith
  have halloc : t + 2 * M * t + (3 * M - 1 + t) * t + t₃ < ε := by
    have ht2 : 0 ≤ t := ht.le
    have hm : 0 ≤ M := by linarith
    dsimp [t₃]
    nlinarith [mul_nonneg ht2 (sq_nonneg (M + 1)),
      mul_nonneg ht2 (sq_nonneg (M - 1)), sq_nonneg (M - 1)]
  have htail : 2 * M * t + 4 * M - 2 - 2 * t * (B - 1) < ε := by
    have heq : 2 * t * (B - 1) = 2 * M * t + 4 * M + 1 := by
      dsimp [B]
      field_simp
      ring
    rw [heq]
    linarith
  let C : ℝ := max Cstar 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let cL : ℝ := 8 * C ^ 2
  let cD : ℝ := 8 * C ^ 3
  let cP : ℝ := C ^ (2 * t)
  let cLog : ℝ := (2 * cL) ^ t / t
  let K₁ : ℝ := cP * cLog ^ 4 * 8 * cD ^ t
  let K₂ : ℝ := cP * cL ^ 2
  have hcL : 0 < cL := by dsimp [cL]; positivity
  have hcD : 0 < cD := by dsimp [cD]; positivity
  have hcP : 0 < cP := Real.rpow_pos_of_pos hC _
  have hcLog : 0 < cLog := div_pos (Real.rpow_pos_of_pos (by positivity) _) ht
  have hK₁ : 0 < K₁ := by dsimp [K₁]; positivity
  have hK₂ : 0 < K₂ := by dsimp [K₂]; positivity
  refine ⟨t, t, t, t₃, t, B, K₁ + K₂, ht, ht, ht, ht₃, ht, hB,
    add_pos hK₁ hK₂, halloc, htail, ?_⟩
  intro Z P D hZ hP hD hPD
  have hZ0 : 0 < Z := by linarith
  have hZ1 : 1 ≤ Z := by linarith
  have hP0 : 0 < P := by linarith
  have hD0 : 0 < D := by linarith
  have hzM : 0 < Z ^ M := Real.rpow_pos_of_pos hZ0 _
  have hrange : P * D ≤ C * Z ^ M :=
    hPD.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hzM.le)
  have hPu : P ≤ C * Z ^ M := (le_mul_of_one_le_right hP0.le hD).trans hrange
  have hDu : D ≤ C * Z ^ M := (le_mul_of_one_le_left hD0.le hP).trans hrange
  have hlen : RMTailCutoff.length Z P D ≤ cL * Z ^ (2 * M) := by
    unfold RMTailCutoff.length
    calc
      _ ≤ 8 * D ^ 2 * P := div_le_self (by positivity) hZ1
      _ = 8 * D * (P * D) := by ring
      _ ≤ 8 * (C * Z ^ M) * (C * Z ^ M) := by gcongr
      _ = cL * Z ^ (2 * M) := by
        dsimp [cL]
        rw [show 2 * M = M + M by ring, Real.rpow_add hZ0]
        ring
  have hlen0 : 0 < RMTailCutoff.length Z P D := by
    unfold RMTailCutoff.length; positivity
  have hr : RMTailCutoff.threshold Z P D t ≤ cL * Z ^ (2 * M + t) := by
    unfold RMTailCutoff.threshold
    calc
      _ ≤ Z ^ t * (cL * Z ^ (2 * M)) := by gcongr
      _ = _ := by rw [Real.rpow_add hZ0]; ring
  have hr0 : 0 < RMTailCutoff.threshold Z P D t := by
    unfold RMTailCutoff.threshold; positivity
  have hdr : D * RMTailCutoff.threshold Z P D t ≤ cD * Z ^ (3 * M + t) := by
    calc
      _ ≤ (C * Z ^ M) * (cL * Z ^ (2 * M + t)) := by
        gcongr
      _ = _ := by
        dsimp [cD, cL]
        rw [show 3 * M + t = M + (2 * M + t) by ring]
        simp only [Real.rpow_add hZ0]
        ring
  have hpw : P ^ (2 * t) ≤ cP * Z ^ (2 * M * t) := by
    calc
      _ ≤ (C * Z ^ M) ^ (2 * t) := Real.rpow_le_rpow hP0.le hPu (by positivity)
      _ = _ := by
        rw [Real.mul_rpow hC.le (Real.rpow_nonneg hZ0.le _), ← Real.rpow_mul hZ0.le]
        dsimp [cP]; congr 2; ring
  have hsqrt : Real.rpow P ((1 / 2 : ℝ) + 2 * t) = Real.sqrt P * P ^ (2 * t) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_add hP0 _ _
  constructor
  · intro hR
    have hr0 : 0 < RMTailCutoff.threshold Z P D t := by
      unfold RMTailCutoff.threshold; positivity
    have hlog0 : 0 ≤ Real.log (2 * RMTailCutoff.threshold Z P D t) :=
      Real.log_nonneg (by linarith)
    have hlog : Real.log (2 * RMTailCutoff.threshold Z P D t) ≤
        cLog * Z ^ ((2 * M + t) * t) := by
      calc
        _ ≤ (2 * RMTailCutoff.threshold Z P D t) ^ t / t :=
          Real.log_le_rpow_div (by positivity) ht
        _ ≤ (2 * (cL * Z ^ (2 * M + t))) ^ t / t := by gcongr
        _ = _ := by
          rw [show 2 * (cL * Z ^ (2 * M + t)) = (2 * cL) * Z ^ (2 * M + t) by ring,
            Real.mul_rpow (by positivity : 0 ≤ 2 * cL) (Real.rpow_nonneg hZ0.le _),
            ← Real.rpow_mul hZ0.le]
          dsimp [cLog]; ring
    have hsum : D + RMTailCutoff.threshold Z P D t ≤
        8 * Z ^ t * (D + D ^ 2 * P / Z) := by
      have hzt : 1 ≤ Z ^ t := Real.one_le_rpow hZ1 ht.le
      unfold RMTailCutoff.threshold RMTailCutoff.length
      have hq : 0 ≤ D ^ 2 * P / Z := by positivity
      have hdzt := mul_le_mul_of_nonneg_left hzt hD0.le
      have heq : Z ^ t * (8 * D ^ 2 * P / Z) = 8 * Z ^ t * (D ^ 2 * P / Z) := by ring
      rw [heq]
      nlinarith
    have hdrw : (D * RMTailCutoff.threshold Z P D t) ^ t ≤
        cD ^ t * Z ^ ((3 * M + t) * t) := by
      calc
        _ ≤ (cD * Z ^ (3 * M + t)) ^ t := Real.rpow_le_rpow (by positivity) hdr ht.le
        _ = _ := by
          rw [Real.mul_rpow hcD.le (Real.rpow_nonneg hZ0.le _), ← Real.rpow_mul hZ0.le]
    have hpowlog : Real.log (2 * RMTailCutoff.threshold Z P D t) ^ 4 ≤
        cLog ^ 4 * Z ^ t₃ := by
      calc
        _ ≤ (cLog * Z ^ ((2 * M + t) * t)) ^ 4 := by gcongr
        _ = _ := by
          rw [mul_pow, ← Real.rpow_natCast (Z ^ ((2 * M + t) * t)) 4, ← Real.rpow_mul hZ0.le]
          dsimp [t₃]; congr 2; ring
    have he : 2 * M * t + t₃ + t + (3 * M + t) * t < ε := by
      dsimp [t₃]
      nlinarith [mul_nonneg ht.le (sq_nonneg (M - 1))]
    change P ^ ((1 / 2 : ℝ) + 2 * t) * Real.log (2 * RMTailCutoff.threshold Z P D t) ^ 4 *
      (D + RMTailCutoff.threshold Z P D t) * (D * RMTailCutoff.threshold Z P D t) ^ t ≤
      (K₁ + K₂) * Z ^ ε * Real.sqrt P * (D + D ^ 2 * P / Z)
    rw [show P ^ ((1 / 2 : ℝ) + 2 * t) = Real.sqrt P * P ^ (2 * t) from hsqrt]
    calc
      _ ≤ (Real.sqrt P * (cP * Z ^ (2 * M * t))) *
          (cLog ^ 4 * Z ^ t₃) * (8 * Z ^ t * (D + D ^ 2 * P / Z)) *
          (cD ^ t * Z ^ ((3 * M + t) * t)) := by gcongr
      _ = K₁ * Z ^ (2 * M * t + t₃ + t + (3 * M + t) * t) *
          Real.sqrt P * (D + D ^ 2 * P / Z) := by
        dsimp [K₁]
        simp only [Real.rpow_add hZ0]
        ring
      _ ≤ (K₁ + K₂) * Z ^ ε * Real.sqrt P * (D + D ^ 2 * P / Z) := by
        gcongr <;> linarith
  · have hg : Z ^ t ≤ RMTailCutoff.gain Z P D t := le_max_left _ _
    have hg0 : 0 < RMTailCutoff.gain Z P D t :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hZ0 _) hg
    have hgw : (RMTailCutoff.gain Z P D t) ^ (-2 * (B - 1)) ≤
        Z ^ (-2 * t * (B - 1)) := by
      calc
        _ ≤ (Z ^ t) ^ (-2 * (B - 1)) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hZ0 _) hg (by linarith)
        _ = _ := by rw [← Real.rpow_mul hZ0.le]; congr 1; ring
    have hlw : (RMTailCutoff.length Z P D) ^ 2 ≤ cL ^ 2 * Z ^ (4 * M) := by
      calc
        _ ≤ (cL * Z ^ (2 * M)) ^ 2 := by gcongr
        _ = _ := by
          rw [mul_pow, ← Real.rpow_natCast (Z ^ (2 * M)) 2, ← Real.rpow_mul hZ0.le]
          congr 2; ring
    have he : 2 * M * t + 4 * M - 2 * t * (B - 1) < ε := by
      have heq : 2 * t * (B - 1) = 2 * M * t + 4 * M + 1 := by
        dsimp [B]; field_simp; ring
      rw [heq]; linarith
    change P ^ ((1 / 2 : ℝ) + 2 * t) * D * (RMTailCutoff.length Z P D) ^ 2 *
      (RMTailCutoff.gain Z P D t) ^ (-2 * (B - 1)) ≤
      (K₁ + K₂) * Z ^ ε * Real.sqrt P * D
    rw [show P ^ ((1 / 2 : ℝ) + 2 * t) = Real.sqrt P * P ^ (2 * t) from hsqrt]
    calc
      _ ≤ (Real.sqrt P * (cP * Z ^ (2 * M * t))) * D *
          (cL ^ 2 * Z ^ (4 * M)) * Z ^ (-2 * t * (B - 1)) := by gcongr
      _ = K₂ * Z ^ (2 * M * t + 4 * M - 2 * t * (B - 1)) * Real.sqrt P * D := by
        dsimp [K₂]
        rw [show 2 * M * t + 4 * M - 2 * t * (B - 1) =
          (2 * M * t + 4 * M) + (-2 * t * (B - 1)) by ring]
        simp only [Real.rpow_add hZ0]
        ring
      _ ≤ (K₁ + K₂) * Z ^ ε * Real.sqrt P * D := by
        gcongr <;> linarith

variable {F : Type} [Field F] [NumberField F]

theorem finiteProfileFamily_reciprocal_bound
    (A : SArithmeticData F) (H : A.UnitQuotient → A.V → ℝ → ℂ)
    (hH : FiniteProfileFamily A H) :
    ∃ K : ℝ, 0 < K ∧ ∀ u v x, 0 < x → ‖H u v x‖ ≤ K / x := by
  obtain ⟨I, Q, hQ, _, hdecay⟩ := hH
  obtain ⟨K, hK, hbound⟩ := hdecay 1 (by norm_num)
  refine ⟨K, hK, ?_⟩
  intro u v x hx
  obtain ⟨i, hi⟩ := hQ u v
  have hb := hbound i 0 (by norm_num) x hx
  simp only [iteratedDeriv_zero, logProfile, Real.exp_log hx] at hb
  rw [hi]
  calc
    _ ≤ K * min (x ^ (1 / 8 : ℝ)) (x ^ (-1 : ℝ)) := hb
    _ ≤ K * x ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
    _ = K / x := by rw [Real.rpow_neg_one, div_eq_mul_inv]

theorem compact_norm_range (M Cstar Z P D : ℝ)
    (hM : 1 < M) (hC : 0 < Cstar)
    (hZ : 1 ≤ Z) (hZ2 : Z ≤ 2) (hP : 1 ≤ P) (hD : 1 ≤ D)
    (hPD : P * D ≤ Cstar * Real.rpow Z M) :
    P ≤ Cstar * Real.rpow 2 M ∧ D ≤ Cstar * Real.rpow 2 M ∧
      RMTailCutoff.length Z P D ≤ 8 * (Cstar * Real.rpow 2 M) ^ 2 := by
  have hP0 : 0 ≤ P := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hZ0 : 0 ≤ Z := by linarith
  have hp : Z ^ M ≤ (2 : ℝ) ^ M := Real.rpow_le_rpow hZ0 hZ2 (by linarith)
  have hr : P * D ≤ Cstar * Real.rpow 2 M :=
    hPD.trans (mul_le_mul_of_nonneg_left hp hC.le)
  have hPu := (le_mul_of_one_le_right hP0 hD).trans hr
  have hDu := (le_mul_of_one_le_left hD0 hP).trans hr
  refine ⟨hPu, hDu, ?_⟩
  unfold RMTailCutoff.length
  calc
    _ ≤ 8 * D ^ 2 * P := div_le_self (by positivity) hZ
    _ = 8 * D * (P * D) := by ring
    _ ≤ 8 * (Cstar * Real.rpow 2 M) * (Cstar * Real.rpow 2 M) := by
      have hCpow : 0 ≤ Cstar * Real.rpow 2 M := hP0.trans hPu
      gcongr
    _ = _ := by ring

theorem idealSymbol_norm_le_one (A : SArithmeticData F) (σ : F →+* ℂ)
    (I : A.Exterior) (x : Fˣ) : ‖ThetaPhaseSeparation.idealSymbol A σ I x‖ ≤ 1 := by
  unfold ThetaPhaseSeparation.idealSymbol
  rw [norm_prod]
  apply Finset.prod_le_one₀
  · intro p _; exact norm_nonneg _
  · intro p _
    unfold symbol
    let q := supportPrime A I p
    let χ := residueCharacter A σ q
    let a := unitResidue q.val x
    change ‖χ a‖ ≤ 1
    by_cases ha : a = 0
    · simp [ha, MulChar.map_zero]
    · letI : Fintype (DHCubic.Residue F q.val) := Fintype.ofFinite _
      have hn := Complex.norm_eq_one_of_mem_rootsOfUnity
        (χ.apply_mem_rootsOfUnity (Units.mk0 a ha))
      simpa using hn.le

theorem separatedCoefficient_norm_bound
    (A : SArithmeticData F) (G : AllowedRecipe A) (U : UnitRepresentatives A)
    (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (L : Fˣ →* ℂ) (hL : ∀ x, ‖L x‖ = 1)
    (T : ThetaPhaseSeparation.Frozen A) (d c : A.Exterior) :
    ‖ThetaPhaseSeparation.separatedCoefficient A G U σ ψ L T d c‖ ≤
      betaIdeal (activeSupport A T) T.a.val /
        (Real.sqrt (A.exteriorNorm c) * A.exteriorNorm T.n) := by
  have hc : 0 < A.exteriorNorm c := lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ c.property.1)
  have hn : 0 < A.exteriorNorm T.n := lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ T.n.property.1)
  have hbeta : 0 ≤ betaIdeal (activeSupport A T) T.a.val := by
    have h := factors_norm_le_betaIdeal A G U σ ψ hψ L hL T d c
    exact (norm_nonneg _).trans h.1
  have hf := factors_norm_le_betaIdeal A G U σ ψ hψ L hL T d c
  have hs := idealSymbol_norm_le_one A σ d (G.generator c)
  rw [separatedCoefficient_support A G U σ ψ L T d c]
  split_ifs
  · simp only [norm_div, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hn, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ ≤ betaIdeal (activeSupport A T) T.a.val * 1 * 1 * 1 ^ 3 := by
        gcongr
        · exact hf.1
        · exact hf.2.1
        · exact hf.2.2
      _ = _ := by ring
  · simp only [norm_zero]
    positivity

theorem summand_positiveRowWeight_bound
    (A : SArithmeticData F) (G : AllowedRecipe A) (U : UnitRepresentatives A)
    (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (L : Fˣ →* ℂ) (hL : ∀ x, ‖L x‖ = 1)
    (H : A.V → ℝ → ℂ) (K : ℝ) (hK : 0 < K)
    (hH : ∀ v x, 0 < x → ‖H v x‖ ≤ K / x)
    (T : ThetaPhaseSeparation.Frozen A) (d : A.Exterior)
    (c : ExteriorSquarefreeIdeal A.cS) (Z : ℝ) (hZ : 0 < Z) :
    ‖summand A G U σ ψ L H T d c Z‖ ≤
      (K * (A.exteriorNorm d ^ 2 * A.exteriorNorm T.f ^ 2) / Z) *
        positiveRowWeight (activeSupport A T) 1
          (⟨T.a, T.a_supported⟩, c, T.n) := by
  have ha : 0 < A.exteriorNorm T.a :=
    lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ T.a.property.1)
  have hc : 0 < A.exteriorNorm c.val :=
    lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ c.val.property.1)
  have hn : 0 < A.exteriorNorm T.n :=
    lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ T.n.property.1)
  have hd : 0 < A.exteriorNorm d :=
    lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ d.property.1)
  have hf : 0 < A.exteriorNorm T.f :=
    lt_of_lt_of_le zero_lt_one (idealNorm_ge_one _ T.f.property.1)
  have hx : 0 < ThetaPhaseSeparation.profileArgument A T d c.val Z := by
    unfold ThetaPhaseSeparation.profileArgument; positivity
  have hcoeff := separatedCoefficient_norm_bound A G U σ ψ hψ L hL T d c.val
  have hb : 0 ≤ betaIdeal (activeSupport A T) T.a.val :=
    (norm_nonneg _).trans (factors_norm_le_betaIdeal A G U σ ψ hψ L hL T d c.val).1
  have hprofile := hH (termClass A G U T d c.val)
    (ThetaPhaseSeparation.profileArgument A T d c.val Z) hx
  unfold summand
  rw [norm_mul]
  calc
    _ ≤ (betaIdeal (activeSupport A T) T.a.val /
        (Real.sqrt (A.exteriorNorm c.val) * A.exteriorNorm T.n)) *
        (K / ThetaPhaseSeparation.profileArgument A T d c.val Z) := by
      exact mul_le_mul hcoeff hprofile (norm_nonneg _) (by positivity)
    _ = _ := by
      unfold positiveRowWeight ThetaPhaseSeparation.profileArgument rowNorm
      change _ = (K * (A.exteriorNorm d ^ 2 * A.exteriorNorm T.f ^ 2) / Z) *
        (betaIdeal (activeSupport A T) T.a.val *
          (A.exteriorNorm T.a * A.exteriorNorm c.val * A.exteriorNorm T.n ^ 3) ^ (-1 : ℝ) /
          (Real.sqrt (A.exteriorNorm c.val) * A.exteriorNorm T.n))
      rw [Real.rpow_neg_one]
      have hsc : 0 < Real.sqrt (A.exteriorNorm c.val) := Real.sqrt_pos.mpr hc
      field_simp

abbrev CompactMajorantIndex (A : SArithmeticData F) (h : A.Exterior) :=
  (f : {f : ExteriorSquarefreeIdeal A.cS //
      f.val.val ∈ activeSquarefreeDivisors h.val}) ×
    (A.UnitQuotient × PositiveRowIndex f.val)

def compactMajorantIndexMap (A : SArithmeticData F) (h : A.Exterior) :
    Index A h → CompactMajorantIndex A h := fun i =>
  ⟨⟨activeSupport A i.1.val,
      (mem_activeSquarefreeDivisors_iff h.val h.property.1 _).mpr
        ⟨i.1.val.f.property.1, i.1.val.f_squarefree,
          by simpa only [activeSupport, i.1.property] using i.1.val.f_divides_radical⟩⟩,
    i.1.val.epsilon, ⟨i.1.val.a, i.1.val.a_supported⟩, i.2, i.1.val.n⟩

theorem compactMajorantIndexMap_injective (A : SArithmeticData F) (h : A.Exterior) :
    Function.Injective (compactMajorantIndexMap A h) := by
  intro i j hij
  have hf : i.1.val.f = j.1.val.f := by
    have hh := congrArg (fun k : CompactMajorantIndex A h => k.1.val.val) hij
    exact hh
  have he : i.1.val.epsilon = j.1.val.epsilon := by
    have hh := congrArg (fun k : CompactMajorantIndex A h => k.2.1) hij
    exact hh
  have ha : i.1.val.a = j.1.val.a := by
    have hh := congrArg (fun k : CompactMajorantIndex A h => k.2.2.1.val) hij
    exact hh
  have hc : i.2 = j.2 := by
    have hh := congrArg (fun k : CompactMajorantIndex A h => k.2.2.2.1) hij
    exact hh
  have hn : i.1.val.n = j.1.val.n := by
    have hh := congrArg (fun k : CompactMajorantIndex A h => k.2.2.2.2) hij
    exact hh
  have hh : i.1.val.h = j.1.val.h := i.1.property.trans j.1.property.symm
  have hT : i.1.val = j.1.val := by
    generalize hi : i.1.val = Ti at hf he ha hn hh ⊢
    generalize hj : j.1.val = Tj at hf he ha hn hh ⊢
    cases Ti
    cases Tj
    simp_all
  exact Prod.ext (Subtype.ext hT) hc

theorem positiveRowWeight_nonneg {A : SArithmeticData F} (f : ExteriorSquarefreeIdeal A.cS)
    (x : PositiveRowIndex f) : 0 ≤ positiveRowWeight f 1 x := by
  have hb := betaIdealTerm_nonneg f 0 (by norm_num) x.1
  simp only [betaIdealTerm, neg_zero] at hb
  change 0 ≤ betaIdeal f x.1.val.val * (idealNorm x.1.val.val) ^ (0 : ℝ) at hb
  simp only [Real.rpow_zero, mul_one] at hb
  unfold positiveRowWeight
  have ha := idealNorm_ge_one _ x.1.val.property.1
  have hc := idealNorm_ge_one _ x.2.1.val.property.1
  have hn := idealNorm_ge_one _ x.2.2.property.1
  unfold rowNorm
  apply div_nonneg
  · exact mul_nonneg hb (Real.rpow_nonneg (by positivity) _)
  · positivity

private theorem unitQuotient_finite (A : SArithmeticData F) : Finite A.UnitQuotient := by
  letI := SArithmeticData.sunitSixthPowerQuotient_finite F A
  exact Finite.of_equiv (PowerQuotient A.Rˣ 6)
    (LocalFieldTheory.nthPowerQuotientEquivOfMulEquiv A.U A.Rˣ 6 A.unitEquiv).symm.toEquiv

private theorem compactActive_finite (A : SArithmeticData F) (h : A.Exterior) :
    Finite {f : ExteriorSquarefreeIdeal A.cS //
      f.val.val ∈ activeSquarefreeDivisors h.val} := by
  let e : {f : ExteriorSquarefreeIdeal A.cS // f.val.val ∈ activeSquarefreeDivisors h.val} →
      {f : Ideal (𝓞 F) // f ∈ activeSquarefreeDivisors h.val} :=
    fun f => ⟨f.val.val.val, f.property⟩
  have he : Function.Injective e := by
    intro f g hh
    have hv : f.val.val.val = g.val.val.val := congrArg (fun k => k.val) hh
    exact Subtype.ext (Subtype.ext (Subtype.ext hv))
  exact Finite.of_injective e he

set_option maxHeartbeats 1200000 in

theorem compactWeightedMajorant_summable (A : SArithmeticData F) (h : A.Exterior) :
    Summable (fun k : CompactMajorantIndex A h =>
      A.exteriorNorm k.1.val.val ^ 2 * positiveRowWeight k.1.val 1 k.2.2) := by
  letI := unitQuotient_finite A
  letI := Fintype.ofFinite A.UnitQuotient
  let T := {f : ExteriorSquarefreeIdeal A.cS // f.val.val ∈ activeSquarefreeDivisors h.val}
  letI : Finite T := compactActive_finite A h
  letI : Fintype T := Fintype.ofFinite _
  let W : (f : T) → (A.UnitQuotient × PositiveRowIndex f.val) → ℝ :=
    fun f k => A.exteriorNorm f.val.val ^ 2 * positiveRowWeight f.val 1 k.2
  have hw : ∀ f k, 0 ≤ W f k := fun f k =>
    mul_nonneg (sq_nonneg _) (positiveRowWeight_nonneg (A := A) f.val k.2)
  have hf : ∀ f, Summable (W f) := by
    intro f
    have hs := (positiveRowWeight_summable_le f.val 1 (by norm_num)).1
    have hs' := hs.mul_left (A.exteriorNorm f.val.val ^ 2)
    exact (summable_prod_of_nonneg (hw f)).2
      ⟨fun _ => hs', (hasSum_fintype _).summable⟩
  have he : Summable (fun k : (f : T) × (A.UnitQuotient × PositiveRowIndex f.val) => W k.1 k.2) := by
    apply (summable_sigma_of_nonneg (f := fun k : (f : T) × (A.UnitQuotient × PositiveRowIndex f.val) => W k.1 k.2)
      (fun k => hw k.1 k.2)).2
    exact ⟨hf, (hasSum_fintype _).summable⟩
  simpa only [T, W, CompactMajorantIndex] using he

theorem compact_expansion_square_bound
    (A : SArithmeticData F) (G : AllowedRecipe A) (U : UnitRepresentatives A)
    (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (L : A.UnitQuotient → Fˣ →* ℂ)
    (hL : ∀ (u : A.UnitQuotient) (x : Fˣ), ‖L u x‖ = 1)
    (H : A.UnitQuotient → A.V → ℝ → ℂ)
    (hH : FiniteProfileFamily A H)
    (M Cstar : ℝ) (hM : 1 < M) (hCstar : 0 < Cstar) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Z P D : ℝ),
      1 ≤ Z → Z ≤ 2 → 1 ≤ P → 1 ≤ D →
      P * D ≤ Cstar * Real.rpow Z M →
      ∀ (u : A.UnitQuotient),
        (∑' h : {h : A.Exterior // h ∈ exteriorPowerfulDyad A.cS P},
          ∑' d : {d : ExteriorSquarefreeIdeal A.cS //
              d ∈ RMTailCutoff.rowDyad A h.val D},
            ‖expansion A G U σ ψ (L u) (H u) h.val d.val.val Z‖ ^ 2) ≤
          K * Real.sqrt P * D := by
  obtain ⟨Kprofile, hKprofile, hprofile⟩ :=
    finiteProfileFamily_reciprocal_bound A H hH
  let X : ℝ := 2 * (Cstar * Real.rpow 2 M)
  have hX : 0 < X := by dsimp [X]; positivity
  obtain ⟨B, hB, hentry⟩ :=
    RepresentationTheory.RMParameterAbsorption.bounded_norm_expansion
      A G U σ ψ hψ L hL H Kprofile hKprofile hprofile X hX
  obtain ⟨Kcount, hKcount, hcount⟩ :=
    RepresentationTheory.RMParameterAbsorption.bounded_dyad_square_sum A
  refine ⟨Kcount * B ^ 2, by positivity, ?_⟩
  intro Z P D hZ hZ2 hP hD hPD u
  obtain ⟨hPu, hDu, _⟩ := compact_norm_range M Cstar Z P D hM hCstar hZ hZ2 hP hD hPD
  apply hcount P D hP hD
    (fun h d => expansion A G U σ ψ (L u) (H u) h.val d.val.val Z) B hB.le
  intro h d
  apply hentry Z hZ u h.val d.val.val
  · have hh := h.property.2.2
    change A.exteriorNorm h.val < 2 * P at hh
    exact hh.le.trans (mul_le_mul_of_nonneg_left hPu (by norm_num))
  · have hd := d.property.2.1
    change A.exteriorNorm d.val.val < 2 * D at hd
    exact hd.le.trans (mul_le_mul_of_nonneg_left hDu (by norm_num))

end
end DedekindZetaZeroFree.RMParameterAbsorption

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.GaussianContourKernel
section







/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: lean/OAI/NumberTheory/DirichletL/Mellin/VerticalContourShift.lean.
Source: InverseContour.lean.
-/

namespace DedekindZetaZeroFree
noncomputable section

attribute [-instance] instCommCStarAlgebraComplex
attribute [local instance 2000] Complex.instNormedField Complex.instNormedAddCommGroup
attribute [local instance 2100] NonUnitalSeminormedRing.toSeminormedAddCommGroup

def thetaProfileGaussianContourIntegrand
    (C₀ A₀ : ℝ) (r : ℕ) (σ T t : ℝ) : ℂ :=
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  Complex.exp (s ^ 2) * thetaProfileReciprocalMellinFactor C₀ A₀ r s *
    (T : ℂ) ^ s

def thetaProfileGaussianContour
    (C₀ A₀ : ℝ) (r : ℕ) (σ T : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℝ) •
    ∫ t : ℝ, thetaProfileGaussianContourIntegrand C₀ A₀ r σ T t

def thetaProfileGaussianKernel (C₀ A₀ : ℝ) (r : ℕ) (T : ℝ) : ℂ :=
  thetaProfileGaussianContour C₀ A₀ r 0 T

private theorem gaussianContour_bound
    (C₀ A₀ : ℝ) (r : ℕ) (hC₀ : 0 < C₀) (hA₀ : 0 < A₀) (hr : 1 ≤ r)
    (σ : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 0 < T → ∀ t : ℝ,
      ‖thetaProfileGaussianContourIntegrand C₀ A₀ r σ T t‖ ≤
        (D * Real.rpow T σ) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
  obtain ⟨C, hC, hb⟩ := thetaProfileReciprocalMellinFactor_strip_exp_bound
    C₀ A₀ r hC₀ hA₀ hr σ σ le_rfl
  let k : ℝ := 2 * Real.pi * (r : ℝ)
  refine ⟨C * Real.exp (σ ^ 2 + k ^ 2 / 2), by positivity, ?_⟩
  intro T hT t
  have hs : (((σ : ℂ) + (t : ℂ) * Complex.I) ^ 2).re = σ ^ 2 - t ^ 2 := by
    simp [pow_two, Complex.mul_re, Complex.add_re, Complex.mul_im]
  have hR := hb ((σ : ℂ) + (t : ℂ) * Complex.I) (by simp) (by simp)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at hR
  have he : σ ^ 2 - t ^ 2 + k * |t| ≤ σ ^ 2 + k ^ 2 / 2 - t ^ 2 / 2 := by
    nlinarith [sq_nonneg (|t| - k), sq_abs t]
  simp only [thetaProfileGaussianContourIntegrand, norm_mul, Complex.norm_exp, hs]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hT]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
  calc
    _ ≤ (Real.exp (σ ^ 2 - t ^ 2) * (C * Real.exp (k * |t|))) * T ^ σ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hR (Real.exp_nonneg _)) (Real.rpow_nonneg hT.le _)
    _ = C * Real.exp (σ ^ 2 - t ^ 2 + k * |t|) * T ^ σ := by
      rw [Real.exp_add]; ring
    _ ≤ C * Real.exp (σ ^ 2 + k ^ 2 / 2 - t ^ 2 / 2) * T ^ σ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hC.le)
        (Real.rpow_nonneg hT.le _)
    _ = _ := by
      rw [show σ ^ 2 + k ^ 2 / 2 - t ^ 2 / 2 =
        (σ ^ 2 + k ^ 2 / 2) + (-(1 / 2 : ℝ) * t ^ 2) by ring, Real.exp_add]
      simp only [Real.rpow_eq_pow]
      ring

private theorem gaussianContour_continuous_line
    (C₀ A₀ : ℝ) (r : ℕ) (hC₀ : 0 < C₀) (hA₀ : 0 < A₀) (hr : 1 ≤ r)
    (σ T : ℝ) (hT : 0 < T) :
    Continuous (thetaProfileGaussianContourIntegrand C₀ A₀ r σ T) := by
  have hs : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
  exact ((Complex.continuous_exp.comp (hs.pow 2)).mul
    ((thetaProfileReciprocalMellinFactor_differentiable C₀ A₀ r hC₀ hA₀ hr).continuous.comp hs)).mul
    ((differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hT.ne'))).continuous.comp hs)

theorem thetaProfileGaussianContour_integrable
    (C₀ A₀ : ℝ) (r : ℕ) (hC₀ : 0 < C₀) (hA₀ : 0 < A₀) (hr : 1 ≤ r)
    (σ T : ℝ) (hT : 0 < T) :
    MeasureTheory.Integrable
      (thetaProfileGaussianContourIntegrand C₀ A₀ r σ T) := by
  obtain ⟨D, hD, hb⟩ := gaussianContour_bound C₀ A₀ r hC₀ hA₀ hr σ
  exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    (D * Real.rpow T σ)).mono'
    (gaussianContour_continuous_line C₀ A₀ r hC₀ hA₀ hr σ T hT).aestronglyMeasurable
    (Filter.Eventually.of_forall (hb T hT))

private theorem gaussian_polynomial_decay (t : ℝ) :
    Real.exp (-(1 / 2 : ℝ) * t ^ 2) ≤ 4 * (1 + |t|) ^ (-2 : ℝ) := by
  have he := Real.add_one_le_exp (t ^ 2 / 2)
  have hp : (1 + |t|) ^ 2 ≤ 4 * Real.exp (t ^ 2 / 2) := by
    nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
  rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + |t|), Real.rpow_two]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < (1 + |t|) ^ 2)).mpr
  have hn : Real.exp (-(1 / 2 : ℝ) * t ^ 2) * Real.exp (t ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 1 <;> ring
  nlinarith [mul_le_mul_of_nonneg_left hp (Real.exp_nonneg (-(1 / 2 : ℝ) * t ^ 2))]

private theorem gaussianContour_strip_decay
    (C₀ A₀ : ℝ) (r : ℕ) (hC₀ : 0 < C₀) (hA₀ : 0 < A₀) (hr : 1 ≤ r)
    (a b T : ℝ) (hab : a ≤ b) (hT : 0 < T) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s ∈ comparisonClosedStrip a b,
      ‖Complex.exp (s ^ 2) * thetaProfileReciprocalMellinFactor C₀ A₀ r s *
        (T : ℂ) ^ s‖ ≤ D * (1 + |s.im|) ^ (-2 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := thetaProfileReciprocalMellinFactor_strip_exp_bound
    C₀ A₀ r hC₀ hA₀ hr a b hab
  let m : ℝ := |a| + |b|
  let k : ℝ := 2 * Real.pi * (r : ℝ)
  let D : ℝ := C * Real.exp (m ^ 2 + k ^ 2 / 2 + m * |Real.log T|)
  refine ⟨4 * D, by dsimp [D]; positivity, ?_⟩
  intro s hs
  have hm : |s.re| ≤ m := by
    apply abs_le.mpr
    constructor
    · have := neg_abs_le a
      dsimp [m]
      linarith [hs.1, abs_nonneg b]
    · have := le_abs_self b
      dsimp [m]
      linarith [hs.2, abs_nonneg a]
  have hsq : s.re ^ 2 ≤ m ^ 2 := by
    have hm0 : 0 ≤ m := by dsimp [m]; positivity
    nlinarith [sq_abs s.re, mul_nonneg (sub_nonneg.mpr hm)
      (add_nonneg hm0 (abs_nonneg s.re))]
  have hlog : Real.log T * s.re ≤ m * |Real.log T| := by
    calc
      _ ≤ |Real.log T * s.re| := le_abs_self _
      _ = |s.re| * |Real.log T| := by rw [abs_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right hm (abs_nonneg _)
  have he : s.re ^ 2 - s.im ^ 2 + k * |s.im| + Real.log T * s.re ≤
      m ^ 2 + k ^ 2 / 2 + m * |Real.log T| - s.im ^ 2 / 2 := by
    nlinarith [sq_nonneg (|s.im| - k), sq_abs s.im]
  have hg : ‖Complex.exp (s ^ 2) * thetaProfileReciprocalMellinFactor C₀ A₀ r s *
      (T : ℂ) ^ s‖ ≤ D * Real.exp (-(1 / 2 : ℝ) * s.im ^ 2) := by
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos hT,
      Real.rpow_def_of_pos hT]
    have hsre : (s ^ 2).re = s.re ^ 2 - s.im ^ 2 := by
      simp [pow_two, Complex.mul_re]
    rw [hsre]
    calc
      _ ≤ Real.exp (s.re ^ 2 - s.im ^ 2) * (C * Real.exp (k * |s.im|)) *
          Real.exp (Real.log T * s.re) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hb s hs.1 hs.2) (Real.exp_nonneg _))
          (Real.exp_nonneg _)
      _ = C * Real.exp (s.re ^ 2 - s.im ^ 2 + k * |s.im| + Real.log T * s.re) := by
        rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ C * Real.exp (m ^ 2 + k ^ 2 / 2 + m * |Real.log T| - s.im ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hC.le
      _ = _ := by
        dsimp [D]
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
  have hD : 0 ≤ D := by dsimp [D]; positivity
  calc
    _ ≤ D * Real.exp (-(1 / 2 : ℝ) * s.im ^ 2) := hg
    _ ≤ D * (4 * (1 + |s.im|) ^ (-2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (gaussian_polynomial_decay s.im) hD
    _ = _ := by ring

theorem thetaProfileGaussianContour_eq_kernel
    (C₀ A₀ : ℝ) (r : ℕ) (hC₀ : 0 < C₀) (hA₀ : 0 < A₀) (hr : 1 ≤ r)
    (σ T : ℝ) (hT : 0 < T) :
    thetaProfileGaussianContour C₀ A₀ r σ T =
      thetaProfileGaussianKernel C₀ A₀ r T := by
  let f : ℂ → ℂ := fun s => Complex.exp (s ^ 2) *
    thetaProfileReciprocalMellinFactor C₀ A₀ r s * (T : ℂ) ^ s
  have hf : Differentiable ℂ f :=
    ((Complex.differentiable_exp.comp (differentiable_id.pow 2)).mul
      (thetaProfileReciprocalMellinFactor_differentiable C₀ A₀ r hC₀ hA₀ hr)).mul
      (differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hT.ne')))
  have he (a b : ℝ) (hab : a < b) :
      (∫ t : ℝ, thetaProfileGaussianContourIntegrand C₀ A₀ r a T t) =
      ∫ t : ℝ, thetaProfileGaussianContourIntegrand C₀ A₀ r b T t := by
    obtain ⟨D, hD, hb⟩ := gaussianContour_strip_decay C₀ A₀ r hC₀ hA₀ hr a b T hab.le hT
    exact verticalIntegral_eq_of_strip_decay a b D f Set.univ hab hD
      isOpen_univ (Set.subset_univ _) hf.differentiableOn hb
  unfold thetaProfileGaussianKernel thetaProfileGaussianContour
  congr 1
  rcases lt_trichotomy σ 0 with hσ | hσ | hσ
  · exact he σ 0 hσ
  · rw [hσ]
  · exact (he 0 σ hσ).symm

theorem thetaProfileGaussianKernel_continuousOn
    (C₀ A₀ : ℝ) (r : ℕ) (hC₀ : 0 < C₀) (hA₀ : 0 < A₀) (hr : 1 ≤ r) :
    ContinuousOn (thetaProfileGaussianKernel C₀ A₀ r) (Set.Ioi (0 : ℝ)) := by
  obtain ⟨D, hD, hb⟩ := gaussianContour_bound C₀ A₀ r hC₀ hA₀ hr 0
  have hi : ContinuousOn
      (fun T : ℝ => ∫ t : ℝ, thetaProfileGaussianContourIntegrand C₀ A₀ r 0 T t)
      (Set.Ioi (0 : ℝ)) := by
    apply MeasureTheory.continuousOn_of_dominated
      (bound := fun t : ℝ => D * Real.exp (-(1 / 2 : ℝ) * t ^ 2))
    · intro T hT
      exact (gaussianContour_continuous_line C₀ A₀ r hC₀ hA₀ hr 0 T hT).aestronglyMeasurable
    · intro T hT
      exact Filter.Eventually.of_forall (fun t => by simpa [Real.rpow_zero] using hb T hT t)
    · exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul D
    · apply Filter.Eventually.of_forall
      intro t
      have hp : ContinuousOn (fun T : ℝ => (T : ℂ) ^ ((0 : ℂ) + (t : ℂ) * Complex.I))
          (Set.Ioi (0 : ℝ)) :=
        Complex.continuous_ofReal.continuousOn.cpow_const
          (fun T hT => Complex.ofReal_mem_slitPlane.mpr hT)
      exact continuousOn_const.mul hp
  change ContinuousOn (fun T : ℝ => (1 / (2 * Real.pi) : ℝ) •
    ∫ t : ℝ, thetaProfileGaussianContourIntegrand C₀ A₀ r 0 T t) (Set.Ioi 0)
  exact (continuousOn_const : ContinuousOn (fun _ : ℝ => (1 / (2 * Real.pi) : ℝ))
    (Set.Ioi 0)).smul hi

private theorem gaussianKernel_power_bound
    (C₀ A₀ : ℝ) (r : ℕ) (hC₀ : 0 < C₀) (hA₀ : 0 < A₀) (hr : 1 ≤ r)
    (a : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 < T →
      ‖thetaProfileGaussianKernel C₀ A₀ r T‖ ≤ C * Real.rpow T a := by
  obtain ⟨D, hD, hb⟩ := gaussianContour_bound C₀ A₀ r hC₀ hA₀ hr a
  let J : ℝ := ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2)
  have hJ : 0 ≤ J := MeasureTheory.integral_nonneg (fun t => (Real.exp_pos _).le)
  let B : ℝ := (1 / (2 * Real.pi)) * D * J
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B + 1, by linarith, ?_⟩
  intro T hT
  have hg := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hmono := MeasureTheory.integral_mono
    (thetaProfileGaussianContour_integrable C₀ A₀ r hC₀ hA₀ hr a T hT).norm
    (hg.const_mul (D * Real.rpow T a)) (hb T hT)
  rw [MeasureTheory.integral_const_mul] at hmono
  rw [← thetaProfileGaussianContour_eq_kernel C₀ A₀ r hC₀ hA₀ hr a T hT]
  simp only [thetaProfileGaussianContour, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  calc
    _ ≤ (1 / (2 * Real.pi)) * ((D * Real.rpow T a) * J) :=
      mul_le_mul_of_nonneg_left
        ((MeasureTheory.norm_integral_le_integral_norm _).trans hmono) (by positivity)
    _ = B * Real.rpow T a := by dsimp [B]; ring
    _ ≤ (B + 1) * Real.rpow T a :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hT.le _)

set_option maxHeartbeats 800000 in

theorem thetaProfileGaussianKernel_absolute_moment
    (C₀ A₀ : ℝ) (r : ℕ) (hC₀ : 0 < C₀) (hA₀ : 0 < A₀) (hr : 1 ≤ r)
    (a : ℝ) :
    MeasureTheory.IntegrableOn
      (fun T : ℝ => ‖thetaProfileGaussianKernel C₀ A₀ r T‖ * Real.rpow T a / T)
      (Set.Ioi (0 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := gaussianKernel_power_bound C₀ A₀ r hC₀ hA₀ hr (1 - a)
  obtain ⟨D, hD, hd⟩ := gaussianKernel_power_bound C₀ A₀ r hC₀ hA₀ hr (-1 - a)
  let f : ℝ → ℝ := fun T => ‖thetaProfileGaussianKernel C₀ A₀ r T‖ * Real.rpow T a / T
  have hc : ContinuousOn f (Set.Ioi (0 : ℝ)) := by
    apply ((thetaProfileGaussianKernel_continuousOn C₀ A₀ r hC₀ hA₀ hr).norm.mul
      (continuousOn_id.rpow_const (fun T hT => Or.inl (ne_of_gt hT)))).div
      continuousOn_id (fun T hT => ne_of_gt hT)
  have hbound (p E T : ℝ) (hT : 0 < T)
      (h : ‖thetaProfileGaussianKernel C₀ A₀ r T‖ ≤ E * Real.rpow T p) :
      ‖f T‖ ≤ E * T ^ (p + a - 1) := by
    have hn : 0 ≤ f T := by dsimp [f]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    calc
      f T ≤ (E * Real.rpow T p) * Real.rpow T a / T :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hT.le _)) hT.le
      _ = E * T ^ (p + a - 1) := by
        rw [Real.rpow_eq_pow, Real.rpow_eq_pow, Real.rpow_sub hT, Real.rpow_one,
          Real.rpow_add hT]
        ring
  have hsmall : MeasureTheory.IntegrableOn f (Set.Ioc (0 : ℝ) 1) := by
    have hg : MeasureTheory.IntegrableOn (fun _ : ℝ => C) (Set.Ioc (0 : ℝ) 1) :=
      MeasureTheory.integrableOn_const (by simp)
    apply hg.mono' ((hc.mono (fun T (hT : T ∈ Set.Ioc (0 : ℝ) 1) => hT.1)).aestronglyMeasurable
      measurableSet_Ioc)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with T hT
    simpa only [show 1 - a + a - 1 = (0 : ℝ) by ring, Real.rpow_zero, mul_one]
      using hbound (1 - a) C T hT.1 (hb T hT.1)
  have hlarge : MeasureTheory.IntegrableOn f (Set.Ioi (1 : ℝ)) := by
    have hg := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
      (by norm_num : (0 : ℝ) < 1)).const_mul D
    apply hg.mono' ((hc.mono (fun T (hT : T ∈ Set.Ioi (1 : ℝ)) => (show (0 : ℝ) < T from lt_trans (by norm_num) hT))).aestronglyMeasurable
      measurableSet_Ioi)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with T hT
    simpa only [show -1 - a + a - 1 = (-2 : ℝ) by ring]
      using hbound (-1 - a) D T (lt_trans zero_lt_one hT) (hd T (lt_trans zero_lt_one hT))
  have hu := MeasureTheory.integrableOn_union.mpr ⟨hsmall, hlarge⟩
  simpa only [Set.Ioc_union_Ioi (show (1 : ℝ) ≤ max 0 1 by norm_num),
    min_eq_left zero_le_one] using hu

theorem thetaProfileGaussianKernel_rpow_bound
    (C₀ A₀ : ℝ) (r : ℕ) (hC₀ : 0 < C₀) (hA₀ : 0 < A₀) (hr : 1 ≤ r)
    (a : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 < T →
      ‖thetaProfileGaussianKernel C₀ A₀ r T‖ ≤ C * Real.rpow T a := by
  exact gaussianKernel_power_bound C₀ A₀ r hC₀ hA₀ hr a

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Moments.Reflected.SeparatedMeanSquareBounds
section








section

namespace DedekindZetaZeroFree.ReflectedMomentSubpowerMajorants
noncomputable section
open scoped NumberField BigOperators Classical

variable {F : Type} [Field F] [NumberField F]

theorem dyadic_square_mass_of_pointwise (A : SArithmeticData F)
    (b : ℝ) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P D W : ℝ), 1 ≤ P → 1 ≤ D → 0 ≤ W →
      ∀ f : A.Exterior → ExteriorSquarefreeIdeal A.cS → ℂ,
        (∀ h : A.Exterior, h ∈ exteriorPowerfulDyad A.cS P →
          ∀ d : ExteriorSquarefreeIdeal A.cS, d ∈ RMRetainedAggregation.rowDyad A h D →
            ‖f h d‖ ≤ A.exteriorNorm h ^ b * W) →
        (∑' h : exteriorPowerfulDyad A.cS P,
          ∑' d : RMRetainedAggregation.rowDyad A h.val D,
            ‖f h.val d.val‖ ^ 2) ≤
          C * P ^ ((1 / 2 : ℝ) + 2 * b) * D * W ^ 2 := by
  obtain ⟨K, hK, hpower⟩ := exterior_powerful_dyad_count_bound F
  obtain ⟨L, L', hL, _, hcount⟩ := ideal_counting_harmonic_bounds F
  refine ⟨K * (2 * L) * (2 : ℝ) ^ (2 * b), by positivity, ?_⟩
  intro P D W hP hD hW f hf
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  let M : ℝ := (2 * P) ^ (2 * b) * W ^ 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hpoint (h : exteriorPowerfulDyad A.cS P)
      (d : RMRetainedAggregation.rowDyad A h.val D) :
      ‖f h.val d.val‖ ^ 2 ≤ M := by
    have hn : A.exteriorNorm h.val ^ b ≤ (2 * P) ^ b :=
      Real.rpow_le_rpow
        (by have := idealNorm_ge_one h.val.val h.val.property.1; linarith)
        h.property.2.2.le hb.le
    have he : ‖f h.val d.val‖ ≤ (2 * P) ^ b * W :=
      (hf h.val h.property d.val d.property).trans
        (mul_le_mul_of_nonneg_right hn hW)
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr he
    simpa only [M, mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 2 * P),
      Nat.cast_ofNat, mul_comm b (2 : ℝ)] using hs
  have hrowcard (h : A.Exterior) :
      ((RMRetainedAggregation.rowDyad A h D).ncard : ℝ) ≤ 2 * L * D := by
    let g : ExteriorSquarefreeIdeal A.cS → NonzeroIdeal F :=
      fun d => ⟨d.val.val, d.val.property.1⟩
    have hc : (RMRetainedAggregation.rowDyad A h D).ncard ≤
        (normBoundedIdeals F (2 * D)).ncard := by
      apply Set.ncard_le_ncard_of_injOn g
        (ht := normBoundedIdeals_finite F (2 * D))
      · intro d hd
        exact hd.2.1.le
      · intro d _ e _ hde
        exact Subtype.ext (Subtype.ext
          (congrArg (fun i : NonzeroIdeal F => i.val) hde))
    have hbnd : ((normBoundedIdeals F (2 * D)).ncard : ℝ) ≤ L * (2 * D) := by
      simpa using (hcount Set.univ).1 (2 * D) (by linarith)
    calc
      ((RMRetainedAggregation.rowDyad A h D).ncard : ℝ) ≤
          ((normBoundedIdeals F (2 * D)).ncard : ℝ) := by exact_mod_cast hc
      _ ≤ L * (2 * D) := hbnd
      _ = 2 * L * D := by ring
  letI := (exteriorPowerfulDyad_finite A.cS P).fintype
  letI (h : exteriorPowerfulDyad A.cS P) :=
    (RMRetainedAggregation.rowDyad_finite A h.val D).fintype
  have hrow (h : exteriorPowerfulDyad A.cS P) :
      (∑' d : RMRetainedAggregation.rowDyad A h.val D,
        ‖f h.val d.val‖ ^ 2) ≤ (2 * L * D) * M := by
    calc
      (∑' d : RMRetainedAggregation.rowDyad A h.val D,
          ‖f h.val d.val‖ ^ 2) ≤ ∑' _d : RMRetainedAggregation.rowDyad A h.val D, M := by
        simp only [tsum_fintype]
        exact Finset.sum_le_sum (fun d _ => hpoint h d)
      _ = ((RMRetainedAggregation.rowDyad A h.val D).ncard : ℝ) * M := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      _ ≤ (2 * L * D) * M := mul_le_mul_of_nonneg_right (hrowcard h.val) hM
  have hcard : (Fintype.card (exteriorPowerfulDyad A.cS P) : ℝ) ≤ K * Real.sqrt P := by
    simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using
      hpower A.cS A.cS_ne_zero P hP
  calc
    (∑' h : exteriorPowerfulDyad A.cS P,
        ∑' d : RMRetainedAggregation.rowDyad A h.val D,
          ‖f h.val d.val‖ ^ 2) ≤
        ∑' _h : exteriorPowerfulDyad A.cS P, (2 * L * D) * M := by
      simp only [tsum_fintype]
      exact Finset.sum_le_sum (fun h _ => by simpa only [tsum_fintype] using hrow h)
    _ = (Fintype.card (exteriorPowerfulDyad A.cS P) : ℝ) * ((2 * L * D) * M) := by
      simp [tsum_fintype, nsmul_eq_mul]
    _ ≤ (K * Real.sqrt P) * ((2 * L * D) * M) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (K * (2 * L) * (2 : ℝ) ^ (2 * b)) *
        P ^ ((1 / 2 : ℝ) + 2 * b) * D * W ^ 2 := by
      dsimp [M]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hP0.le,
        Real.sqrt_eq_rpow, Real.rpow_add hP0]
      ring

end
end DedekindZetaZeroFree.ReflectedMomentSubpowerMajorants

end

section

namespace DedekindZetaZeroFree.ReflectedMomentSubpowerMajorants
noncomputable section
open scoped NumberField BigOperators Classical
open ThetaBranch ThetaPhaseSeparation RMSeparatedExpansion

variable {F : Type} [Field F] [NumberField F]

theorem joint_subpower_majorant (A : SArithmeticData F) (b : ℝ) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ h : A.Exterior, Powerful h.val →
      (Summable fun i : Index A h => positiveRowWeight (activeSupport A i.1.val) 1
        (⟨i.1.val.a, i.1.val.a_supported⟩, i.2, i.1.val.n)) ∧
      (∑' i : Index A h, positiveRowWeight (activeSupport A i.1.val) 1
        (⟨i.1.val.a, i.1.val.a_supported⟩, i.2, i.1.val.n)) ≤
        K * A.exteriorNorm h ^ b := by
  obtain ⟨K, hK, hbound⟩ := RMTailCutoff.Reindex.jointWeight_subpower A b hb
  exact ⟨K, hK, fun h _ => hbound h⟩

end
end DedekindZetaZeroFree.ReflectedMomentSubpowerMajorants

end

section

namespace DedekindZetaZeroFree.ReflectedMoment
noncomputable section
open scoped NumberField BigOperators Classical
open ThetaBranch

variable {F : Type} [Field F] [NumberField F]

def separatedSquareMass (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : ThetaBranch.UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (H : A.V → ℝ → ℂ) (Z P D : ℝ) : ℝ :=
  ∑' h : exteriorPowerfulDyad A.cS P,
    ∑' d : RMRetainedAggregation.rowDyad A h.val D,
      ‖RMSeparatedExpansion.expansion A G U σ ψ L H h.val d.val.val Z‖ ^ 2

theorem cutoff_eq_threshold (Z P D θ : ℝ) :
    RMRetainedAggregation.cutoff Z P D θ = RMTailCutoff.threshold Z P D θ := by
  unfold RMRetainedAggregation.cutoff RMTailCutoff.threshold RMTailCutoff.length
  change 8 * Z ^ θ * D ^ 2 * P / Z = Z ^ θ * (8 * D ^ 2 * P / Z)
  ring

theorem retained_eq (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : ThetaBranch.UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (H : A.V → ℝ → ℂ) (h d : A.Exterior) (Z P D θ : ℝ) :
    RMRetainedAggregation.retained A G U σ ψ L H h d Z
        (RMRetainedAggregation.cutoff Z P D θ) =
      RMTailCutoff.retained A G U σ ψ L H h d Z P D θ := by
  rw [RMRetainedAggregation.retained_eq_tsum, cutoff_eq_threshold]
  rfl

theorem expansion_square_le (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : ThetaBranch.UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (H : A.V → ℝ → ℂ) (h d : A.Exterior) (Z P D θ : ℝ) :
    ‖RMSeparatedExpansion.expansion A G U σ ψ L H h d Z‖ ^ 2 ≤
      2 * ‖RMRetainedAggregation.retained A G U σ ψ L H h d Z
          (RMRetainedAggregation.cutoff Z P D θ)‖ ^ 2 +
        2 * ‖RMTailCutoff.tail A G U σ ψ L H h d Z P D θ‖ ^ 2 := by
  classical
  by_cases hs : Summable (fun i : RMSeparatedExpansion.Index A h =>
      RMSeparatedExpansion.summand A G U σ ψ L H i.1.val d i.2 Z)
  · have he : RMSeparatedExpansion.expansion A G U σ ψ L H h d Z =
        RMTailCutoff.retained A G U σ ψ L H h d Z P D θ +
          RMTailCutoff.tail A G U σ ψ L H h d Z P D θ := by
      have hr := hs.indicator {i | RMTailCutoff.frozenNorm A i.1.val i.2 ≤
        RMTailCutoff.threshold Z P D θ}
      have ht := hs.indicator {i | RMTailCutoff.threshold Z P D θ <
        RMTailCutoff.frozenNorm A i.1.val i.2}
      have he := hr.tsum_add ht
      simp only [Set.indicator_apply, Set.mem_setOf_eq] at he
      unfold RMSeparatedExpansion.expansion RMTailCutoff.retained RMTailCutoff.tail
      rw [← he]
      apply tsum_congr
      intro i
      by_cases hi : RMTailCutoff.frozenNorm A i.1.val i.2 ≤
          RMTailCutoff.threshold Z P D θ
      · simp [hi, not_lt.mpr hi]
      · simp [hi, lt_of_not_ge hi]
    rw [he, retained_eq]
    have hn := norm_add_le (RMTailCutoff.retained A G U σ ψ L H h d Z P D θ)
      (RMTailCutoff.tail A G U σ ψ L H h d Z P D θ)
    have hsq := sq_nonneg (‖RMTailCutoff.retained A G U σ ψ L H h d Z P D θ‖ -
      ‖RMTailCutoff.tail A G U σ ψ L H h d Z P D θ‖)
    have hn0 := norm_nonneg (RMTailCutoff.retained A G U σ ψ L H h d Z P D θ +
      RMTailCutoff.tail A G U σ ψ L H h d Z P D θ)
    nlinarith [norm_nonneg (RMTailCutoff.retained A G U σ ψ L H h d Z P D θ),
      norm_nonneg (RMTailCutoff.tail A G U σ ψ L H h d Z P D θ)]
  · rw [RMSeparatedExpansion.expansion, tsum_eq_zero_of_not_summable hs, norm_zero,
      zero_pow (by decide : 2 ≠ 0)]
    positivity

theorem separatedSquareMass_le (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : ThetaBranch.UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (L : Fˣ →* ℂ) (H : A.V → ℝ → ℂ) (Z P D θ : ℝ) :
    separatedSquareMass A G U σ ψ L H Z P D ≤
      2 * RMRetainedAggregation.totalSquareMass A G U σ ψ L H Z P D
          (RMRetainedAggregation.cutoff Z P D θ) +
        2 * (∑' h : exteriorPowerfulDyad A.cS P,
          ∑' d : RMRetainedAggregation.rowDyad A h.val D,
            ‖RMTailCutoff.tail A G U σ ψ L H h.val d.val.val Z P D θ‖ ^ 2) := by
  letI := (exteriorPowerfulDyad_finite A.cS P).fintype
  have hrow : ∀ h : exteriorPowerfulDyad A.cS P,
      (∑' d : RMRetainedAggregation.rowDyad A h.val D,
        ‖RMSeparatedExpansion.expansion A G U σ ψ L H h.val d.val.val Z‖ ^ 2) ≤
      2 * RMRetainedAggregation.rowSquareMass A G U σ ψ L H h.val Z D
          (RMRetainedAggregation.cutoff Z P D θ) +
        2 * (∑' d : RMRetainedAggregation.rowDyad A h.val D,
          ‖RMTailCutoff.tail A G U σ ψ L H h.val d.val.val Z P D θ‖ ^ 2) := by
    intro h
    letI := (RMRetainedAggregation.rowDyad_finite A h.val D).fintype
    calc
      _ ≤ ∑' d : RMRetainedAggregation.rowDyad A h.val D,
          (2 * ‖RMRetainedAggregation.retained A G U σ ψ L H h.val d.val.val Z
            (RMRetainedAggregation.cutoff Z P D θ)‖ ^ 2 +
            2 * ‖RMTailCutoff.tail A G U σ ψ L H h.val d.val.val Z P D θ‖ ^ 2) :=
        Summable.tsum_le_tsum (fun d => expansion_square_le A G U σ ψ L H
          h.val d.val.val Z P D θ) (Summable.of_finite) (Summable.of_finite)
      _ = _ := by
        rw [Summable.tsum_add (Summable.of_finite) (Summable.of_finite),
          tsum_mul_left, tsum_mul_left]
        simp only [RMRetainedAggregation.rowSquareMass, finsum_eq_sum_of_fintype, tsum_fintype]
  calc
    _ ≤ ∑' h : exteriorPowerfulDyad A.cS P,
        (2 * RMRetainedAggregation.rowSquareMass A G U σ ψ L H h.val Z D
          (RMRetainedAggregation.cutoff Z P D θ) +
        2 * (∑' d : RMRetainedAggregation.rowDyad A h.val D,
          ‖RMTailCutoff.tail A G U σ ψ L H h.val d.val.val Z P D θ‖ ^ 2)) :=
      Summable.tsum_le_tsum hrow (Summable.of_finite) (Summable.of_finite)
    _ = _ := by
      rw [Summable.tsum_add (Summable.of_finite) (Summable.of_finite),
        tsum_mul_left, tsum_mul_left]
      simp only [RMRetainedAggregation.totalSquareMass, finsum_eq_sum_of_fintype, tsum_fintype]

theorem compact_separated_square_bound
    (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : ThetaBranch.UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (L : A.UnitQuotient → Fˣ →* ℂ)
    (hL : ∀ (u : A.UnitQuotient) (x : Fˣ), ‖L u x‖ = 1)
    (H : A.UnitQuotient → A.V → ℝ → ℂ)
    (hH : RMSeparatedExpansion.FiniteProfileFamily A H)
    (M Cstar ε : ℝ) (hM : 1 < M) (hCstar : 0 < Cstar) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (u : A.UnitQuotient) (Z P D : ℝ),
      1 ≤ Z → Z ≤ 2 → 1 ≤ P → 1 ≤ D → P * D ≤ Cstar * Z ^ M →
      separatedSquareMass A G U σ ψ (L u) (H u) Z P D ≤
        K * Z ^ ε * Real.sqrt P * (D + D ^ 2 * P / Z) := by
  obtain ⟨K, hK, hk⟩ := RMParameterAbsorption.compact_expansion_square_bound
    A G U σ ψ hψ L hL H hH M Cstar hM hCstar
  refine ⟨K, hK, ?_⟩
  intro u Z P D hZ hZ2 hP hD hPD
  have hb : separatedSquareMass A G U σ ψ (L u) (H u) Z P D ≤
      K * Real.sqrt P * D := hk Z P D hZ hZ2 hP hD hPD u
  have hzpow : 1 ≤ Z ^ ε := Real.one_le_rpow hZ hε.le
  have hD' : D ≤ D + D ^ 2 * P / Z := by
    have : 0 ≤ D ^ 2 * P / Z := by positivity
    linarith
  calc
    _ ≤ K * Real.sqrt P * D := hb
    _ = K * 1 * Real.sqrt P * D := by ring
    _ ≤ _ := by gcongr

theorem separated_mean_square_bound_of_tail
    (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : ThetaBranch.UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (L : A.UnitQuotient → Fˣ →* ℂ)
    (hL : ∀ (u : A.UnitQuotient) (x : Fˣ), ‖L u x‖ = 1)
    (H : A.UnitQuotient → A.V → ℝ → ℂ)
    (hH : RMSeparatedExpansion.FiniteProfileFamily A H)
    (𝓕 : QuadraticHeckeFamily F A.cS)
    (h𝓕 : RMRetainedAggregation.QuadraticFamilyCompatibility A G σ 𝓕)
    (htail : ∀ (B b : ℝ), 1 < B → 0 < b →
      ∃ K : ℝ, 0 < K ∧ ∀ (u : A.UnitQuotient) (Z P D θ : ℝ),
        2 ≤ Z → 1 ≤ P → 1 ≤ D → 0 < θ →
        (∑' h : exteriorPowerfulDyad A.cS P,
          ∑' d : RMRetainedAggregation.rowDyad A h.val D,
            ‖RMTailCutoff.tail A G U σ ψ (L u) (H u) h.val d.val.val Z P D θ‖ ^ 2) ≤
          K * P ^ ((1 / 2 : ℝ) + 2 * b) * D * RMTailCutoff.length Z P D ^ 2 *
            RMTailCutoff.gain Z P D θ ^ (-2 * (B - 1)))
    (M Cstar ε : ℝ) (hM : 1 < M) (hCstar : 0 < Cstar) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (u : A.UnitQuotient) (Z P D : ℝ),
      1 ≤ Z → 1 ≤ P → 1 ≤ D → P * D ≤ Cstar * Z ^ M →
      separatedSquareMass A G U σ ψ (L u) (H u) Z P D ≤
        K * Z ^ ε * Real.sqrt P * (D + D ^ 2 * P / Z) := by
  obtain ⟨θ, b₁, b₂, b₃, b, B, Ka, hθ, hb₁, hb₂, hb₃, hb, hB, hKa,
    _, _, ha⟩ := RMParameterAbsorption.scalar_parameter_absorption M Cstar ε hM hCstar hε
  obtain ⟨Kr, hKr, hr⟩ := RMRetainedAggregation.retained_total_square_bound
    A G U σ ψ hψ L hL H hH 𝓕 h𝓕 b₁ b₂ hb₁ hb₂
  obtain ⟨Kt, hKt, ht⟩ := htail B b hB hb
  obtain ⟨Kc, hKc, hc⟩ := compact_separated_square_bound A G U σ ψ hψ
    L hL H hH M Cstar ε hM hCstar hε
  refine ⟨Kc + 2 * (Kr + Kt) * Ka, by positivity, ?_⟩
  intro u Z P D hZ hP hD hPD
  have hscale : 0 ≤ Z ^ ε * Real.sqrt P * (D + D ^ 2 * P / Z) := by positivity
  by_cases hZ2 : 2 ≤ Z
  · have ha' := ha Z P D hZ2 hP hD hPD
    have hret : RMRetainedAggregation.totalSquareMass A G U σ ψ (L u) (H u)
        Z P D (RMRetainedAggregation.cutoff Z P D θ) ≤
        Kr * Ka * Z ^ ε * Real.sqrt P * (D + D ^ 2 * P / Z) := by
      by_cases hR : 1 ≤ RMRetainedAggregation.cutoff Z P D θ
      · have habs := ha'.1
        rw [← cutoff_eq_threshold] at habs
        calc
          _ ≤ Kr * (P ^ ((1 / 2 : ℝ) + 2 * b₁) *
              Real.log (2 * RMRetainedAggregation.cutoff Z P D θ) ^ 4 *
              (D + RMRetainedAggregation.cutoff Z P D θ) *
              (D * RMRetainedAggregation.cutoff Z P D θ) ^ b₂) := by
            simpa only [Real.rpow_eq_pow, mul_assoc] using hr u Z P D θ hZ2 hP hD hθ hR
          _ ≤ Kr * (Ka * Z ^ ε * Real.sqrt P * (D + D ^ 2 * P / Z)) :=
            mul_le_mul_of_nonneg_left (habs hR) hKr.le
          _ = _ := by ring
      · have hzero : RMRetainedAggregation.totalSquareMass A G U σ ψ (L u) (H u)
            Z P D (RMRetainedAggregation.cutoff Z P D θ) = 0 := by
          unfold RMRetainedAggregation.totalSquareMass RMRetainedAggregation.rowSquareMass
          simp only [RMRetainedAggregation.retained_eq_zero_of_cutoff_lt_one A G U σ ψ
            (L u) (H u) _ _ _ _ (lt_of_not_ge hR), norm_zero,
            zero_pow (by decide : 2 ≠ 0), finsum_zero]
        rw [hzero]
        positivity
    have htail' : (∑' h : exteriorPowerfulDyad A.cS P,
        ∑' d : RMRetainedAggregation.rowDyad A h.val D,
          ‖RMTailCutoff.tail A G U σ ψ (L u) (H u) h.val d.val.val Z P D θ‖ ^ 2) ≤
        Kt * Ka * Z ^ ε * Real.sqrt P * (D + D ^ 2 * P / Z) := by
      have hD' : D ≤ D + D ^ 2 * P / Z := by
        have : 0 ≤ D ^ 2 * P / Z := by positivity
        linarith
      calc
        _ ≤ Kt * (P ^ ((1 / 2 : ℝ) + 2 * b) * D * RMTailCutoff.length Z P D ^ 2 *
            RMTailCutoff.gain Z P D θ ^ (-2 * (B - 1))) := by
          simpa only [mul_assoc] using ht u Z P D θ hZ2 hP hD hθ
        _ ≤ Kt * (Ka * Z ^ ε * Real.sqrt P * D) :=
          mul_le_mul_of_nonneg_left ha'.2 hKt.le
        _ ≤ Kt * (Ka * Z ^ ε * Real.sqrt P * (D + D ^ 2 * P / Z)) := by gcongr
        _ = _ := by ring
    calc
      _ ≤ 2 * RMRetainedAggregation.totalSquareMass A G U σ ψ (L u) (H u) Z P D
          (RMRetainedAggregation.cutoff Z P D θ) +
          2 * (∑' h : exteriorPowerfulDyad A.cS P,
            ∑' d : RMRetainedAggregation.rowDyad A h.val D,
              ‖RMTailCutoff.tail A G U σ ψ (L u) (H u) h.val d.val.val Z P D θ‖ ^ 2) :=
        separatedSquareMass_le A G U σ ψ (L u) (H u) Z P D θ
      _ ≤ 2 * (Kr * Ka * Z ^ ε * Real.sqrt P * (D + D ^ 2 * P / Z)) +
          2 * (Kt * Ka * Z ^ ε * Real.sqrt P * (D + D ^ 2 * P / Z)) := by gcongr
      _ = 2 * (Kr + Kt) * Ka *
          (Z ^ ε * Real.sqrt P * (D + D ^ 2 * P / Z)) := by ring
      _ ≤ (Kc + 2 * (Kr + Kt) * Ka) *
          (Z ^ ε * Real.sqrt P * (D + D ^ 2 * P / Z)) := by
        apply mul_le_mul_of_nonneg_right (by nlinarith [mul_pos (add_pos hKr hKt) hKa]) hscale
      _ = _ := by ring
  · calc
      _ ≤ Kc * Z ^ ε * Real.sqrt P * (D + D ^ 2 * P / Z) :=
        hc u Z P D hZ (le_of_not_ge hZ2) hP hD hPD
      _ = Kc * (Z ^ ε * Real.sqrt P * (D + D ^ 2 * P / Z)) := by ring
      _ ≤ (Kc + 2 * (Kr + Kt) * Ka) *
          (Z ^ ε * Real.sqrt P * (D + D ^ 2 * P / Z)) := by
        apply mul_le_mul_of_nonneg_right (by nlinarith [mul_pos (add_pos hKr hKt) hKa]) hscale
      _ = _ := by ring

theorem separated_mean_square_bound
    (A : SArithmeticData F) (G : AllowedRecipe A)
    (U : ThetaBranch.UnitRepresentatives A) (σ : F →+* ℂ)
    (ψ : ∀ p : ExteriorPrime A, AddChar (DHCubic.Residue F p.val) ℂ)
    (hψ : ∀ p : ExteriorPrime A, (ψ p).IsPrimitive)
    (L : A.UnitQuotient → Fˣ →* ℂ)
    (hL : ∀ (u : A.UnitQuotient) (x : Fˣ), ‖L u x‖ = 1)
    (H : A.UnitQuotient → A.V → ℝ → ℂ)
    (hH : RMSeparatedExpansion.FiniteProfileFamily A H)
    (𝓕 : QuadraticHeckeFamily F A.cS)
    (h𝓕 : RMRetainedAggregation.QuadraticFamilyCompatibility A G σ 𝓕)
    (M Cstar ε : ℝ) (hM : 1 < M) (hCstar : 0 < Cstar) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (u : A.UnitQuotient) (Z P D : ℝ),
      1 ≤ Z → 1 ≤ P → 1 ≤ D → P * D ≤ Cstar * Z ^ M →
      separatedSquareMass A G U σ ψ (L u) (H u) Z P D ≤
        K * Z ^ ε * Real.sqrt P * (D + D ^ 2 * P / Z) := by
  apply separated_mean_square_bound_of_tail A G U σ ψ hψ L hL H hH 𝓕 h𝓕
    _ M Cstar ε hM hCstar hε
  intro B b hB hb
  obtain ⟨Kj, hKj, hj⟩ := ReflectedMomentSubpowerMajorants.joint_subpower_majorant A b hb
  obtain ⟨Kt, hKt, ht⟩ := RMTailCutoff.numerical_tail_from_joint_majorant
    A G U σ ψ hψ L hL H hH B b hB Kj hKj hj
  obtain ⟨Cc, hCc, hc⟩ := ReflectedMomentSubpowerMajorants.dyadic_square_mass_of_pointwise A b hb
  refine ⟨Cc * Kt ^ 2, by positivity, ?_⟩
  intro u Z P D θ hZ hP hD hθ
  have hZ0 : 0 < Z := by linarith
  have hl : 0 < RMTailCutoff.length Z P D := by
    unfold RMTailCutoff.length
    positivity
  have hg : 0 < RMTailCutoff.gain Z P D θ :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hZ0 θ) (le_max_left _ _)
  have hpoint := hc P D
    (Kt * RMTailCutoff.length Z P D *
      RMTailCutoff.gain Z P D θ ^ (-(B - 1))) hP hD (by positivity)
    (fun h d => RMTailCutoff.tail A G U σ ψ (L u) (H u) h d.val Z P D θ)
    (by
      intro h hh d hd
      have hd' : d ∈ RMTailCutoff.rowDyad A h D := hd
      have ht' := ht Z P D θ hZ hP hD hθ h hh d hd' u
      simpa only [mul_assoc, mul_left_comm, mul_comm] using ht')
  calc
    _ ≤ Cc * P ^ ((1 / 2 : ℝ) + 2 * b) * D *
        (Kt * RMTailCutoff.length Z P D *
          RMTailCutoff.gain Z P D θ ^ (-(B - 1))) ^ 2 := hpoint
    _ = _ := by
      rw [mul_pow, mul_pow,
        ← Real.rpow_two (RMTailCutoff.gain Z P D θ ^ (-(B - 1))),
        ← Real.rpow_mul hg.le (-(B - 1)) 2]
      rw [show -(B - 1) * (2 : ℝ) = -2 * (B - 1) by ring]
      ring

end
end DedekindZetaZeroFree.ReflectedMoment

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.PrincipalProbeAndSeparatedMellinSeries
section







namespace DedekindZetaZeroFree
namespace NormalizedProbe
noncomputable section
open scoped NumberField Classical
open MeasureTheory

variable {F : Type} [Field F] [NumberField F]

def asLocalPoint (A : SArithmeticData F) (t : A.G) : SLocalProduct F A.Sf :=
  A.localToAdditive t

def rowB (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (m : A.R) (Z : ℝ) : ℂ :=
  if hm : m = 0 then 0 else ThetaReflectionData.forwardB A D ⟨m, hm⟩ Z

def gaussRow (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (s : A.Exterior) (m : A.R) : ℂ := by
  letI := D.finiteResidue (D.generator s) (D.generates s).1
  exact (Real.sqrt (A.exteriorNorm s) : ℂ)⁻¹ *
    FiniteTransform.gaussSum A.R.toSubring (D.generator s)
      (D.character (D.generator s)) D.additiveCharacter (-m)

def radialSection (A : SArithmeticData F) (T : ℝ) : A.G :=
  if hT : 0 < T then A.radialSection T hT else 1

structure DomainData (A : SArithmeticData F) where
  domain : Set A.G1
  measurable : @MeasurableSet A.G1 (borel A.G1) domain
  relativelyCompact : IsCompact (closure domain)
  fundamental : ∀ t : A.G1, ∃! γ : A.Gamma1, (γ : A.G1) * t ∈ domain
  measure : @Measure A.G1 (borel A.G1)
  haar : @Measure.IsHaarMeasure A.G1 _ _ (borel A.G1) measure

def integrand (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (P : DomainData A) (W0 : SLocalProduct F A.Sf → ℂ)
    (W1 : ProbeRealAnnularWeight) (X Y Z : ℝ) (t : A.G1) : ℂ :=
  (Y⁻¹ : ℂ) * ∑' s : A.Exterior,
    ((W1 (A.exteriorNorm s / Y) : ℂ) *
      (Real.sqrt (A.exteriorNorm s * X) : ℂ)⁻¹) *
      ∑' m : A.R,
        gaussRow A D s m *
          W0 (sLocalDiagonal F A.Sf (m : F) *
            asLocalPoint A (((t : A.G) * radialSection A (A.exteriorNorm s * X))⁻¹)) *
          rowB A D m Z

def probe (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (P : DomainData A) (W0 : SLocalProduct F A.Sf → ℂ)
    (W1 : ProbeRealAnnularWeight) (X Y Z : ℝ) : ℂ := by
  letI : MeasurableSpace A.G1 := borel A.G1
  exact ∫ t in P.domain, integrand A D P W0 W1 X Y Z t ∂P.measure

structure FrequencyRepresentatives (A : SArithmeticData F)
    (G : ThetaBranch.AllowedRecipe A)
    (U : ThetaBranch.UnitRepresentatives A) where
  reps : Set (ThetaReflectionData.Row A)
  containsOne : (⟨(1 : A.R), one_ne_zero⟩ : ThetaReflectionData.Row A) ∈ reps
  sixthFree : ∀ u ∈ reps, ∀ p : ThetaBranch.ExteriorPrime A,
    0 ≤ ThetaBranch.order p.val (ThetaReflectionData.rowUnit A u) ∧
      ThetaBranch.order p.val (ThetaReflectionData.rowUnit A u) < 6
  unitClasses : ∀ ε : A.UnitQuotient, ∃ u ∈ reps, ∃ γ : A.U,
    ThetaReflectionData.rowUnit A u =
      (U.representative ε).val * γ.val ^ 6
  factorization : ∀ h : ThetaReflectionData.Row A,
    ∃! x : {u // u ∈ reps} × A.Exterior,
      ∃ γ : A.U, ThetaReflectionData.rowUnit A h =
        ThetaReflectionData.rowUnit A x.1.val * G.generator x.2 ^ 6 * γ.val ^ 6

def exteriorSexticRowCharacter (A : SArithmeticData F) (σ : F →+* ℂ)
    (I : A.Exterior) (t : A.R) : ℂ :=
  if ht : t = 0 then
    if I.val = ⊤ then 1 else 0
  else
    ∏ p ∈ (ThetaBranch.support I.val).attach,
      (ThetaBranch.symbol A σ
        ⟨p.val, ThetaBranch.support_outside A I p.val p.property⟩
        (ThetaReflectionData.rowUnit A ⟨t, ht⟩)) ^
          (idealPrimeExponent p.val.asIdeal I.val)

structure PrincipalData (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces) where
  principal : η.IsPrincipal
  correction : A.GaussCorrectionOutput σ η hS
  principalIdele : correction.η_id = 1
  coefficients : ComparisonPoissonCoefficientData F A
  allowed : ThetaBranch.AllowedRecipe A
  sameComplement : allowed.B = correction.B
  sameGenerator : ∀ I, (allowed.generator I : F) = (coefficients.generator I : F)
  exteriorCharacters : ∀ (I : A.Exterior) (a t : A.R), A.Generates I a →
    coefficients.character a (FiniteTransform.residueMap A.R.toSubring a t) =
      exteriorSexticRowCharacter A σ I t
  theta_principal : ∀ m : ThetaReflectionData.Row A,
    coefficients.theta m.val =
      (A.correctionLS correction.Λ correction.G 1
        (A.diagonal (ThetaReflectionData.rowUnit A m)) : ℂ)
  gammaTwo_recipe : ThetaReflectionData.GammaTwoCompatibility A coefficients
  sixthUnitCharacters : ThetaReflectionData.SixthUnitCharacterCompatibility A coefficients
  unitReps : ThetaBranch.UnitRepresentatives A
  frequencies : FrequencyRepresentatives A allowed unitReps
  domain : DomainData A
  finiteTrace : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle
  continuousTrace : ∀ v, Continuous (finiteTrace v)
  traceCompatible : ProbeAdditive.TraceCompatible F A.Sf finiteTrace
  sameTrace : ∀ x : F, coefficients.additiveCharacter x =
    ProbeAdditive.phase F A.Sf finiteTrace (sLocalDiagonal F A.Sf x)
  additiveMeasure : @Measure (SLocalProduct F A.Sf) (borel _)
  additiveHaar : @Measure.IsAddHaarMeasure (SLocalProduct F A.Sf) _ _ (borel _)
    additiveMeasure
  multiplicativeMeasure : @Measure (SLocalProduct F A.Sf)ˣ
    (@Units.instMeasurableSpace (SLocalProduct F A.Sf) _ (borel _))
  multiplicativeHaar : @Measure.IsHaarMeasure (SLocalProduct F A.Sf)ˣ _ _
    (@Units.instMeasurableSpace (SLocalProduct F A.Sf) _ (borel _)) multiplicativeMeasure
  W0 : SLocalProduct F A.Sf → ℂ
  W1 : ProbeRealAnnularWeight
  annular : ProbeWeight.IsAnnularTensor F A.Sf W0
  compactSupport : HasCompactSupport W0
  supportUnits : tsupport W0 ⊆ {x | IsUnit x}
  nonzero : W0 ≠ 0
  zeroFrequency : ProbeWeight.fourier F A.Sf finiteTrace additiveMeasure W0 0 = 0
  nonzeroMellin : ProbeWeight.fourierMellin F A.Sf finiteTrace additiveMeasure
    multiplicativeMeasure W0 (1 / 6) ≠ 0

def principalProbe (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : PrincipalData A σ η hS) (X Y Z : {x : ℝ // 0 < x}) : ℂ :=
  probe A P.coefficients P.domain P.W0 P.W1 X.val Y.val Z.val

def separatedMellinSeries (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A)
    (u : A.R) (ξ w z : ℂ) : ℂ :=
  comparisonEulerPoissonSeries F A D u ξ w z

theorem separatedMellinSeries_eq_tsum (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A)
    (u : A.R) (ξ w z : ℂ) :
    separatedMellinSeries A D u ξ w z =
      ∑' i : ExteriorSquarefreeIdeal A.cS × A.Exterior × A.Exterior × A.Exterior,
        comparisonEulerPoissonSummand F A D u ξ w z i.1 i.2.1 i.2.2.1 i.2.2.2 := rfl

def principalSeparatedMellinSeries (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : PrincipalData A σ η hS)
    (u : {u // u ∈ P.frequencies.reps}) (ξ w z : ℂ) : ℂ :=
  separatedMellinSeries A P.coefficients u.val.val ξ w z

theorem rowB_nonzero (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) (m : ThetaReflectionData.Row A)
    (Z : ℝ) : rowB A D m.val Z = ThetaReflectionData.forwardB A D m Z := by
  simp only [rowB, dif_neg m.property]

end
end NormalizedProbe
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.PrincipalFiniteTrace
section







noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.NormalizedProbe.PrincipalData

theorem finiteSf_Sinteger_diagonal_denseRange {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) :
    DenseRange (fun r : A.R => fun v : ↥A.Sf =>
      algebraMap F (v.val.adicCompletion F) (r : F)) := by
  exact PoissonSFiniteDensity.diagonal_denseRange F A.Sf

private theorem archPhase_eq_trace {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (x : InfiniteAdeleRing F) :
    ProbeAdditive.archPhase F x = ∏ w, (archTraceCharacter w (x w) : ℂ) := by
  simp only [archTraceCharacter_of_isComplex _ (A.complex_place _), Circle.coe_exp,
    InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply]
  rw [ProbeAdditive.archPhase, ← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_sum, Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_ofNat]
  apply Finset.sum_congr rfl
  intro w hw
  ring

set_option backward.isDefEq.respectTransparency false in

theorem finiteTrace_eq_localTraceCharacter {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (ι : F →+* ℂ) (η : RayClassCharacter F A.modulus)
    (hS : A.ContainsTraceBadPlaces) (P : PrincipalData A ι η hS) (v : ↥A.Sf) :
    P.finiteTrace v = ResidueTrace.localTraceCharacter v.val := by
  let f (y : (w : ↥A.Sf) → w.val.adicCompletion F) : ℂ :=
    ∏ w, (P.finiteTrace w (y w) : ℂ)
  let g (y : (w : ↥A.Sf) → w.val.adicCompletion F) : ℂ :=
    ∏ w, (ResidueTrace.localTraceCharacter w.val (y w) : ℂ)
  have hf : Continuous f := by
    apply continuous_finsetProd
    intro w hw
    exact continuous_subtype_val.comp ((P.continuousTrace w).comp (continuous_apply w))
  have hg : Continuous g := by
    apply continuous_finsetProd
    intro w hw
    exact continuous_subtype_val.comp
      ((ResidueTrace.continuous_localTraceCharacter w.val).comp (continuous_apply w))
  have heq : f = g := (finiteSf_Sinteger_diagonal_denseRange A).equalizer hf hg (by
    funext r
    have hp := P.traceCompatible r
    have hc := congrArg (fun z : Circle => (z : ℂ)) (A.eS_integer hS r)
    simp only [ProbeAdditive.TraceCompatible, ProbeAdditive.phase,
      sIntegerDiagonal_apply] at hp
    change ProbeAdditive.archPhase F (sLocalDiagonal F A.Sf (r : F)).1 *
      f (fun w => algebraMap F (w.val.adicCompletion F) (r : F)) = 1 at hp
    change (A.eS (sLocalDiagonal F A.Sf (r : F)) : ℂ) = (1 : ℂ) at hc
    change (((∏ w : InfinitePlace F, archTraceCharacter w (algebraMap F w.Completion (r : F))) *
      (∏ w : ↥A.Sf, ResidueTrace.localTraceCharacter w.val
        (algebraMap F (w.val.adicCompletion F) (r : F))) : Circle) : ℂ) = 1 at hc
    simp only [Circle.coe_mul] at hc
    change Circle.coeHom (∏ w : InfinitePlace F,
        archTraceCharacter w (algebraMap F w.Completion (r : F))) *
      Circle.coeHom (∏ w : ↥A.Sf, ResidueTrace.localTraceCharacter w.val
        (algebraMap F (w.val.adicCompletion F) (r : F))) = 1 at hc
    rw [map_prod, map_prod] at hc
    change (∏ w : InfinitePlace F, (archTraceCharacter w
      (algebraMap F w.Completion (r : F)) : ℂ)) *
      g (fun w => algebraMap F (w.val.adicCompletion F) (r : F)) = 1 at hc
    rw [← archPhase_eq_trace A] at hc
    have hn : ProbeAdditive.archPhase F (sLocalDiagonal F A.Sf (r : F)).1 ≠ 0 :=
      Complex.exp_ne_zero _
    exact mul_left_cancel₀ hn (hp.trans hc.symm))
  ext x
  let y : (w : ↥A.Sf) → w.val.adicCompletion F := Pi.single v x
  have h := congr_fun heq y
  have prod_single (e : (w : ↥A.Sf) → AddChar (w.val.adicCompletion F) Circle) :
      (∏ w : ↥A.Sf, (e w (y w) : ℂ)) = (e v x : ℂ) := by
    rw [Finset.prod_eq_single v]
    · simp [y]
    · intro w hw hwv
      simp [y, Pi.single_eq_of_ne hwv]
    · simp
  change (∏ w : ↥A.Sf, (P.finiteTrace w (y w) : ℂ)) =
    (∏ w : ↥A.Sf, (ResidueTrace.localTraceCharacter w.val (y w) : ℂ)) at h
  rw [prod_single, prod_single] at h
  exact h

theorem finiteTrace_ne_one {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) (ι : F →+* ℂ) (η : RayClassCharacter F A.modulus)
    (hS : A.ContainsTraceBadPlaces) (P : PrincipalData A ι η hS) (v : ↥A.Sf) :
    ∃ x : v.val.adicCompletion F, P.finiteTrace v x ≠ 1 := by
  rw [finiteTrace_eq_localTraceCharacter A ι η hS P v]
  letI := (ResidueTrace.baseEmbedding v.val).toAlgebra
  letI := ResidueTrace.localTrace_finite v.val
  obtain ⟨x, hx⟩ := Algebra.trace_surjective ℚ_[ResidueTrace.rationalPrimeBelow v.val]
    (v.val.adicCompletion F)
    (((ResidueTrace.rationalPrimeBelow v.val).1 : ℚ)⁻¹ :
      ℚ_[ResidueTrace.rationalPrimeBelow v.val])
  refine ⟨x, ?_⟩
  change rationalPadicCharacter (ResidueTrace.rationalPrimeBelow v.val)
    (Algebra.trace ℚ_[ResidueTrace.rationalPrimeBelow v.val]
      (v.val.adicCompletion F) x) ≠ 1
  rw [hx]
  exact rationalPadicCharacter_inv_prime_ne_one _

end DedekindZetaZeroFree.NormalizedProbe.PrincipalData

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.ResidueSymbols.Sextic.PrincipalExteriorCharacter
section






namespace DedekindZetaZeroFree.NormalizedProbe

noncomputable section
open scoped NumberField Classical

variable {F : Type} [Field F] [NumberField F]

open NumberField IsDedekindDomain UniqueFactorizationMonoid
set_option backward.isDefEq.respectTransparency false

theorem principal_row_unitResidue_transport (A : SArithmeticData F) (p : ThetaBranch.ExteriorPrime A)
    (t : A.R) (ht : t ≠ 0) :
    ArithGaussCRT.exteriorQuotientEquiv A (ThetaBranch.primeIdeal A p)
      (ThetaBranch.unitResidue p.val (ThetaReflectionData.rowUnit A ⟨t, ht⟩)) =
        Ideal.Quotient.mk (A.extendIdeal (ThetaBranch.primeIdeal A p)) t := by
  let I := ThetaBranch.primeIdeal A p
  let E := ArithGaussCRT.exteriorQuotientEquiv A I
  obtain ⟨n, d, hd⟩ := p.val.exists_primeCompl_mul_eq_of_integer (t : F)
    (t.property p.val p.property)
  have hdv : p.val.valuation F (d : 𝓞 F) = 1 :=
    p.val.valuation_eq_one_iff_notMem.mpr d.property
  change (t : F) * (d : 𝓞 F) = (n : F) at hd
  have hnval : p.val.valuation F (n : F) = p.val.valuation F (t : F) := by
    rw [← hd, map_mul, hdv, mul_one]
  have hdiv : (t : F) = (n : F) / (d : 𝓞 F) := by
    exact (eq_div_iff (by
      intro hz
      have : (d : 𝓞 F) = 0 := RingOfIntegers.ext hz
      exact d.property (this ▸ p.val.asIdeal.zero_mem))).mpr hd
  have heq : Ideal.Quotient.mk (A.extendIdeal I) t *
      E (Ideal.Quotient.mk I.val (d : 𝓞 F)) = E (Ideal.Quotient.mk I.val n) := by
    rw [ArithGaussCRT.exteriorQuotientEquiv_mk,
      ArithGaussCRT.exteriorQuotientEquiv_mk, ← map_mul]
    congr 1
    apply Subtype.ext
    exact hd
  have hdq : Ideal.Quotient.mk I.val (d : 𝓞 F) ≠ 0 := by
    exact fun h => d.property (Ideal.Quotient.eq_zero_iff_mem.mp h)
  letI : I.val.IsMaximal := p.val.isMaximal
  letI : Field (𝓞 F ⧸ I.val) := Ideal.Quotient.field I.val
  have hred : E (Ideal.Quotient.mk I.val n / Ideal.Quotient.mk I.val (d : 𝓞 F)) =
      Ideal.Quotient.mk (A.extendIdeal I) t := by
    apply E.symm.injective
    rw [E.symm_apply_apply]
    apply (div_eq_iff hdq).mpr
    apply E.injective
    simpa only [map_mul, E.apply_symm_apply] using heq.symm
  by_cases hx : ThetaBranch.order p.val (ThetaReflectionData.rowUnit A ⟨t, ht⟩) = 0
  · have hn : n ∉ p.val.asIdeal := by
      apply p.val.valuation_eq_one_iff_notMem (K := F) |>.mp
      rw [hnval]
      have hh : WithZero.log (p.val.valuation F (t : F)) = 0 := neg_eq_zero.mp hx
      have hne : p.val.valuation F (t : F) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr (by exact_mod_cast ht)
      rw [← WithZero.exp_log hne, hh, WithZero.exp_zero]
    have hr : ThetaBranch.IsUnitResidue p.val
        (ThetaReflectionData.rowUnit A ⟨t, ht⟩)
        (Ideal.Quotient.mk I.val n / Ideal.Quotient.mk I.val (d : 𝓞 F)) :=
      ⟨n, d, hn, d.property, hdiv, rfl⟩
    have hu : ThetaBranch.unitResidue p.val (ThetaReflectionData.rowUnit A ⟨t, ht⟩) =
        Ideal.Quotient.mk I.val n / Ideal.Quotient.mk I.val (d : 𝓞 F) :=
      (ThetaBranch.existsUnique_unitResidue p.val
      (ThetaReflectionData.rowUnit A ⟨t, ht⟩) hx).unique
      (by simpa only [ThetaBranch.unitResidue, dif_pos hx] using
        (ThetaBranch.existsUnique_unitResidue p.val
          (ThetaReflectionData.rowUnit A ⟨t, ht⟩) hx).exists.choose_spec) hr
    rw [hu]
    exact hred
  · have hn : n ∈ p.val.asIdeal := by
      by_contra hn
      apply hx
      change -WithZero.log (p.val.valuation F (t : F)) = 0
      rw [← hnval, p.val.valuation_eq_one_iff_notMem.mpr hn]
      simp
    rw [ThetaBranch.unitResidue, dif_neg hx, map_zero]
    have hnq : Ideal.Quotient.mk I.val n = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hn
    simpa only [hnq, zero_div, map_zero] using hred

theorem principal_prime_residueCharacter_transport
    (A : SArithmeticData F) (σ : F →+* ℂ) (p : ThetaBranch.ExteriorPrime A)
    (y : DHCubic.Residue F p.val) :
    ThetaBranch.residueCharacter A σ p y =
      A.sexticResiduePowerChar σ (ThetaBranch.primeIdeal A p) 1
        (ArithGaussCRT.exteriorQuotientEquiv A (ThetaBranch.primeIdeal A p) y) := by
  let I := ThetaBranch.primeIdeal A p
  let E := ArithGaussCRT.exteriorQuotientEquiv A I
  let χ := (DHCubic.existsUnique_normalizedSextic F A p.val p.property).exists.choose
  letI : Nontrivial (𝓞 F ⧸ I.val) := Ideal.Quotient.nontrivial_iff.mpr p.val.isPrime.ne_top
  have hχ := (DHCubic.existsUnique_normalizedSextic F A p.val p.property).exists.choose_spec
  have hpow : SArithmeticData.sexticExponent (1 : ℤ) = 1 := by decide
  simp only [SArithmeticData.sexticResiduePowerChar, hpow, pow_one]
  change σ (algebraMap (𝓞 F) F (χ y)) = _
  by_cases hy : y = 0
  · subst y
    have hnu : ¬ IsUnit (E 0) := by
      intro hu
      have hh := hu.map E.symm.toRingHom
      change IsUnit (E.symm (E 0)) at hh
      rw [E.symm_apply_apply] at hh
      exact not_isUnit_zero hh
    rw [MulChar.map_zero, map_zero, map_zero, MulChar.map_nonunit _ hnu]
  · let u := Units.map E.toMonoidHom (Units.mk0 y hy)
    have hu : (u : A.R ⧸ A.extendIdeal I) = E y := rfl
    obtain ⟨j, hj, hej, hred⟩ := A.sexticResidueFamily_normalized.2.1 I p.val rfl u
    obtain ⟨⟨k, hk, hek⟩, hrek⟩ := hχ y hy
    have hcard : Nat.card (A.R ⧸ A.extendIdeal I) = Fintype.card (DHCubic.Residue F p.val) := by
      rw [← Nat.card_eq_fintype_card]
      exact (Nat.card_congr E.toEquiv).symm
    have hredk : Ideal.Quotient.mk (A.extendIdeal I)
        (algebraMap (𝓞 F) A.R (A.primitive_zeta12.toInteger ^ (2 * k))) =
        (u : A.R ⧸ A.extendIdeal I) ^ ((Nat.card (A.R ⧸ A.extendIdeal I) - 1) / 6) := by
      rw [hu, hcard, ← ArithGaussCRT.exteriorQuotientEquiv_mk A I, ← hek]
      change E (Ideal.Quotient.mk p.val.asIdeal (χ y)) = _
      rw [hrek, map_pow]
    have hp := A.exterior_sextic_primitive I p.val.isPrime.ne_top
    have hjk : j = k := hp.pow_inj hj hk (by
      simpa only [← map_pow, pow_mul, map_pow] using hred.trans hredk.symm)
    rw [← hu, MulChar.ofUnitHom_coe]
    change σ (algebraMap (𝓞 F) F (χ y)) = σ ((A.sexticResidueFamily I u : F))
    rw [hej, hek, hjk, map_pow]
    exact congrArg (fun z : F => σ (z ^ (2 * k))) A.primitive_zeta12.coe_toInteger

theorem principal_prime_symbol_eq_sexticResiduePowerChar
    (A : SArithmeticData F) (σ : F →+* ℂ) (p : ThetaBranch.ExteriorPrime A)
    (t : A.R) (ht : t ≠ 0) :
    ThetaBranch.symbol A σ p (ThetaReflectionData.rowUnit A ⟨t, ht⟩) =
      A.sexticResiduePowerChar σ (ThetaBranch.primeIdeal A p) 1
        (Ideal.Quotient.mk (A.extendIdeal (ThetaBranch.primeIdeal A p)) t) := by
  rw [ThetaBranch.symbol, principal_prime_residueCharacter_transport,
    principal_row_unitResidue_transport]

private theorem char_one (A : SArithmeticData F) (σ : F →+* ℂ)
    (I : A.Exterior) (t : A.R) :
    A.sexticResiduePowerChar σ I 1 (Ideal.Quotient.mk (A.extendIdeal I) t) =
      σ (A.sexticResidue I t) := by
  have hp : SArithmeticData.sexticExponent (1 : ℤ) = 1 := by decide
  simp only [SArithmeticData.sexticResiduePowerChar, hp, pow_one]
  by_cases hx : IsUnit (Ideal.Quotient.mk (A.extendIdeal I) t)
  · change _ = σ (MulChar.ofUnitHom (A.sexticResidueFamily I) _)
    rw [← hx.unit_spec, MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe]
    rfl
  · rw [MulChar.map_nonunit _ hx]
    change 0 = σ (MulChar.ofUnitHom (A.sexticResidueFamily I) _)
    rw [MulChar.map_nonunit _ hx, map_zero]

 def primeEval (A : SArithmeticData F) (σ : F →+* ℂ) (t : A.R)
    (q : Ideal (𝓞 F)) : ℂ :=
  if h : q ≠ ⊥ ∧ q ⊔ A.cS = ⊤ then σ (A.sexticResidue ⟨q, h⟩ t) else 1

private theorem residue_factor (A : SArithmeticData F) (σ : F →+* ℂ)
    (I : A.Exterior) (t : A.R) :
    σ (A.sexticResidue I t) =
      ((normalizedFactors I.val).map (primeEval A σ t)).prod := by
  have hall : ∀ (a : Ideal (𝓞 F)) (J : A.Exterior), J.val = a →
      σ (A.sexticResidue J t) =
        ((normalizedFactors J.val).map (primeEval A σ t)).prod := by
    intro a
    induction a using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ =>
      intro J hJ
      exact (J.prop.1 hJ).elim
    | h₂ a ha =>
      intro J hJ
      have ht : J.val = ⊤ := hJ.trans (Ideal.isUnit_iff.mp ha)
      rw [show A.sexticResidue J t = 1 from A.residueValue_top _ J ht t, map_one]
      rw [ht, ← Ideal.one_eq_top, normalizedFactors_one]
      simp
    | h₃ a p ha hp ih =>
      intro J hJ
      have haS : a ⊔ A.cS = ⊤ := by
        apply top_unique
        rw [← J.prop.2]
        apply sup_le_sup_right
        rw [hJ]
        exact Ideal.mul_le_right
      have hpS : p ⊔ A.cS = ⊤ := by
        apply top_unique
        rw [← J.prop.2]
        apply sup_le_sup_right
        rw [hJ]
        exact Ideal.mul_le_left
      let Ia : A.Exterior := ⟨a, ha, haS⟩
      let Ip : A.Exterior := ⟨p, hp.ne_zero, hpS⟩
      rw [show A.sexticResidue J t = A.sexticResidue Ip t * A.sexticResidue Ia t from
        A.sexticResidueFamily_normalized.2.2 Ip Ia J hJ t, map_mul, ih Ia rfl]
      rw [hJ, normalizedFactors_mul hp.ne_zero ha,
        normalizedFactors_irreducible hp.irreducible, normalize_eq,
        Multiset.map_add, Multiset.prod_add, Multiset.map_singleton, Multiset.prod_singleton]
      simp only [primeEval, dif_pos (show p ≠ ⊥ ∧ p ⊔ A.cS = ⊤ from ⟨hp.ne_zero, hpS⟩)]
      rfl
  exact hall I.val I rfl

theorem exteriorSexticRowCharacter_eq_sexticResiduePowerChar
    (A : SArithmeticData F) (σ : F →+* ℂ) (I : A.Exterior) (t : A.R) :
    exteriorSexticRowCharacter A σ I t =
      A.sexticResiduePowerChar σ I 1 (Ideal.Quotient.mk (A.extendIdeal I) t) := by
  by_cases ht : t = 0
  · subst t
    simp only [exteriorSexticRowCharacter, dif_pos rfl]
    by_cases hI : I.val = ⊤
    · rw [if_pos hI, char_one,
        show A.sexticResidue I 0 = 1 from A.residueValue_top _ I hI 0, map_one]
      simp
    · letI : Nontrivial (A.R ⧸ A.extendIdeal I) :=
        Ideal.Quotient.nontrivial_iff.mpr (A.residue_extendIdeal_ne_top I hI)
      rw [if_neg hI, map_zero, A.sexticResiduePowerChar_nonunit σ I 1 0 not_isUnit_zero]
      simp
  · rw [exteriorSexticRowCharacter, dif_neg ht, char_one, residue_factor,
      Finset.prod_multiset_map_count]
    apply Finset.prod_bij (fun p _ => p.val.asIdeal)
    · intro p hp
      simpa only [ThetaBranch.support, Finset.mem_preimage, idealPrimeSupport] using p.property
    · intro p hp q hq he
      apply Subtype.ext
      exact HeightOneSpectrum.asIdeal_injective he
    · intro q hq
      have hf : q ∈ normalizedFactors I.val := Multiset.mem_toFinset.mp hq
      have hqprime := (Ideal.mem_normalizedFactors_iff I.property.1).mp hf |>.1
      let p : HeightOneSpectrum (𝓞 F) := ⟨q, hqprime, (prime_of_normalized_factor q hf).ne_zero⟩
      have hp : p ∈ ThetaBranch.support I.val := by
        simpa only [ThetaBranch.support, Finset.mem_preimage, idealPrimeSupport] using hq
      exact ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩
    · intro p hp
      rw [principal_prime_symbol_eq_sexticResiduePowerChar A σ _ t ht, char_one]
      have he : p.val.asIdeal ≠ ⊥ ∧ p.val.asIdeal ⊔ A.cS = ⊤ :=
        (ThetaBranch.primeIdeal A ⟨p.val, ThetaBranch.support_outside A I p.val p.property⟩).property
      simp only [primeEval, dif_pos he, idealPrimeExponent]
      rfl

theorem PrincipalData.character_eq_sexticResiduePowerChar
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : PrincipalData A σ η hS) (I : A.Exterior) (a : A.R)
    (ha : A.Generates I a) (x : FiniteTransform.Residue A.R.toSubring a) :
    P.coefficients.character a x =
      A.sexticResiduePowerChar σ I 1
        (Ideal.quotientEquivAlgOfEq A.R ha.2 x) := by
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (P.exteriorCharacters I a t ha).trans
    (exteriorSexticRowCharacter_eq_sexticResiduePowerChar A σ I t)

end
end DedekindZetaZeroFree.NormalizedProbe

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.Squarefree.PrincipalNormBound
section







namespace DedekindZetaZeroFree.NormalizedProbe.PrincipalData

noncomputable section
open scoped NumberField Classical

variable {F : Type} [Field F] [NumberField F]

private lemma norm_mulChar_unit {R : Type*} [CommRing R] [Fintype R]
    (χ : MulChar R ℂ) (u : Rˣ) : ‖χ u‖ = 1 := by
  change ‖((MulChar.equivToUnitHom χ) u : ℂ)‖ = 1
  exact Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u)

private lemma norm_mulChar {R : Type*} [CommRing R] [Fintype R]
    (χ : MulChar R ℂ) (x : R) : ‖χ x‖ ^ 2 = if IsUnit x then 1 else 0 := by
  split_ifs with hx
  · rw [← hx.unit_spec, norm_mulChar_unit]; norm_num
  · rw [χ.map_nonunit hx]; norm_num

private lemma gauss_parseval {R : Type*} [CommRing R] [Fintype R]
    (χ : MulChar R ℂ) (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) :
    ∑ a : R, ‖gaussSum χ (ψ.mulShift a)‖ ^ 2 =
      (Fintype.card R : ℝ) * ∑ x : R, ‖χ x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]

  have hnormC (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [← Complex.normSq_eq_norm_sq]
    exact (Complex.mul_conj z).symm
  simp only [Complex.ofReal_pow]
  simp_rw [← Complex.ofReal_pow, hnormC, gaussSum, star_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  have hterm (a y : R) :
      χ x * ψ.mulShift a x * star (χ y * ψ.mulShift a y) =
        (χ x * star (χ y)) * ψ (a * (x - y)) := by
    rw [star_mul, AddChar.mulShift_apply, AddChar.mulShift_apply,
      ← starRingEnd_apply, ← AddChar.map_neg_eq_conj]
    rw [show a * (x - y) = a * x + -(a * y) by ring, ψ.map_add_eq_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum, AddChar.sum_mulShift _ hψ]
  simp only [sub_eq_zero, Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  ring

theorem norm_gauss_le_sqrt_card {R : Type*} [CommRing R] [Fintype R]
    (χ : MulChar R ℂ) (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ ≤ Real.sqrt (Fintype.card R) := by
  classical
  have hshift (u : Rˣ) : ‖gaussSum χ (ψ.mulShift u)‖ = ‖gaussSum χ ψ‖ := by
    have h := congrArg norm (gaussSum_mulShift χ ψ u)
    simpa only [norm_mul, norm_mulChar_unit, one_mul] using h
  have hsub : (∑ u : Rˣ, ‖gaussSum χ (ψ.mulShift u)‖ ^ 2) ≤
      ∑ a : R, ‖gaussSum χ (ψ.mulShift a)‖ ^ 2 := by
    rw [← Finset.sum_image (f := fun a : R => ‖gaussSum χ (ψ.mulShift a)‖ ^ 2)
      (g := fun u : Rˣ => (u : R)) (by intro a _ b _ h; exact Units.ext h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (by intros; positivity)
  have hmask : (∑ x : R, ‖χ x‖ ^ 2) = (Fintype.card Rˣ : ℝ) := by
    simp_rw [norm_mulChar]
    have h := MulChar.sum_one_eq_card_units (R := R) (R' := ℝ)
    rw [← h]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs with hx
    · exact (MulChar.one_apply hx).symm
    · exact (MulChar.map_nonunit _ hx).symm
  simp_rw [hshift] at hsub
  rw [gauss_parseval χ ψ hψ, hmask] at hsub
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsub
  have hu : (0 : ℝ) < Fintype.card Rˣ := by exact_mod_cast Fintype.card_pos
  have hs : ‖gaussSum χ ψ‖ ^ 2 ≤ (Fintype.card R : ℝ) := by
    nlinarith
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hs

theorem norm_idealGauss_le_one (A : SArithmeticData F) (ι : F →+* ℂ)
    (hS : A.ContainsTraceBadPlaces) (I : A.Exterior)
    (a : A.R) (ha : A.Generates I a) (j : ℤ) :
    ‖A.idealGauss ι hS I a ha j‖ ≤ 1 := by
  letI : Finite (A.R ⧸ A.extendIdeal I) := A.exteriorResidue_finite I
  letI : Fintype (A.R ⧸ A.extendIdeal I) := Fintype.ofFinite _
  let ψ : AddChar (A.R ⧸ A.extendIdeal I) ℂ :=
    Circle.coeHom.compAddChar (A.residueTraceCharacter hS I a ha)
  have hprim : (A.residueTraceCharacter hS I a ha).IsPrimitive := by
    intro x hx heq
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hxI : x ∉ A.extendIdeal I := by
      intro hm
      exact hx (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
    obtain ⟨y, hy⟩ := ResidueTraceFactorProductFormula.principalResidue_separation
      ResidueTrace.baseEmbedding
      (fun v => (ResidueTrace.baseEmbedding_spec v).1)
      (fun v => (ResidueTrace.baseEmbedding_spec v).2) A hS I a ha x hxI
    have h := congrArg (fun χ : AddChar (A.R ⧸ A.extendIdeal I) Circle =>
      χ (Ideal.Quotient.mk (A.extendIdeal I) y)) heq
    rw [AddChar.mulShift_apply, ← map_mul, A.residueTraceCharacter_apply] at h
    exact hy h
  have hψ : ψ.IsPrimitive :=
    hprim.compMulHom_of_isPrimitive Subtype.val_injective
  have hg := norm_gauss_le_sqrt_card (A.sexticResiduePowerChar ι I j) ψ hψ
  have hcard : (Fintype.card (A.R ⧸ A.extendIdeal I) : ℝ) = A.exteriorNorm I := by
    rw [← Nat.card_eq_fintype_card, A.exteriorResidue_card I]
    rfl
  rw [hcard] at hg
  have hn : 0 < A.exteriorNorm I := by
    rw [← hcard]
    exact_mod_cast Fintype.card_pos
  have hs : 0 < Real.sqrt (A.exteriorNorm I) := Real.sqrt_pos.mpr hn
  change ‖(Real.sqrt (A.exteriorNorm I) : ℂ)⁻¹ *
    gaussSum (A.sexticResiduePowerChar ι I j) ψ‖ ≤ 1
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  exact (inv_mul_le_iff₀ hs).mpr (by simpa using hg)

private lemma additiveCharacter_eq_fieldTrace (A : SArithmeticData F) (ι : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A ι η hS) (x : F) :
    P.coefficients.additiveCharacter x = (A.fieldTraceCharacter x : ℂ) := by
  rw [P.sameTrace]
  have harch (y : NumberField.InfiniteAdeleRing F) :
      ProbeAdditive.archPhase F y = ∏ w, (archTraceCharacter w (y w) : ℂ) := by
    simp only [archTraceCharacter_of_isComplex _ (A.complex_place _), Circle.coe_exp,
      NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply]
    rw [ProbeAdditive.archPhase, ← Complex.exp_sum]
    congr 1
    simp only [Complex.ofReal_sum, Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_ofNat]
    apply Finset.sum_congr rfl
    intro w hw
    ring
  simp only [ProbeAdditive.phase, harch, finiteTrace_eq_localTraceCharacter A ι η hS P]
  change _ = (A.eS (sLocalDiagonal F A.Sf x) : ℂ)
  change _ = Circle.coeHom ((∏ w, archTraceCharacter w ((sLocalDiagonal F A.Sf x).1 w)) *
    ∏ v : ↥A.Sf, ResidueTrace.localTraceCharacter v.val ((sLocalDiagonal F A.Sf x).2 v))
  rw [map_mul, map_prod, map_prod]
  rfl

theorem gammaTwo_eq_idealGauss (A : SArithmeticData F) (ι : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A ι η hS)
    (c : ExteriorSquarefreeIdeal A.cS) :
    P.coefficients.gammaTwo c =
      A.idealGauss ι hS c.val (P.coefficients.generator c.val)
        (P.coefficients.generates c.val) 2 := by
  let a := P.coefficients.generator c.val
  have ha : A.Generates c.val a := P.coefficients.generates c.val
  letI := P.coefficients.finiteResidue a ha.1
  letI : Finite (A.R ⧸ A.extendIdeal c.val) := A.exteriorResidue_finite c.val
  letI : Fintype (A.R ⧸ A.extendIdeal c.val) := Fintype.ofFinite _
  let e := Ideal.quotientEquivAlgOfEq A.R ha.2
  rw [P.gammaTwo_recipe]
  unfold ThetaReflectionData.gammaTwoRecipe SArithmeticData.idealGauss
  congr 1
  unfold FiniteTransform.gaussSum FiniteTransform.gaussSumWithLifts
  apply Fintype.sum_equiv e.toEquiv
  intro x
  congr 1
  · rw [MulChar.pow_apply' _ (by decide : (2 : ℕ) ≠ 0),
      character_eq_sexticResiduePowerChar A ι η hS P c.val a ha x]
    simp only [SArithmeticData.sexticResiduePowerChar, SArithmeticData.sexticExponent]
    norm_num
    rw [MulChar.pow_apply' _ (by decide : (2 : ℕ) ≠ 0)]
  · simp only [OneMemClass.coe_one, one_mul]
    rw [additiveCharacter_eq_fieldTrace A ι η hS P]
    have hx := (FiniteTransform.canonicalLifts A.R.toSubring a).property x
    have he : e x = Ideal.Quotient.mk (A.extendIdeal c.val)
        ((FiniteTransform.canonicalLifts A.R.toSubring a).val x) := by
      calc
        e x = e (FiniteTransform.residueMap A.R.toSubring a
            ((FiniteTransform.canonicalLifts A.R.toSubring a).val x)) := congrArg e hx.symm
        _ = _ := Ideal.quotientEquivAlgOfEq_mk A.R ha.2 _
    change (A.fieldTraceCharacter
        (((FiniteTransform.canonicalLifts A.R.toSubring a).val x : F) / (a : F)) : ℂ) =
      (A.residueTraceCharacter hS c.val a ha (e x) : ℂ)
    rw [he, A.residueTraceCharacter_apply]

theorem norm_gammaTwo_le_one (A : SArithmeticData F) (ι : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A ι η hS)
    (c : ExteriorSquarefreeIdeal A.cS) :
    ‖P.coefficients.gammaTwo c‖ ≤ 1 := by
  rw [gammaTwo_eq_idealGauss A ι η hS P c]
  exact norm_idealGauss_le_one A ι hS c.val
    (P.coefficients.generator c.val) (P.coefficients.generates c.val) 2

end
end DedekindZetaZeroFree.NormalizedProbe.PrincipalData

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.ResidueSymbols.ProbeRowCharacters
section







noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.PrincipalProbeConstruction.Inputs
variable {F : Type} [Field F] [NumberField F]

def rowIdeal (A : SArithmeticData F) (a : A.R) (ha : a ≠ 0) : A.Exterior :=
  A.exteriorIdealEquiv.symm ⟨Ideal.span {a}, fun h => ha (Ideal.span_singleton_eq_bot.mp h)⟩

theorem rowIdeal_generates (A : SArithmeticData F) (a : A.R) (ha : a ≠ 0) :
    A.Generates (rowIdeal A a ha) a := by
  refine ⟨ha, ?_⟩
  rw [← A.exteriorIdealEquiv_apply]
  simp [rowIdeal]

def rowCharacter (A : SArithmeticData F) (σ : F →+* ℂ) (a : A.R) :
    MulChar (FiniteTransform.Residue A.R.toSubring a) ℂ := by
  classical
  by_cases ha : a = 0
  · exact 1
  · let I := rowIdeal A a ha
    let e := Ideal.quotientEquivAlgOfEq A.R (rowIdeal_generates A a ha).2
    exact {
      toFun := fun x => A.sexticResiduePowerChar σ I 1 (e x)
      map_one' := by simp
      map_mul' := by intros; simp
      map_nonunit' := by
        intro x hx
        exact MulChar.map_nonunit _ (fun h => hx (by simpa using h.map e.symm.toMonoidHom)) }

theorem rowCharacter_apply (A : SArithmeticData F) (σ : F →+* ℂ)
    (I : A.Exterior) (a t : A.R) (ha : A.Generates I a) :
    rowCharacter A σ a (FiniteTransform.residueMap A.R.toSubring a t) =
      NormalizedProbe.exteriorSexticRowCharacter A σ I t := by
  have hI : rowIdeal A a ha.1 = I := by
    apply A.exteriorIdealEquiv.injective
    apply Subtype.ext
    simp only [rowIdeal, Equiv.apply_symm_apply]
    simpa only [A.exteriorIdealEquiv_apply] using ha.2
  rw [rowCharacter, dif_neg ha.1]
  change A.sexticResiduePowerChar σ (rowIdeal A a ha.1) 1
    (Ideal.Quotient.mk _ t) = _
  rw [hI]
  exact (NormalizedProbe.exteriorSexticRowCharacter_eq_sexticResiduePowerChar A σ I t).symm

def finiteResidue (A : SArithmeticData F) (a : A.R) (ha : a ≠ 0) :
    Fintype (FiniteTransform.Residue A.R.toSubring a) := by
  let I := rowIdeal A a ha
  letI := A.exteriorResidue_finite I
  let e := Ideal.quotientEquivAlgOfEq A.R (rowIdeal_generates A a ha).2
  letI : Finite (FiniteTransform.Residue A.R.toSubring a) := Finite.of_equiv _ e.toEquiv.symm
  exact Fintype.ofFinite _

theorem rowCharacter_sixth (A : SArithmeticData F) (σ : F →+* ℂ)
    (a : A.R) (ha : a ≠ 0) (u : A.Rˣ) :
    rowCharacter A σ a (FiniteTransform.residueMap A.R.toSubring a ((u : A.R) ^ 6)) = 1 := by
  rw [rowCharacter, dif_neg ha]
  let I := rowIdeal A a ha
  let e := Ideal.quotientEquivAlgOfEq A.R (rowIdeal_generates A a ha).2
  let v : (A.R ⧸ A.extendIdeal I)ˣ :=
    Units.map (Ideal.Quotient.mk (A.extendIdeal I)).toMonoidHom u
  change A.sexticResiduePowerChar σ I 1 ((v ^ 6 : (A.R ⧸ A.extendIdeal I)ˣ) : _) = 1
  unfold SArithmeticData.sexticResiduePowerChar
  rw [MulChar.pow_apply_coe, MulChar.ofUnitHom_coe]
  have h6 := congrArg (Units.map σ.toMonoidHom) (A.sexticResidueFamily_normalized.1 I v)
  simp only [map_pow, map_one] at h6
  simpa only [map_pow, MonoidHom.comp_apply, Units.val_pow_eq_pow_val, Units.val_one,
    one_pow] using congrArg (fun z : ℂˣ => (z : ℂ) ^ SArithmeticData.sexticExponent 1) h6

theorem fieldTrace_phase (A : SArithmeticData F) (x : F) :
    (A.fieldTraceCharacter x : ℂ) =
      ProbeAdditive.phase F A.Sf (fun v => ResidueTrace.localTraceCharacter v.val)
        (sLocalDiagonal F A.Sf x) := by
  have harch (y : InfiniteAdeleRing F) :
      ProbeAdditive.archPhase F y = ∏ w, (archTraceCharacter w (y w) : ℂ) := by
    simp only [archTraceCharacter_of_isComplex _ (A.complex_place _), Circle.coe_exp,
      InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply]
    rw [ProbeAdditive.archPhase, ← Complex.exp_sum]
    congr 1
    simp only [Complex.ofReal_sum, Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_ofNat]
    apply Finset.sum_congr rfl
    intro w hw
    ring
  change (Circle.coeHom ((∏ w, archTraceCharacter w ((sLocalDiagonal F A.Sf x).1 w)) *
    ∏ v : A.Sf, ResidueTrace.localTraceCharacter v.val ((sLocalDiagonal F A.Sf x).2 v))) = _
  rw [map_mul, map_prod, map_prod]
  exact congrArg (fun z => z * _) (harch _).symm

theorem unit_kernel (A : SArithmeticData F) (hCl : Subsingleton (ClassGroup A.R)) :
    A.U ⊓ (ThetaReflectionData.rationalClass A).ker = ThetaReflectionData.rationalGamma A := by
  apply le_antisymm
  · intro x hx
    have hq : A.unitQuotientClass (QuotientGroup.mk' A.unitSixthPowers ⟨x, hx.1⟩) = 1 := hx.2
    have heq := A.unitQuotientClass_injective hCl (hq.trans (map_one _).symm)
    obtain ⟨u, hu⟩ := (QuotientGroup.eq_one_iff _).mp heq
    refine ⟨u.val, u.property, ?_⟩
    exact congrArg Subtype.val hu
  · intro x hx
    refine ⟨?_, ThetaReflectionData.rationalGamma_le_class_ker A hx⟩
    obtain ⟨u, hu, rfl⟩ := hx
    exact A.U.pow_mem hu 6

end DedekindZetaZeroFree.PrincipalProbeConstruction.Inputs

end

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.SixthPowerUnitInvariance
section







namespace DedekindZetaZeroFree.ProbeJointNormMassTransfer
noncomputable section
open scoped NumberField Classical
open NumberField

variable {F : Type} [Field F] [NumberField F]

theorem finiteCoefficient_gamma_invariant (A : SArithmeticData F) (ι : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A ι η hS)
    (c : ExteriorSquarefreeIdeal A.cS) (n s : A.Exterior)
    (h : A.R) (γ : ProbeOrbitNormSum.Gamma A) :
    comparisonPoissonFiniteCoefficient F A P.coefficients c n s
      ((A.unitEquiv γ.val : A.R) * h) =
      comparisonPoissonFiniteCoefficient F A P.coefficients c n s h := by
  have hchars (a : A.R) (ha : a ≠ 0) : P.coefficients.character a ^ 6 = 1 := by
    let I : A.Exterior := A.exteriorIdealEquiv.symm
      ⟨Ideal.span {a}, Ideal.span_singleton_eq_bot.not.mpr ha⟩
    have hI : A.Generates I a := by
      refine ⟨ha, ?_⟩
      rw [← A.exteriorIdealEquiv_apply]
      exact (congrArg Subtype.val (A.exteriorIdealEquiv.apply_symm_apply
        ⟨Ideal.span {a}, Ideal.span_singleton_eq_bot.not.mpr ha⟩)).symm
    apply MulChar.ext
    intro x
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe,
      P.character_eq_sexticResiduePowerChar A ι η hS I a hI]
    let e := Ideal.quotientEquivAlgOfEq A.R hI.2
    let u := Units.map e.toRingEquiv.toMonoidHom x
    change A.sexticResiduePowerChar ι I 1 (u : A.R ⧸ A.extendIdeal I) ^ 6 = 1
    rw [SArithmeticData.sexticResiduePowerChar,
      show SArithmeticData.sexticExponent 1 = 1 by decide, pow_one,
      MulChar.ofUnitHom_coe]
    change ι ((A.sexticResidueFamily I u : Fˣ) : F) ^ 6 = 1
    rw [← map_pow]
    have h6 := congrArg (fun z : Fˣ => (z : F))
      (A.sexticResidueFamily_normalized.1 I u)
    simp only [Units.val_pow_eq_pow_val, Units.val_one] at h6
    rw [h6, map_one]
  have he : FiniteTransform.IsTrivialOn A.R.toSubring P.coefficients.additiveCharacter := by
    intro x
    rw [P.sameTrace]
    exact P.traceCompatible x
  obtain ⟨ε, hε⟩ := γ.property
  have hε' : ε ^ 6 = γ.val := hε
  rw [← hε', map_pow]
  letI := P.coefficients.finiteResidue (P.coefficients.generator s)
    (P.coefficients.generates s).1
  letI := P.coefficients.finiteResidue
    (P.coefficients.generator c.val * P.coefficients.generator n ^ 3)
    (mul_ne_zero (P.coefficients.generates c.val).1
      (pow_ne_zero _ (P.coefficients.generates n).1))
  unfold comparisonPoissonFiniteCoefficient
  exact FiniteTransform.finiteCoefficient_sixth_unit_invariant A.R.toSubring
    (P.coefficients.generator s)
    (P.coefficients.generator c.val * P.coefficients.generator n ^ 3) h
    (P.coefficients.generates s).1
    (mul_ne_zero (P.coefficients.generates c.val).1
      (pow_ne_zero _ (P.coefficients.generates n).1))
    _ _ (hchars _ (P.coefficients.generates s).1)
    (hchars _ (mul_ne_zero (P.coefficients.generates c.val).1
      (pow_ne_zero _ (P.coefficients.generates n).1)))
    _ he (A.unitEquiv ε)

end
end DedekindZetaZeroFree.ProbeJointNormMassTransfer

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.TripleMellinAbsoluteConvergence
section








namespace DedekindZetaZeroFree
namespace NormalizedProbe
noncomputable section
open scoped NumberField Classical
open MeasureTheory

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

abbrev MellinSeriesIndex (P : PrincipalData A σ η hS) :=
  {u // u ∈ P.frequencies.reps} ×
    (ExteriorSquarefreeIdeal A.cS × A.Exterior × A.Exterior × A.Exterior)

def weightedSeparatedSummand (P : PrincipalData A σ η hS)
    (i : MellinSeriesIndex P) (ξ w z : ℂ) : ℂ :=
  comparisonRealPower
      (FiniteTransform.exteriorNorm A.R.toSubring i.1.val.val : ℝ) (-z) *
    comparisonEulerPoissonSummand F A P.coefficients i.1.val.val ξ w z
      i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2

def separatedSeriesDomain : Set (ℂ × ℂ × ℂ) :=
  {p | 3 / 2 < p.1.re ∧ 2 < p.2.1.re ∧ 1 < p.2.2.re}

def separatedSeriesMajorant (P : PrincipalData A σ η hS)
    (i : MellinSeriesIndex P) (σξ σw σz : ℝ) : ℝ :=
  (A.exteriorNorm i.2.1.val) ^ (1 / 2 - σξ) *
    (A.exteriorNorm i.2.2.1) ^ (2 - 3 * σξ) *
    (A.exteriorNorm i.2.2.2.1) ^ (1 - σw) *
    (A.exteriorNorm i.2.2.2.2) ^ (-6 * σz) *
    (FiniteTransform.exteriorNorm A.R.toSubring i.1.val.val : ℝ) ^ (-σz)

theorem comparisonRealPower_norm (q : ℝ) (hq : 0 < q) (s : ℂ) :
    ‖comparisonRealPower q s‖ = q ^ s.re := by
  rw [comparisonRealPower, Complex.norm_exp, Real.rpow_def_of_pos hq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [mul_comm]

theorem principal_theta_norm (P : PrincipalData A σ η hS) (m : ThetaReflectionData.Row A) :
    ‖P.coefficients.theta m.val‖ = 1 := by
  rw [P.theta_principal]
  exact Circle.norm_coe _

theorem principal_generator_quotient_norm (P : PrincipalData A σ η hS) (I : A.Exterior) :
    (FiniteTransform.exteriorNorm A.R.toSubring (P.coefficients.generator I) : ℝ) =
      A.exteriorNorm I := by
  change (Nat.card (A.R ⧸ Ideal.span {P.coefficients.generator I}) : ℝ) = _
  rw [(P.coefficients.generates I).2, A.exteriorResidue_card]
  rfl

private theorem principalTheta_norm (P : PrincipalData A σ η hS)
    (m : ThetaReflectionData.Row A) : ‖P.coefficients.theta m.val‖ = 1 :=
  principal_theta_norm P m

private theorem generated_norm_eq (P : PrincipalData A σ η hS) (I : A.Exterior) :
    (FiniteTransform.exteriorNorm A.R.toSubring (P.coefficients.generator I) : ℝ) =
      A.exteriorNorm I := principal_generator_quotient_norm P I

private theorem modulus_norm_eq (P : PrincipalData A σ η hS)
    (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior) :
    (FiniteTransform.exteriorNorm A.R.toSubring
      (P.coefficients.generator c.val * P.coefficients.generator n ^ 3) : ℝ) =
      A.exteriorNorm c.val * A.exteriorNorm n ^ (3 : ℕ) := by
  let I : A.Exterior := ⟨c.val.val * n.val ^ 3,
    mul_ne_zero c.val.property.1 (pow_ne_zero _ n.property.1),
    (Ideal.mul_sup_eq_of_coprime_left c.val.property.2).trans
      (Ideal.pow_sup_eq_top n.property.2)⟩
  have hg : Ideal.span {P.coefficients.generator c.val * P.coefficients.generator n ^ 3} =
      A.extendIdeal I := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow,
      (P.coefficients.generates c.val).2, (P.coefficients.generates n).2]
    simp [SArithmeticData.extendIdeal, I, Ideal.map_mul, Ideal.map_pow]
  unfold FiniteTransform.exteriorNorm
  change (Nat.card (A.R ⧸ Ideal.span {_}) : ℝ) = _
  rw (config := { transparency := .all }) [hg, A.exteriorResidue_card]
  simp [I, SArithmeticData.exteriorNorm, idealNorm, map_mul, map_pow]

private theorem finite_coefficient_bound (P : PrincipalData A σ η hS)
    (c : ExteriorSquarefreeIdeal A.cS) (n s : A.Exterior) (u : A.R) :
    ‖comparisonPoissonFiniteCoefficient F A P.coefficients c n s u‖ ≤
      A.exteriorNorm s * (A.exteriorNorm c.val * A.exteriorNorm n ^ (3 : ℕ)) := by
  let D := P.coefficients
  let a := D.generator c.val * D.generator n ^ 3
  letI := D.finiteResidue (D.generator s) (D.generates s).1
  letI := D.finiteResidue a (mul_ne_zero (D.generates c.val).1 (pow_ne_zero _ (D.generates n).1))
  have he (x : F) : ‖D.additiveCharacter x‖ = 1 := by
    rw [P.sameTrace]
    simp [ProbeAdditive.phase, ProbeAdditive.archPhase, norm_mul, norm_prod, Complex.norm_exp]
  have h := FiniteTransform.finiteCoefficient_norm_le A.R.toSubring (D.generator s) a u
    (D.character (D.generator s)) (D.character a) D.additiveCharacter he
  rw [generated_norm_eq P s, modulus_norm_eq P c n] at h
  exact h

theorem weightedSeparatedSummand_norm_le (P : PrincipalData A σ η hS)
    (i : MellinSeriesIndex P) (ξ w z : ℂ) :
    ‖weightedSeparatedSummand P i ξ w z‖ ≤
      separatedSeriesMajorant P i ξ.re w.re z.re := by
  let c := i.2.1
  let n := i.2.2.1
  let s := i.2.2.2.1
  let r := i.2.2.2.2
  have hc := A.exteriorNorm_pos c.val
  have hn := A.exteriorNorm_pos n
  have hs := A.exteriorNorm_pos s
  have hr := A.exteriorNorm_pos r
  letI := P.coefficients.finiteResidue i.1.val.val i.1.val.property
  have hu : 0 < (FiniteTransform.exteriorNorm A.R.toSubring i.1.val.val : ℝ) := by
    exact_mod_cast (show 0 < FiniteTransform.exteriorNorm A.R.toSubring i.1.val.val from by
      simp only [FiniteTransform.exteriorNorm, Nat.card_eq_fintype_card]
      exact Fintype.card_pos)
  have hpow (q : ℝ) (hq : 0 < q) (t : ℂ) : ‖comparisonRealPower q t‖ = q ^ t.re := by
    rw [comparisonRealPower, Complex.norm_exp, Complex.mul_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.ofReal_re, Real.rpow_def_of_pos hq, mul_comm]
  have htheta : ‖P.coefficients.theta (P.coefficients.generator c.val *
      P.coefficients.generator n ^ 3)‖ = 1 := principalTheta_norm P
        ⟨_, mul_ne_zero (P.coefficients.generates c.val).1 (pow_ne_zero _ (P.coefficients.generates n).1)⟩
  have hg := PrincipalData.norm_gammaTwo_le_one A σ η hS P c
  have hf := finite_coefficient_bound P c n s (i.1.val.val * P.coefficients.generator r ^ 6)
  unfold weightedSeparatedSummand comparisonEulerPoissonSummand
  change ‖comparisonRealPower _ (-z) * (P.coefficients.gammaTwo c *
    P.coefficients.theta _ * comparisonPoissonFiniteCoefficient F A P.coefficients c n s _ *
    comparisonRealPower (A.exteriorNorm c.val) (-1 / 2 - ξ) *
    comparisonRealPower (A.exteriorNorm n) (-1 - 3 * ξ) *
    comparisonRealPower (A.exteriorNorm s) (-w) *
    comparisonRealPower (A.exteriorNorm r) (-6 * z))‖ ≤ _
  simp only [norm_mul, htheta, mul_one, hpow _ hu, hpow _ hc, hpow _ hn, hpow _ hs, hpow _ hr]
  have he : (FiniteTransform.exteriorNorm A.R.toSubring i.1.val.val : ℝ) ^ (-z).re *
      (1 * (A.exteriorNorm s * (A.exteriorNorm c.val * A.exteriorNorm n ^ (3 : ℕ))) *
      A.exteriorNorm c.val ^ (-1 / 2 - ξ).re * A.exteriorNorm n ^ (-1 - 3 * ξ).re *
      A.exteriorNorm s ^ (-w).re * A.exteriorNorm r ^ (-6 * z).re) =
      separatedSeriesMajorant P i ξ.re w.re z.re := by
    have hec : A.exteriorNorm c.val * A.exteriorNorm c.val ^ (-1 / 2 - ξ).re =
        A.exteriorNorm c.val ^ (1 / 2 - ξ.re) := by
      nth_rw 1 [← Real.rpow_one (A.exteriorNorm c.val)]
      rw [← Real.rpow_add hc]
      congr 1
      norm_num [Complex.sub_re, Complex.div_re, Complex.mul_re]
      ring
    have hen : A.exteriorNorm n ^ (3 : ℕ) * A.exteriorNorm n ^ (-1 - 3 * ξ).re =
        A.exteriorNorm n ^ (2 - 3 * ξ.re) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn]
      congr 1
      norm_num [Complex.sub_re, Complex.div_re, Complex.mul_re]
      ring
    have hes : A.exteriorNorm s * A.exteriorNorm s ^ (-w).re =
        A.exteriorNorm s ^ (1 - w.re) := by
      nth_rw 1 [← Real.rpow_one (A.exteriorNorm s)]
      rw [← Real.rpow_add hs]
      congr 1
    calc
      _ = (A.exteriorNorm c.val * A.exteriorNorm c.val ^ (-1 / 2 - ξ).re) *
        (A.exteriorNorm n ^ (3 : ℕ) * A.exteriorNorm n ^ (-1 - 3 * ξ).re) *
        (A.exteriorNorm s * A.exteriorNorm s ^ (-w).re) *
        A.exteriorNorm r ^ (-6 * z).re *
        (FiniteTransform.exteriorNorm A.R.toSubring i.1.val.val : ℝ) ^ (-z).re := by ring
      _ = _ := by
        rw [hec, hen, hes]
        simp [separatedSeriesMajorant, c, n, s, r, Complex.mul_re]
  rw [← he]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hu.le _)
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr.le _)
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hs.le _)
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hn.le _)
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hc.le _)
  have htheta' : ‖P.coefficients.theta (P.coefficients.generator i.2.1.val *
      P.coefficients.generator i.2.2.1 ^ 3)‖ = 1 := htheta
  simpa only [htheta', mul_one] using mul_le_mul hg hf (norm_nonneg _) zero_le_one

private theorem frequency_orbit_injective (P : PrincipalData A σ η hS) : Function.Injective
    (fun u : {u // u ∈ P.frequencies.reps} => ProbeOrbitNormSum.orbitMk A u.val) := by
  intro u v huv
  have h := Quotient.exact huv
  obtain ⟨γ, heq⟩ := MulAction.orbitRel_apply.mp h
  obtain ⟨δ, hδ⟩ := γ.property
  let I : A.Exterior := ⟨⊤, top_ne_bot, by simp⟩
  let r := P.coefficients.generator I
  have hr := (P.coefficients.generates I).1
  let m : ThetaReflectionData.Row A := ⟨u.val.val * r ^ 6, mul_ne_zero u.val.property (pow_ne_zero _ hr)⟩
  obtain ⟨x, hx, hxuniq⟩ := P.frequencies.factorization m
  have hg : P.allowed.generator I = ThetaReflectionData.rowUnit A ⟨r, hr⟩ := by
    apply Units.ext
    exact P.sameGenerator I
  have hu : ∃ γ : A.U, ThetaReflectionData.rowUnit A m =
      ThetaReflectionData.rowUnit A u.val * P.allowed.generator I ^ 6 * γ.val ^ 6 := by
    refine ⟨1, ?_⟩
    rw [hg]
    apply Units.ext
    simp [m, r, ThetaReflectionData.rowUnit]
  have hv : ∃ γ : A.U, ThetaReflectionData.rowUnit A m =
      ThetaReflectionData.rowUnit A v.val * P.allowed.generator I ^ 6 * γ.val ^ 6 := by
    refine ⟨δ, ?_⟩
    rw [hg]
    have huu := congrArg (fun x : ThetaReflectionData.Row A => (x.val : F)) heq
    have hδF := congrArg (fun x : A.U => (x.val : F)) hδ
    apply Units.ext
    simp only [m, ThetaReflectionData.rowUnit, Units.val_mk0, map_mul, map_pow]
    change (u.val.val : F) * (r : F) ^ 6 = (v.val.val : F) * (r : F) ^ 6 * (δ.val : F) ^ 6
    change ((A.unitEquiv γ.val : A.R) : F) * (v.val.val : F) = (u.val.val : F) at huu
    have hcoe : ((A.unitEquiv γ.val : A.R) : F) = (γ.val.val : F) := by
      simp [SArithmeticData.unitEquiv, Set.unitEquivUnitsInteger]
    rw [hcoe, ← hδF] at huu
    change (δ.val : F) ^ 6 * (v.val.val : F) = (u.val.val : F) at huu
    rw [← huu]
    ring
  have he : (u, I) = (v, I) := (hxuniq _ hu).trans (hxuniq _ hv).symm
  exact congrArg Prod.fst he

private theorem frequency_norm_summable (P : PrincipalData A σ η hS)
    (z : ℝ) (hz : 1 < z) : Summable (fun u : {u // u ∈ P.frequencies.reps} =>
      (FiniteTransform.exteriorNorm A.R.toSubring u.val.val : ℝ) ^ (-z)) := by
  have he (u : {u // u ∈ P.frequencies.reps}) :
      (FiniteTransform.exteriorNorm A.R.toSubring u.val.val : ℝ) =
        ProbeOrbitNormSum.orbitNorm A (ProbeOrbitNormSum.orbitMk A u.val) := by
    unfold FiniteTransform.exteriorNorm ProbeOrbitNormSum.orbitNorm
    rw [ProbeOrbitNormSum.orbitIdeal_mk]
    change (Nat.card (A.R ⧸ Ideal.span {u.val.val}) : ℝ) =
      A.exteriorNorm (ProbeOrbitNormSum.principalExterior A u.val)
    rw [(ProbeOrbitNormSum.principalExterior_generates A u.val).2,
      A.exteriorResidue_card]
    rfl
  simp_rw [he]
  exact (ProbeOrbitNormSum.orbit_norm_rpow_summable A z hz).comp_injective
    (frequency_orbit_injective P)

theorem weightedSeparatedSummand_continuous (P : PrincipalData A σ η hS)
    (i : MellinSeriesIndex P) :
    Continuous (fun p : ℂ × ℂ × ℂ => weightedSeparatedSummand P i p.1 p.2.1 p.2.2) := by
  unfold weightedSeparatedSummand comparisonEulerPoissonSummand comparisonRealPower
  fun_prop

theorem separatedSeriesMajorant_summable (P : PrincipalData A σ η hS)
    (σξ σw σz : ℝ) (hξ : 3 / 2 < σξ) (hw : 2 < σw) (hz : 1 < σz) :
    Summable (fun i : MellinSeriesIndex P =>
      separatedSeriesMajorant P i σξ σw σz) := by
  have hc : Summable (fun c : ExteriorSquarefreeIdeal A.cS =>
      A.exteriorNorm c.val ^ (1 / 2 - σξ)) := by
    let f : ExteriorSquarefreeIdeal A.cS → A.Exterior := Subtype.val
    have hf : Function.Injective f := Subtype.val_injective
    have h := (ProbeExteriorIdealCount.ideal_norm_summable F A.cS
      (σξ - 1 / 2) (by linarith)).comp_injective hf
    have hexp : -(σξ - 1 / 2) = 1 / 2 - σξ := by ring
    simpa only [hexp, Function.comp_def] using h
  have hn : Summable (fun n : A.Exterior => A.exteriorNorm n ^ (2 - 3 * σξ)) := by
    have h := ProbeExteriorIdealCount.ideal_norm_summable F A.cS
      (3 * σξ - 2) (by linarith)
    convert h using 1 <;> dsimp <;> try { funext i; congr 1 <;> ring }
  have hs : Summable (fun s : A.Exterior => A.exteriorNorm s ^ (1 - σw)) := by
    have h := ProbeExteriorIdealCount.ideal_norm_summable F A.cS
      (σw - 1) (by linarith)
    convert h using 1 <;> dsimp <;> try { funext i; congr 1 <;> ring }
  have hr : Summable (fun r : A.Exterior => A.exteriorNorm r ^ (-6 * σz)) := by
    have h := ProbeExteriorIdealCount.ideal_norm_summable F A.cS
      (6 * σz) (by linarith)
    convert h using 1 <;> dsimp <;> try { funext i; congr 1 <;> ring }
  have hu := frequency_norm_summable P σz hz
  have h0 (I : A.Exterior) (t : ℝ) : 0 ≤ A.exteriorNorm I ^ t :=
    Real.rpow_nonneg (A.exteriorNorm_pos I).le _
  have hsr := hs.mul_of_nonneg hr (fun _ => h0 _ _) (fun _ => h0 _ _)
  have hnsr := hn.mul_of_nonneg hsr (fun _ => h0 _ _)
    (fun _ => mul_nonneg (h0 _ _) (h0 _ _))
  have hcn := hc.mul_of_nonneg hnsr (fun _ => h0 _ _)
    (fun _ => mul_nonneg (h0 _ _) (mul_nonneg (h0 _ _) (h0 _ _)))
  have hfull := hu.mul_of_nonneg hcn (fun _ => Real.rpow_nonneg (by positivity) _)
    (fun _ => mul_nonneg (h0 _ _) (mul_nonneg (h0 _ _) (mul_nonneg (h0 _ _) (h0 _ _))))
  convert hfull using 1
  funext i
  unfold separatedSeriesMajorant
  dsimp
  ring

private theorem majorant_antitone (P : PrincipalData A σ η hS)
    (i : MellinSeriesIndex P) {a b c a' b' c' : ℝ}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    separatedSeriesMajorant P i a' b' c' ≤ separatedSeriesMajorant P i a b c := by
  have hn : ∀ I : A.Exterior, 1 ≤ A.exteriorNorm I := by
    intro I
    have hpos := A.exteriorNorm_pos I
    change 0 < (Ideal.absNorm I.val : ℝ) at hpos
    change (1 : ℝ) ≤ (Ideal.absNorm I.val : ℝ)
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
      (show Ideal.absNorm I.val ≠ 0 by exact_mod_cast ne_of_gt hpos))
  letI := P.coefficients.finiteResidue i.1.val.val i.1.val.property
  have hu : (1 : ℝ) ≤ (FiniteTransform.exteriorNorm A.R.toSubring i.1.val.val : ℝ) := by
    simp only [FiniteTransform.exteriorNorm, Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty
      (FiniteTransform.Residue A.R.toSubring i.1.val.val))
  unfold separatedSeriesMajorant
  apply mul_le_mul
  · apply mul_le_mul
    · apply mul_le_mul
      · apply mul_le_mul
        · exact Real.rpow_le_rpow_of_exponent_le (hn _) (by linarith)
        · exact Real.rpow_le_rpow_of_exponent_le (hn _) (by linarith)
        · exact Real.rpow_nonneg (A.exteriorNorm_pos _).le _
        · exact Real.rpow_nonneg (A.exteriorNorm_pos _).le _
      · exact Real.rpow_le_rpow_of_exponent_le (hn _) (by linarith)
      · exact Real.rpow_nonneg (A.exteriorNorm_pos _).le _
      · exact mul_nonneg (Real.rpow_nonneg (A.exteriorNorm_pos _).le _)
          (Real.rpow_nonneg (A.exteriorNorm_pos _).le _)
    · exact Real.rpow_le_rpow_of_exponent_le (hn _) (by linarith)
    · exact Real.rpow_nonneg (A.exteriorNorm_pos _).le _
    · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (A.exteriorNorm_pos _).le _)
        (Real.rpow_nonneg (A.exteriorNorm_pos _).le _))
        (Real.rpow_nonneg (A.exteriorNorm_pos _).le _)
  · exact Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (A.exteriorNorm_pos _).le _)
      (Real.rpow_nonneg (A.exteriorNorm_pos _).le _))
      (Real.rpow_nonneg (A.exteriorNorm_pos _).le _))
      (Real.rpow_nonneg (A.exteriorNorm_pos _).le _)

theorem separatedSeries_absolute_locallyUniform (P : PrincipalData A σ η hS) :
    (∀ p ∈ separatedSeriesDomain,
      Summable (fun i : MellinSeriesIndex P =>
        ‖weightedSeparatedSummand P i p.1 p.2.1 p.2.2‖)) ∧
    SummableLocallyUniformlyOn
      (fun (i : MellinSeriesIndex P) (p : ℂ × ℂ × ℂ) =>
        weightedSeparatedSummand P i p.1 p.2.1 p.2.2) separatedSeriesDomain ∧
    SummableLocallyUniformlyOn
      (fun (i : MellinSeriesIndex P) (p : ℂ × ℂ × ℂ) =>
        ‖weightedSeparatedSummand P i p.1 p.2.1 p.2.2‖) separatedSeriesDomain := by
  have habs : ∀ p ∈ separatedSeriesDomain,
      Summable (fun i : MellinSeriesIndex P =>
        ‖weightedSeparatedSummand P i p.1 p.2.1 p.2.2‖) := by
    intro p hp
    exact (separatedSeriesMajorant_summable P _ _ _ hp.1 hp.2.1 hp.2.2).of_nonneg_of_le
      (fun i => norm_nonneg _) (fun i => weightedSeparatedSummand_norm_le P i _ _ _)
  refine ⟨habs, ?_, ?_⟩
  all_goals
    apply summableLocallyUniformlyOn_of_of_forall_exists_nhds
    intro p hp
    let a := ((3 / 2 : ℝ) + p.1.re) / 2
    let b := ((2 : ℝ) + p.2.1.re) / 2
    let c := ((1 : ℝ) + p.2.2.re) / 2
    have ha : 3 / 2 < a ∧ a < p.1.re := by dsimp [a]; constructor <;> linarith [hp.1]
    have hb : 2 < b ∧ b < p.2.1.re := by dsimp [b]; constructor <;> linarith [hp.2.1]
    have hc : 1 < c ∧ c < p.2.2.re := by dsimp [c]; constructor <;> linarith [hp.2.2]
    let U : Set (ℂ × ℂ × ℂ) := {q | a < q.1.re ∧ b < q.2.1.re ∧ c < q.2.2.re}
    have hU : U ∈ nhds p := by
      refine IsOpen.mem_nhds (s := U) ?_ (show p ∈ U from ⟨ha.2, hb.2, hc.2⟩)
      exact (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
        ((isOpen_lt continuous_const (Complex.continuous_re.comp
          (continuous_fst.comp continuous_snd))).inter
        (isOpen_lt continuous_const (Complex.continuous_re.comp
          (continuous_snd.comp continuous_snd))))
    refine ⟨U, nhdsWithin_le_nhds hU, ?_⟩
    apply HasSumUniformlyOn.summableUniformlyOn
    apply HasSumUniformlyOn.of_norm_le_summable
      (separatedSeriesMajorant_summable P a b c ha.1 hb.1 hc.1)
    intro i q hq
    have hh := (weightedSeparatedSummand_norm_le P i q.1 q.2.1 q.2.2).trans
      (majorant_antitone P i hq.1.le hq.2.1.le hq.2.2.le)
    simpa only [Real.norm_eq_abs, abs_norm] using hh

theorem separatedSeries_eq_grouped (P : PrincipalData A σ η hS)
    (ξ w z : ℂ) (hξ : 3 / 2 < ξ.re) (hw : 2 < w.re) (hz : 1 < z.re) :
    (∑' i : MellinSeriesIndex P, weightedSeparatedSummand P i ξ w z) =
      ∑' u : {u // u ∈ P.frequencies.reps},
        comparisonRealPower
            (FiniteTransform.exteriorNorm A.R.toSubring u.val.val : ℝ) (-z) *
          principalSeparatedMellinSeries A σ η hS P u ξ w z := by
  obtain ⟨habs, -, -⟩ := separatedSeries_absolute_locallyUniform P
  have hnorm : Summable (fun i : MellinSeriesIndex P =>
      ‖weightedSeparatedSummand P i ξ w z‖) := habs (ξ, w, z) ⟨hξ, hw, hz⟩
  rw [show (∑' i : MellinSeriesIndex P, weightedSeparatedSummand P i ξ w z) =
      ∑' p : {u // u ∈ P.frequencies.reps} × (ExteriorSquarefreeIdeal A.cS ×
          A.Exterior × A.Exterior × A.Exterior), weightedSeparatedSummand P p ξ w z
        from rfl]
  rw [(Summable.of_norm hnorm).tsum_prod' (fun u =>
    Summable.of_norm (hnorm.comp_injective (fun a b h => congrArg Prod.snd h)))]
  apply tsum_congr
  intro u
  simp only [weightedSeparatedSummand, principalSeparatedMellinSeries, separatedMellinSeries,
    comparisonEulerPoissonSeries]
  rw [tsum_mul_left]

def initialMellinPoint (t : ℝ × ℝ × ℝ) : ℂ × ℂ × ℂ :=
  ((4 : ℂ) + (t.1 : ℂ) * Complex.I,
    (4 : ℂ) + (t.2.1 : ℂ) * Complex.I,
    (2 : ℂ) + (t.2.2 : ℂ) * Complex.I)

def tripleMellinWeight (P : PrincipalData A σ η hS)
    (X Y Z : ℝ) (ξ w z : ℂ) : ℂ := by
  letI : MeasurableSpace (SLocalProduct F A.Sf) := borel _
  exact comparisonRealPower X (1 / 2 - z) *
    comparisonRealPower Z (ξ + z - 1) * comparisonRealPower Y (w - 1) *
    Complex.exp ((ξ + z - 1) ^ 2) *
    ProbeWeight.fourierMellin F A.Sf P.finiteTrace P.additiveMeasure
      P.multiplicativeMeasure P.W0 z * probeRealWeightMellin P.W1 w

def initialTripleMellinSummand (P : PrincipalData A σ η hS)
    (X Y Z : ℝ) (i : MellinSeriesIndex P) (t : ℝ × ℝ × ℝ) : ℂ :=
  let p := initialMellinPoint t
  tripleMellinWeight P X Y Z p.1 p.2.1 p.2.2 *
    weightedSeparatedSummand P i p.1 p.2.1 p.2.2

def initialAbsoluteMellinMajorant (P : PrincipalData A σ η hS)
    (X Y Z : ℝ) (t : ℝ × ℝ × ℝ) : ℝ :=
  let p := initialMellinPoint t
  ‖tripleMellinWeight P X Y Z p.1 p.2.1 p.2.2‖ *
    ∑' i : MellinSeriesIndex P, ‖weightedSeparatedSummand P i p.1 p.2.1 p.2.2‖

theorem tripleMellinWeight_integrable_of_nontrivialTrace (P : PrincipalData A σ η hS) (hne : ∀ v, P.finiteTrace v ≠ 1)
    (X Y Z : ℝ) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    Integrable (fun t : ℝ × ℝ × ℝ => tripleMellinWeight P X Y Z
      (initialMellinPoint t).1 (initialMellinPoint t).2.1 (initialMellinPoint t).2.2) := by
  letI : MeasurableSpace (SLocalProduct F A.Sf) := borel _
  letI : BorelSpace (SLocalProduct F A.Sf) := ⟨rfl⟩
  let w0 : NumberField.InfinitePlace F := Classical.arbitrary _
  obtain ⟨dt, hdt, hdis, hest⟩ := probe_sheet_mellin_estimates F A P.finiteTrace
    P.continuousTrace P.traceCompatible hne P.additiveMeasure P.multiplicativeMeasure
    P.additiveHaar P.multiplicativeHaar w0 P.W0 P.W1 P.annular P.compactSupport P.supportUnits
  rcases hest with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
  let M := ProbeWeight.fourierMellin F A.Sf P.finiteTrace P.additiveMeasure P.multiplicativeMeasure P.W0
  let W := probeRealWeightMellin P.W1
  have hM : comparisonRapidStripDecay M 2 2 := by
    intro B hB
    obtain ⟨C,hC,h⟩ := h5 2 2 B (by norm_num) le_rfl hB
    refine ⟨C + 1, by linarith, ?_⟩
    intro s hs
    have hsre : s.re = 2 := le_antisymm hs.2 hs.1
    have hh := h 2 (by simp) s.im
    have he : (2 : ℂ) + (s.im : ℂ) * Complex.I = s := by
      apply Complex.ext <;> simp [hsre]
    norm_num only [Complex.ofReal_ofNat] at hh
    rw [he] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hW : comparisonRapidStripDecay W 4 4 := by
    intro B hB
    obtain ⟨C,hC,h⟩ := h7 4 4 B le_rfl hB
    refine ⟨C + 1, by linarith, ?_⟩
    intro s hs
    have hsre : s.re = 4 := le_antisymm hs.2 hs.1
    have hh := h 4 (by simp) s.im
    have he : (4 : ℂ) + (s.im : ℂ) * Complex.I = s := by
      apply Complex.ext <;> simp [hsre]
    norm_num only [Complex.ofReal_ofNat] at hh
    rw [he] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  obtain ⟨C,hC,hbound⟩ := comparisonGaussianMellinWeight_polynomial_bound M W
    4 4 4 4 2 2 2 0 0 le_rfl le_rfl le_rfl (by norm_num) (by norm_num)
    le_rfl le_rfl hM hW
  have hm : Continuous (fun t : ℝ × ℝ × ℝ => M (initialMellinPoint t).2.2) :=
    h4.continuousOn.comp_continuous (by unfold initialMellinPoint; fun_prop)
      (by intro t; norm_num [initialMellinPoint])
  have hw : Continuous (fun t : ℝ × ℝ × ℝ => W (initialMellinPoint t).2.1) :=
    h6.continuous.comp (by unfold initialMellinPoint; fun_prop)
  have hcont : Continuous (fun t : ℝ × ℝ × ℝ => tripleMellinWeight P X Y Z
      (initialMellinPoint t).1 (initialMellinPoint t).2.1 (initialMellinPoint t).2.2) := by
    change Continuous (fun t => comparisonRealPower X (1 / 2 - (initialMellinPoint t).2.2) *
      comparisonRealPower Z ((initialMellinPoint t).1 + (initialMellinPoint t).2.2 - 1) *
      comparisonRealPower Y ((initialMellinPoint t).2.1 - 1) *
      Complex.exp (((initialMellinPoint t).1 + (initialMellinPoint t).2.2 - 1)^2) *
      M (initialMellinPoint t).2.2 * W (initialMellinPoint t).2.1)
    apply Continuous.mul _ hw
    apply Continuous.mul _ hm
    unfold comparisonRealPower initialMellinPoint
    fun_prop
  have hpow (q : ℝ) (hq : 0 < q) (s : ℂ) : ‖comparisonRealPower q s‖ = q ^ s.re := by
    rw [comparisonRealPower, Complex.norm_exp, Complex.mul_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.ofReal_re, Real.rpow_def_of_pos hq, mul_comm]
  apply ((comparisonHeightEnvelope_integrable 0 le_rfl).const_mul
    (X ^ (-(3 / 2 : ℝ)) * Z ^ (5 : ℝ) * Y ^ (3 : ℝ) * C)).mono' hcont.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  have hp : (initialMellinPoint t).1 ∈ comparisonClosedStrip 4 4 ∧
      (initialMellinPoint t).2.1 ∈ comparisonClosedStrip 4 4 ∧
      (initialMellinPoint t).2.2 ∈ comparisonClosedStrip 2 2 := by
    norm_num [initialMellinPoint, comparisonClosedStrip]
  have hh := hbound _ _ _ hp.1 hp.2.1 hp.2.2
  simp only [Real.rpow_zero, mul_one] at hh
  have hn : ‖tripleMellinWeight P X Y Z (initialMellinPoint t).1
      (initialMellinPoint t).2.1 (initialMellinPoint t).2.2‖ =
      X ^ (-(3 / 2 : ℝ)) * Z ^ (5 : ℝ) * Y ^ (3 : ℝ) *
      ‖comparisonGaussianMellinWeight M W (initialMellinPoint t).1
        (initialMellinPoint t).2.1 (initialMellinPoint t).2.2‖ := by
    change ‖comparisonRealPower X (1 / 2 - (initialMellinPoint t).2.2) *
      comparisonRealPower Z ((initialMellinPoint t).1 + (initialMellinPoint t).2.2 - 1) *
      comparisonRealPower Y ((initialMellinPoint t).2.1 - 1) *
      Complex.exp (((initialMellinPoint t).1 + (initialMellinPoint t).2.2 - 1)^2) *
      M (initialMellinPoint t).2.2 * W (initialMellinPoint t).2.1‖ = _
    simp only [norm_mul, hpow X hX, hpow Z hZ, hpow Y hY, comparisonGaussianMellinWeight]
    norm_num [initialMellinPoint, norm_mul]
    ring
  rw [hn]
  have hnonneg : 0 ≤ X ^ (-(3 / 2 : ℝ)) * Z ^ (5 : ℝ) * Y ^ (3 : ℝ) := by positivity
  have hh' := mul_le_mul_of_nonneg_left hh hnonneg
  simpa [initialMellinPoint, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_zero, zero_mul, zero_add, add_zero,
    mul_one, mul_assoc, Complex.natCast_im] using hh'

private theorem mellinSeriesIndex_countable (P : PrincipalData A σ η hS) :
    Countable (MellinSeriesIndex P) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have he := (ProbeExteriorIdealCount.ideal_norm_summable F A.cS 2 (by norm_num)).countable_support
  have hall : Function.support (fun I : A.Exterior => (idealNorm I.val) ^ (-(2 : ℝ))) =
      Set.univ := by
    ext I
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (Real.rpow_pos_of_pos (A.exteriorNorm_pos I) _).ne'
  rw [hall] at he
  letI : Countable A.Exterior := Set.countable_univ_iff.mp he
  change Countable ({u // u ∈ P.frequencies.reps} ×
    ({I : A.Exterior // Squarefree I.val} × A.Exterior × A.Exterior × A.Exterior))
  letI : Countable A.R := inferInstance
  exact inferInstance

theorem tripleMellin_majorant_of_integrable_weight (P : PrincipalData A σ η hS)
    (X Y Z : ℝ)
    (hweight : Integrable (fun t : ℝ × ℝ × ℝ =>
      tripleMellinWeight P X Y Z (initialMellinPoint t).1
        (initialMellinPoint t).2.1 (initialMellinPoint t).2.2)) :
    Integrable (initialAbsoluteMellinMajorant P X Y Z) ∧
    (∀ i : MellinSeriesIndex P, Integrable (initialTripleMellinSummand P X Y Z i)) ∧
    Summable (fun i : MellinSeriesIndex P =>
      ∫ t : ℝ × ℝ × ℝ, ‖initialTripleMellinSummand P X Y Z i t‖) := by
  letI : Countable (MellinSeriesIndex P) := mellinSeriesIndex_countable P
  let weight := fun t : ℝ × ℝ × ℝ => tripleMellinWeight P X Y Z
    (initialMellinPoint t).1 (initialMellinPoint t).2.1 (initialMellinPoint t).2.2
  let term := fun (i : MellinSeriesIndex P) (t : ℝ × ℝ × ℝ) =>
    weightedSeparatedSummand P i (initialMellinPoint t).1
      (initialMellinPoint t).2.1 (initialMellinPoint t).2.2
  let bound := fun i : MellinSeriesIndex P => separatedSeriesMajorant P i 4 4 2
  have hb : Summable bound := separatedSeriesMajorant_summable P 4 4 2
    (by norm_num) (by norm_num) (by norm_num)
  have hb0 (i : MellinSeriesIndex P) : 0 ≤ bound i := by
    dsimp [bound, separatedSeriesMajorant]
    have hc := (A.exteriorNorm_pos i.2.1.val).le
    have hn := (A.exteriorNorm_pos i.2.2.1).le
    have hs := (A.exteriorNorm_pos i.2.2.2.1).le
    have hr := (A.exteriorNorm_pos i.2.2.2.2).le
    positivity
  have hterm (i : MellinSeriesIndex P) (t : ℝ × ℝ × ℝ) : ‖term i t‖ ≤ bound i := by
    simpa [term, bound, initialMellinPoint] using
      weightedSeparatedSummand_norm_le P i (initialMellinPoint t).1
        (initialMellinPoint t).2.1 (initialMellinPoint t).2.2
  have hm (i : MellinSeriesIndex P) : AEStronglyMeasurable (term i) := by
    exact ((weightedSeparatedSummand_continuous P i).comp
      (by unfold initialMellinPoint; fun_prop)).aestronglyMeasurable
  have hn (t : ℝ × ℝ × ℝ) : Summable (fun i : MellinSeriesIndex P => ‖term i t‖) :=
    hb.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hterm i t)
  have hi (i : MellinSeriesIndex P) : Integrable (initialTripleMellinSummand P X Y Z i) := by
    apply (hweight.norm.const_mul (bound i)).mono'
      (hweight.aestronglyMeasurable.mul (hm i))
    apply Filter.Eventually.of_forall
    intro t
    change ‖weight t * term i t‖ ≤ bound i * ‖weight t‖
    rw [norm_mul, mul_comm (bound i)]
    exact mul_le_mul_of_nonneg_left (hterm i t) (norm_nonneg _)
  refine ⟨?_, hi, ?_⟩
  · apply (hweight.norm.const_mul (∑' i, bound i)).mono'
      (hweight.aestronglyMeasurable.norm.mul (AEStronglyMeasurable.tsum (fun i => (hm i).norm)))
    apply Filter.Eventually.of_forall
    intro t
    change ‖‖weight t‖ * ∑' i, ‖term i t‖‖ ≤ (∑' i, bound i) * ‖weight t‖
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (tsum_nonneg (fun _ => norm_nonneg _))),
      mul_comm (∑' i, bound i)]
    exact mul_le_mul_of_nonneg_left ((hn t).tsum_le_tsum (fun i => hterm i t) hb) (norm_nonneg _)
  · apply (hb.mul_right (∫ t, ‖weight t‖)).of_nonneg_of_le
      (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    intro i
    calc
      (∫ t, ‖initialTripleMellinSummand P X Y Z i t‖) ≤
          ∫ t, bound i * ‖weight t‖ :=
        integral_mono (hi i).norm (hweight.norm.const_mul (bound i)) (fun t => by
          change ‖weight t * term i t‖ ≤ bound i * ‖weight t‖
          rw [norm_mul, mul_comm (bound i)]
          exact mul_le_mul_of_nonneg_left (hterm i t) (norm_nonneg _))
      _ = bound i * ∫ t, ‖weight t‖ := integral_const_mul _ _

theorem tripleMellin_integrable_majorant_of_nontrivialTrace (P : PrincipalData A σ η hS)
    (hne : ∀ v, P.finiteTrace v ≠ 1)
    (X Y Z : ℝ) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    Integrable (initialAbsoluteMellinMajorant P X Y Z) ∧
    (∀ i : MellinSeriesIndex P, Integrable (initialTripleMellinSummand P X Y Z i)) ∧
    Summable (fun i : MellinSeriesIndex P =>
      ∫ t : ℝ × ℝ × ℝ, ‖initialTripleMellinSummand P X Y Z i t‖) :=
  tripleMellin_majorant_of_integrable_weight P X Y Z
    (tripleMellinWeight_integrable_of_nontrivialTrace P hne X Y Z hX hY hZ)

theorem tripleMellin_integrable_majorant (P : PrincipalData A σ η hS)
    (X Y Z : ℝ) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    Integrable (initialAbsoluteMellinMajorant P X Y Z) ∧
    (∀ i : MellinSeriesIndex P, Integrable (initialTripleMellinSummand P X Y Z i)) ∧
    Summable (fun i : MellinSeriesIndex P =>
      ∫ t : ℝ × ℝ × ℝ, ‖initialTripleMellinSummand P X Y Z i t‖) := by
  have hne : ∀ v, P.finiteTrace v ≠ 1 := by
    intro v heq
    obtain ⟨x, hx⟩ := PrincipalData.finiteTrace_ne_one A σ η hS P v
    exact hx (by rw [heq]; rfl)
  exact tripleMellin_integrable_majorant_of_nontrivialTrace P hne X Y Z hX hY hZ

theorem tripleMellin_sum_integral_interchange (P : PrincipalData A σ η hS)
    (X Y Z : ℝ) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    Integrable (fun t : ℝ × ℝ × ℝ =>
      ∑' i : MellinSeriesIndex P, initialTripleMellinSummand P X Y Z i t) ∧
    (∫ t : ℝ × ℝ × ℝ,
        ∑' i : MellinSeriesIndex P, initialTripleMellinSummand P X Y Z i t) =
      ∑' i : MellinSeriesIndex P,
        ∫ t : ℝ × ℝ × ℝ, initialTripleMellinSummand P X Y Z i t := by
  letI : Countable (MellinSeriesIndex P) := mellinSeriesIndex_countable P
  obtain ⟨hmajorant, hint, hsum⟩ := tripleMellin_integrable_majorant P X Y Z hX hY hZ
  refine ⟨hmajorant.mono' (AEStronglyMeasurable.tsum (fun i => (hint i).1)) ?_,
    (integral_tsum_of_summable_integral_norm hint hsum).symm⟩
  apply Filter.Eventually.of_forall
  intro t
  have hd : initialMellinPoint t ∈ separatedSeriesDomain := by
    norm_num [initialMellinPoint, separatedSeriesDomain, Complex.mul_re,
      Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]
  have hn := (separatedSeries_absolute_locallyUniform P).1 (initialMellinPoint t) hd
  have htn : Summable (fun i : MellinSeriesIndex P =>
      ‖initialTripleMellinSummand P X Y Z i t‖) := by
    simpa only [initialTripleMellinSummand, norm_mul] using
      hn.mul_left (‖tripleMellinWeight P X Y Z (initialMellinPoint t).1
        (initialMellinPoint t).2.1 (initialMellinPoint t).2.2‖)
  calc
    ‖∑' i : MellinSeriesIndex P, initialTripleMellinSummand P X Y Z i t‖ ≤
        ∑' i : MellinSeriesIndex P, ‖initialTripleMellinSummand P X Y Z i t‖ :=
      norm_tsum_le_tsum_norm htn
    _ = initialAbsoluteMellinMajorant P X Y Z t := by
      simp only [initialTripleMellinSummand, initialAbsoluteMellinMajorant, norm_mul,
        tsum_mul_left]

end
end NormalizedProbe
end DedekindZetaZeroFree

end
