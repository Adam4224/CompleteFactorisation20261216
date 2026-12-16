-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0243
public import DZ436.P0244

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.TameCompact.SmallZeroEntryCocycle
section






open scoped NumberField ValuativeRel Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPTameCompact

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

private lemma entry_c (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (g h : K0 F v) :
    c F v (g * h) = c F v g * a F v h + d F v g * c F v h := by
  simp [c, a, d, Matrix.mul_apply, Fin.sum_univ_two]

private lemma entry_a (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (g h : K0 F v) :
    a F v (g * h) = a F v g * a F v h + b F v g * c F v h := by
  simp [c, a, b, Matrix.mul_apply, Fin.sum_univ_two]

private lemma entry_d (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (g h : K0 F v) :
    d F v (g * h) = c F v g * b F v h + d F v g * d F v h := by
  simp [c, b, d, Matrix.mul_apply, Fin.sum_univ_two]

private lemma X_zero (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (g : K0 F v) (hc : c F v g = 0)
    (D : (K F v)ˣ) (hD : (D : K F v) = d F v g) :
    KubotaRankTwo.X (K F v) (inclusion F v g) = D := by
  apply Units.ext
  simpa [KubotaRankTwo.X, KubotaRankTwo.x, inclusion,
    KPLocalCube.integerInclusion, hc] using hD.symm

private lemma X_nonzero (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (g : K0 F v) (hc : c F v g ≠ 0)
    (C : (K F v)ˣ) (hC : (C : K F v) = c F v g) :
    KubotaRankTwo.X (K F v) (inclusion F v g) = C := by
  apply Units.ext
  simpa [KubotaRankTwo.X, KubotaRankTwo.x, inclusion,
    KPLocalCube.integerInclusion, hc] using hC.symm

private lemma kappa_raw (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (v : HeightOneSpectrum (𝓞 F))
    (g : K0 F v) (hc : c F v g ≠ 0) (hn : ‖c F v g‖ < 1)
    (C D : (K F v)ˣ) (hC : (C : K F v) = c F v g)
    (hD : (D : K F v) = d F v g) :
    kappa F v ζ hζ g = KPHilbert.B3 F ζ hζ (Sum.inr v) C
      (D / Matrix.GeneralLinearGroup.det (inclusion F v g)) := by
  have hd : d F v g ≠ 0 := hD ▸ D.ne_zero
  simp only [kappa, dif_pos hc, dif_pos hd, dif_pos hn]
  congr 1
  · apply Units.ext; exact hC.symm
  · apply Units.ext; simp [hD]

theorem kappa_mul_small_zero
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (v : HeightOneSpectrum (𝓞 F))
    (hv : ringChar (O F v ⧸ p F v) ≠ 3)
    (g h : K0 F v)
    (hc : ‖c F v g‖ < 1) (he : ‖c F v h‖ < 1)
    (hzero : c F v g = 0 ∨ c F v h = 0) :
    kappa F v ζ hζ (g * h) =
      kappa F v ζ hζ g * kappa F v ζ hζ h *
        KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v)
          (inclusion F v g) (inclusion F v h) := by
  let B := KPHilbert.B3 F ζ hζ (Sum.inr v)
  let i := unitInclusion F v
  obtain ⟨ag, hag⟩ := (diagonal_units F v g hc).1
  obtain ⟨dg, hdg⟩ := (diagonal_units F v g hc).2.1
  obtain ⟨ah, hah⟩ := (diagonal_units F v h he).1
  obtain ⟨dh, hdh⟩ := (diagonal_units F v h he).2.1
  let A := i ag
  let D := i dg
  let U := i ah
  let V := i dh
  let pg := Matrix.GeneralLinearGroup.det g
  let ph := Matrix.GeneralLinearGroup.det h
  let P := i pg
  let Q := i ph
  have hA : (A : K F v) = a F v g := congrArg (fun x : O F v => (x : K F v)) hag
  have hD : (D : K F v) = d F v g := congrArg (fun x : O F v => (x : K F v)) hdg
  have hU : (U : K F v) = a F v h := congrArg (fun x : O F v => (x : K F v)) hah
  have hV : (V : K F v) = d F v h := congrArg (fun x : O F v => (x : K F v)) hdh
  have hP : Matrix.GeneralLinearGroup.det (inclusion F v g) = P :=
    Matrix.GeneralLinearGroup.map_det _ _
  have hQ : Matrix.GeneralLinearGroup.det (inclusion F v h) = Q :=
    Matrix.GeneralLinearGroup.map_det _ _
  have hPQ : Matrix.GeneralLinearGroup.det (inclusion F v (g * h)) = P * Q := by
    rw [map_mul, map_mul, hP, hQ]
  have hL : ∀ x y z, B (x*y) z = B x z * B y z :=
    (KPHilbert.B3_laws F ζ hζ (Sum.inr v)).1
  have hR : ∀ x y z, B x (y*z) = B x y * B x z :=
    (KPHilbert.B3_laws F ζ hζ (Sum.inr v)).2.1
  have hSk : ∀ x y, B x y = (B y x)⁻¹ :=
    (KPHilbert.B3_laws F ζ hζ (Sum.inr v)).2.2.1
  have hInv : ∀ x y, B x y⁻¹ = (B x y)⁻¹ :=
    KubotaDefectSymbolAlgebra.inv_right (K F v) (rootsOfUnity 3 F) B hR
  have hUU : ∀ x y : (O F v)ˣ, B (i x) (i y) = 1 := B3_units F v ζ hζ hv
  have hSigma : KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v)
      (inclusion F v g) (inclusion F v h) =
      B (KubotaRankTwo.X (K F v) (inclusion F v (g * h)) /
          KubotaRankTwo.X (K F v) (inclusion F v g))
        (KubotaRankTwo.X (K F v) (inclusion F v (g * h)) /
          (KubotaRankTwo.X (K F v) (inclusion F v h) * P)) := by
    unfold KPLocalCover.sigmaTwo
    rw [det_twist_trivial F v ζ hζ hv g h, mul_one]
    unfold KubotaElementaryLastArgument.tau
    rw [← map_mul, hP]
  rcases hzero with hcg | hch
  · have hzg : c F v (g * h) = d F v g * c F v h := by
      rw [entry_c, hcg, zero_mul, zero_add]
    have hn : ‖c F v (g * h)‖ < 1 := by
      rw [hzg, norm_mul]
      calc
        ‖d F v g‖ * ‖c F v h‖ ≤ 1 * ‖c F v h‖ :=
          mul_le_mul_of_nonneg_right ((det_norm_and_entries F v g).2 1 1) (norm_nonneg _)
        _ < 1 := by simpa using he
    rw [kappa_zero F v ζ hζ g hcg, one_mul]
    by_cases hch : c F v h = 0
    · have hz : c F v (g * h) = 0 := by rw [hzg, hch, mul_zero]
      rw [kappa_zero F v ζ hζ h hch, kappa_zero F v ζ hζ (g*h) hz, one_mul]
      have hdprod : ((D * V : (K F v)ˣ) : K F v) = d F v (g*h) := by
        simp [entry_d, hcg, hD, hV]
      rw [hSigma, X_zero F v (g*h) hz (D*V) hdprod,
        X_zero F v g hcg D hD, X_zero F v h hch V hV]
      have eq1 : D * V / D = V := by apply Units.ext; simp only [Units.val_div_eq_div_val, Units.val_mul]; field_simp
      have eq2 : D * V / (V * P) = D / P := by apply Units.ext; simp only [Units.val_div_eq_div_val, Units.val_mul]; field_simp
      rw [eq1, eq2]
      exact (hUU dh (dg / pg)).symm.trans (by simp [i, D, P, V])
    · let E := Units.mk0 (c F v h) hch
      have hz : c F v (g*h) ≠ 0 := by
        rw [hzg]; exact mul_ne_zero (diagonal_units F v g hc).2.2.2 hch
      have hDE : ((D*E : (K F v)ˣ) : K F v) = c F v (g*h) := by simp [E, hD, hzg]
      have hdprod : ((D*V : (K F v)ˣ) : K F v) = d F v (g*h) := by
        simp [entry_d, hcg, hD, hV]
      rw [kappa_raw F ζ hζ v (g*h) hz hn (D*E) (D*V) hDE hdprod,
        kappa_raw F ζ hζ v h hch he E V rfl hV, hPQ, hQ,
        hSigma, X_nonzero F v (g*h) hz (D*E) hDE,
        X_zero F v g hcg D hD, X_nonzero F v h hch E rfl]
      change B (D*E) ((D*V)/(P*Q)) = B E (V/Q) * B (D*E/D) (D*E/(E*P))
      have eq1 : D*E/D = E := by apply Units.ext; simp only [Units.val_div_eq_div_val, Units.val_mul]; field_simp
      have eq2 : D*E/(E*P) = D/P := by apply Units.ext; simp only [Units.val_div_eq_div_val, Units.val_mul]; field_simp
      have eq3 : (D*V)/(P*Q) = (D/P)*(V/Q) := by apply Units.ext; simp only [Units.val_div_eq_div_val, Units.val_mul]; field_simp
      rw [eq1, eq2, eq3, hL, hR, hR]
      have uu1 : B D (D/P) = 1 := by simpa [D, P, i] using hUU dg (dg/pg)
      have uu2 : B D (V/Q) = 1 := by simpa [D, V, Q, i] using hUU dg (dh/ph)
      rw [uu1, uu2, one_mul, one_mul]; exact mul_comm _ _
  · have hzg : c F v (g*h) = c F v g * a F v h := by
      rw [entry_c, hch, mul_zero, add_zero]
    have hn : ‖c F v (g*h)‖ < 1 := by
      rw [hzg, norm_mul]
      calc
        ‖c F v g‖ * ‖a F v h‖ ≤ ‖c F v g‖ * 1 :=
          mul_le_mul_of_nonneg_left ((det_norm_and_entries F v h).2 0 0) (norm_nonneg _)
        _ < 1 := by simpa using hc
    rw [kappa_zero F v ζ hζ h hch, mul_one]
    by_cases hcg : c F v g = 0
    · have hz : c F v (g*h) = 0 := by rw [hzg, hcg, zero_mul]
      rw [kappa_zero F v ζ hζ g hcg, kappa_zero F v ζ hζ (g*h) hz, one_mul]
      have hdprod : ((D * V : (K F v)ˣ) : K F v) = d F v (g*h) := by
        simp [entry_d, hcg, hD, hV]
      rw [hSigma, X_zero F v (g*h) hz (D*V) hdprod,
        X_zero F v g hcg D hD, X_zero F v h hch V hV]
      have eq1 : D * V / D = V := by
        apply Units.ext; simp only [Units.val_div_eq_div_val, Units.val_mul]; field_simp
      have eq2 : D * V / (V * P) = D / P := by
        apply Units.ext; simp only [Units.val_div_eq_div_val, Units.val_mul]; field_simp
      rw [eq1, eq2]
      exact (hUU dh (dg / pg)).symm.trans (by simp [i, D, P, V])
    · let C := Units.mk0 (c F v g) hcg
      have hz : c F v (g*h) ≠ 0 := by
        rw [hzg]; exact mul_ne_zero hcg (diagonal_units F v h he).2.2.1
      have hCU : ((C*U : (K F v)ˣ) : K F v) = c F v (g*h) := by simp [C, hU, hzg]
      have hAU : ((A*U : (K F v)ˣ) : K F v) = a F v (g*h) := by
        simp [entry_a, hch, hA, hU]
      have hgk : kappa F v ζ hζ g = B C A⁻¹ := by
        rw [kappa_active F v ζ hζ hv g hcg hc]
        congr 1
        apply Units.ext; simp only [Units.val_mk0, Units.val_inv_eq_inv_val, hA]
      have hghk : kappa F v ζ hζ (g*h) = B (C*U) (A*U)⁻¹ := by
        rw [kappa_active F v ζ hζ hv (g*h) hz hn]
        congr 1
        · apply Units.ext; exact hCU.symm
        · apply Units.ext; simp only [Units.val_mk0, Units.val_inv_eq_inv_val, hAU]
      rw [hgk, hghk, hSigma, X_nonzero F v (g*h) hz (C*U) hCU,
        X_nonzero F v g hcg C rfl, X_zero F v h hch V hV]
      change B (C*U) (A*U)⁻¹ = B C A⁻¹ * B (C*U/C) (C*U/(V*P))
      have eq1 : C*U/C = U := by
        apply Units.ext; simp only [Units.val_div_eq_div_val, Units.val_mul]; field_simp
      have eq2 : C*U/(V*P) = C * (U/(V*P)) := by
        apply Units.ext; simp only [Units.val_div_eq_div_val, Units.val_mul]; field_simp
      have eq3 : (A*U)⁻¹ = A⁻¹ * U⁻¹ := by
        apply Units.ext; simp only [Units.val_inv_eq_inv_val, Units.val_mul]; exact mul_inv _ _
      have uu1 : B U A⁻¹ = 1 := by simpa only [A, U, ← map_inv] using hUU ah ag⁻¹
      have uu2 : B U U⁻¹ = 1 := by simpa only [U, ← map_inv] using hUU ah ah⁻¹
      have uu3 : B U (U/(V*P)) = 1 := by
        simpa only [U, V, P, ← map_mul, ← map_div] using hUU ah (ah/(dh*pg))
      rw [eq1, eq2, eq3, hL, hR, hR, hR, uu1, uu2, uu3,
        one_mul, mul_one, mul_one, hSk U C, ← hInv C U]

end
end DedekindZetaZeroFree.KPTameCompact

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.TameCompact.UnitEntryCocycle
section






open scoped NumberField ValuativeRel Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPTameCompact

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (v : HeightOneSpectrum (𝓞 F))
variable (hv : ringChar (O F v ⧸ p F v) ≠ 3)

private lemma norm_unit (x : K F v) (hx : ‖x‖ = 1) :
    ∃ u : (O F v)ˣ, (unitInclusion F v u : K F v) = x := by
  letI : ValuativeRel (K F v) := ClassFieldTheory.finitePlaceCompletionValuativeRel F v
  letI : (Valued.v : Valuation (K F v) (WithZero (Multiplicative ℤ))).Compatible := Valuation.Compatible.ofValuation _
  have hnorm : (Valued.v x : WithZero (Multiplicative ℤ)) = 1 := by
    apply le_antisymm
    · simpa using (Valued.toNormedField.norm_le_iff (x := x) (x' := 1)).mp (by simp [hx])
    · simpa using (Valued.toNormedField.norm_le_iff (x := 1) (x' := x)).mp (by simp [hx])
  have mem (y : K F v) (hy : (Valued.v y : WithZero (Multiplicative ℤ)) ≤ 1) : y ∈ O F v := by
    change ValuativeRel.valuation (K F v) y ≤ 1
    rw [← Valuation.vle_one_iff, Valuation.vle_one_iff (Valued.v : Valuation (K F v) (WithZero (Multiplicative ℤ)))]
    exact hy
  have hn : x ≠ 0 := by intro h; simp [h] at hx
  let u : (O F v)ˣ := ⟨⟨x, mem x hnorm.le⟩, ⟨x⁻¹, mem _ (by simp [map_inv₀, hnorm])⟩,
    by apply Subtype.ext; simp [hn], by apply Subtype.ext; simp [hn]⟩
  exact ⟨u, rfl⟩

private lemma norm_integer_le_one (x : O F v) : ‖(x : K F v)‖ ≤ 1 := by
  letI : ValuativeRel (K F v) := ClassFieldTheory.finitePlaceCompletionValuativeRel F v
  letI : (Valued.v : Valuation (K F v) (WithZero (Multiplicative ℤ))).Compatible :=
    Valuation.Compatible.ofValuation _
  rw [← norm_one (α := K F v)]
  apply (Valued.toNormedField.norm_le_iff (x := (x : K F v)) (x' := 1)).mpr
  simp only [map_one]
  exact (Valuation.vle_one_iff (Valued.v : Valuation (K F v) (WithZero (Multiplicative ℤ)))).mp
    ((Valuation.vle_one_iff (ValuativeRel.valuation (K F v))).mpr x.property)

private lemma norm_of_integer_unit (x : (O F v)ˣ) :
    ‖(unitInclusion F v x : K F v)‖ = 1 := by
  have h1 := norm_integer_le_one F v (x : O F v)
  have h2 := norm_integer_le_one F v (↑(x⁻¹) : O F v)
  change ‖(unitInclusion F v x : K F v)‖ ≤ 1 at h1
  change ‖(unitInclusion F v (x⁻¹) : K F v)‖ ≤ 1 at h2
  have hi : ‖(unitInclusion F v x : K F v)⁻¹‖ ≤ 1 := by simpa using h2
  have hpos : 0 < ‖(unitInclusion F v x : K F v)‖ := norm_pos_iff.mpr (Units.ne_zero _)
  have heq : ‖(unitInclusion F v x : K F v)‖ *
      ‖(unitInclusion F v x : K F v)⁻¹‖ = 1 := by
    rw [← norm_mul, mul_inv_cancel₀ (Units.ne_zero _), norm_one]
  nlinarith [norm_nonneg ((unitInclusion F v x : K F v)⁻¹)]

include hv

private lemma B3_norm_units (x y : (K F v)ˣ)
    (hx : ‖(x : K F v)‖ = 1) (hy : ‖(y : K F v)‖ = 1) :
    KPHilbert.B3 F ζ hζ (Sum.inr v) x y = 1 := by
  obtain ⟨u, hu⟩ := norm_unit F v _ hx
  obtain ⟨w, hw⟩ := norm_unit F v _ hy
  have eu : unitInclusion F v u = x := Units.ext hu
  have ew : unitInclusion F v w = y := Units.ext hw
  rw [← eu, ← ew]
  exact B3_units F v ζ hζ hv u w

private lemma B3_norm_congruent (x y y' : (K F v)ˣ)
    (hy : ‖(y : K F v)‖ = 1) (hy' : ‖(y' : K F v)‖ = 1)
    (hdiff : ‖(y : K F v) - (y' : K F v)‖ < 1) :
    KPHilbert.B3 F ζ hζ (Sum.inr v) x y =
      KPHilbert.B3 F ζ hζ (Sum.inr v) x y' := by
  obtain ⟨u, hu⟩ := norm_unit F v _ hy
  obtain ⟨w, hw⟩ := norm_unit F v _ hy'
  have eu : unitInclusion F v u = y := Units.ext hu
  have ew : unitInclusion F v w = y' := Units.ext hw
  rw [← eu, ← ew]
  apply B3_congruent_right F v ζ hζ hv
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  letI : ValuativeRel (K F v) := ClassFieldTheory.finitePlaceCompletionValuativeRel F v
  letI : (Valued.v : Valuation (K F v) (WithZero (Multiplicative ℤ))).Compatible :=
    Valuation.Compatible.ofValuation _
  change (u : O F v) - w ∈ IsLocalRing.maximalIdeal (O F v)
  apply (Valuation.mem_maximalIdeal_iff (K F v) (ValuativeRel.valuation (K F v))).mpr
  rw [← Valuation.vlt_one_iff, Valuation.vlt_one_iff
    (Valued.v : Valuation (K F v) (WithZero (Multiplicative ℤ)))]
  have hd : ‖((u : O F v) : K F v) - ((w : O F v) : K F v)‖ < ‖(1 : K F v)‖ := by
    change ‖(unitInclusion F v u : K F v) - (unitInclusion F v w : K F v)‖ < _
    simpa [hu, hw] using hdiff
  exact (lt_iff_not_ge).mpr (fun hn => (not_le_of_gt hd)
    ((Valued.toNormedField.norm_le_iff).mpr (by simpa using hn)))

private lemma X_inclusion (g : K0 F v) (hc : c F v g ≠ 0) :
    KubotaRankTwo.X (K F v) (inclusion F v g) = Units.mk0 (c F v g) hc := by
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, inclusion,
    KPLocalCube.integerInclusion, Matrix.GeneralLinearGroup.map_apply, hc]

include hv

theorem unit_unit (g h : K0 F v)
    (hc : ‖c F v g‖ = 1) (he : ‖c F v h‖ = 1) :
    kappa F v ζ hζ (g * h) =
      kappa F v ζ hζ g * kappa F v ζ hζ h *
        KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v)
          (inclusion F v g) (inclusion F v h) := by
  have hc0 : c F v g ≠ 0 := by intro h0; simp [h0] at hc
  have he0 : c F v h ≠ 0 := by intro h0; simp [h0] at he
  rw [kappa_norm_one F v ζ hζ g hc, kappa_norm_one F v ζ hζ h he,
    one_mul, one_mul]
  let C : (K F v)ˣ := Units.mk0 (c F v g) hc0
  let E : (K F v)ˣ := Units.mk0 (c F v h) he0
  let D : (K F v)ˣ := Matrix.GeneralLinearGroup.det (inclusion F v g)
  let H : (K F v)ˣ := Matrix.GeneralLinearGroup.det (inclusion F v h)
  let Z := KubotaRankTwo.X (K F v) (inclusion F v (g * h))
  let B := KPHilbert.B3 F ζ hζ (Sum.inr v)
  have hD : ‖(D : K F v)‖ = 1 := (det_norm_and_entries F v g).1
  have hH : ‖(H : K F v)‖ = 1 := (det_norm_and_entries F v h).1
  have hC : ‖(C : K F v)‖ = 1 := hc
  have hE : ‖(E : K F v)‖ = 1 := he
  have hED : ‖((E * D : (K F v)ˣ) : K F v)‖ = 1 := by
    change ‖(E : K F v) * (D : K F v)‖ = 1
    simp [norm_mul, hE, hD]
  have hratio : ‖((C / (E * D) : (K F v)ˣ) : K F v)‖ = 1 := by
    simp only [Units.val_div_eq_div_val, Units.val_mul, norm_div, norm_mul, hC, hE, hD, one_mul, div_self one_ne_zero]
  obtain ⟨hL, hR, hskew, _, _, halt⟩ := KPHilbert.B3_laws F ζ hζ (Sum.inr v)
  have hsigma : KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v)
      (inclusion F v g) (inclusion F v h) = B Z (C / (E * D)) := by
    unfold KPLocalCover.sigmaTwo
    rw [det_twist_trivial F v ζ hζ hv g h, mul_one]
    unfold KubotaElementaryLastArgument.tau
    rw [← map_mul, X_inclusion F v hv g hc0, X_inclusion F v hv h he0]
    change B (Z / C) (Z / (E * D)) = B Z (C / (E * D))
    rw [KubotaDefectSymbolAlgebra.div_left _ _ B hL,
      KubotaDefectSymbolAlgebra.div_right _ _ B hR,
      KubotaDefectSymbolAlgebra.div_right _ _ B hR,
      KubotaDefectSymbolAlgebra.div_right _ _ B hR]
    dsimp only [B]
    rw [(halt Z).1, B3_norm_units F ζ hζ v hv C (E * D) hC hED,
      hskew C Z]
    simp only [one_div, div_one]
    change (B Z (E * D))⁻¹ / (B Z C)⁻¹ = B Z C / B Z (E * D)
    exact inv_div_inv _ _
  rw [hsigma]
  by_cases hsmall : ‖c F v (g * h)‖ < 1
  · have htunit := (diagonal_units F v (g * h) hsmall).2.1
    obtain ⟨T, hT⟩ := htunit
    have ht : ‖d F v (g * h)‖ = 1 := by
      have hn := norm_of_integer_unit F v T
      change ‖((T : O F v) : K F v)‖ = 1 at hn
      simpa only [hT] using hn
    have ht0 := (diagonal_units F v (g * h) hsmall).2.2.2
    by_cases hz : c F v (g * h) = 0
    · rw [kappa_zero F v ζ hζ (g * h) hz]
      symm
      apply B3_norm_units F ζ hζ v hv Z (C / (E * D)) _ hratio
      change ‖KubotaRankTwo.x (K F v) (inclusion F v (g * h))‖ = 1
      unfold KubotaRankTwo.x
      have hzmap : ((inclusion F v (g * h) : Matrix (Fin 2) (Fin 2) (K F v))) 1 0 = 0 := hz
      rw [if_pos hzmap]
      exact ht
    · have hzX : Z = Units.mk0 (c F v (g * h)) hz := X_inclusion F v hv (g * h) hz
      have hdet : Δ F v (g * h) = (D : K F v) * (H : K F v) := by
        simp [Δ, D, H]
      let Y : (K F v)ˣ := Units.mk0 (d F v (g * h) / Δ F v (g * h))
        (div_ne_zero ht0 (Matrix.GeneralLinearGroup.det_ne_zero (inclusion F v (g * h))))
      have hy : ‖(Y : K F v)‖ = 1 := by
        change ‖d F v (g * h) / Δ F v (g * h)‖ = 1
        rw [norm_div, ht, (det_norm_and_entries F v (g * h)).1, div_self one_ne_zero]
      have hyr : ‖((-(C / (E * D)) : (K F v)ˣ) : K F v)‖ = 1 := by
        change ‖-((C / (E * D) : (K F v)ˣ) : K F v)‖ = 1
        simpa using hratio
      have hid : c F v h * d F v (g * h) =
          d F v h * c F v (g * h) - c F v g * Δ F v h := by
        simp only [d, c, Δ, inclusion, KPLocalCube.integerInclusion,
          Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          map_add, map_mul, Matrix.GeneralLinearGroup.val_det_apply,
          Matrix.det_fin_two, Matrix.GeneralLinearGroup.map_apply]
        simp only [Subring.coe_add, Subring.coe_mul, Subring.subtype_apply]
        ring
      have hdiff : (Y : K F v) - (-(C / (E * D)) : (K F v)ˣ) =
          d F v h * c F v (g * h) / ((E : K F v) * (D : K F v) * (H : K F v)) := by
        simp only [Units.val_neg, Units.val_div_eq_div_val, Units.val_mul]
        change d F v (g * h) / Δ F v (g * h) -
          -(c F v g / (c F v h * (D : K F v))) = _
        rw [hdet]
        have hnE := E.ne_zero
        have hnD := D.ne_zero
        have hnH := H.ne_zero
        change c F v h * d F v (g * h) = d F v h * c F v (g * h) - c F v g * (H : K F v) at hid
        change (E : K F v) * d F v (g * h) = d F v h * c F v (g * h) - c F v g * (H : K F v) at hid
        change d F v (g * h) / ((D : K F v) * H) -
          -(c F v g / ((E : K F v) * D)) = _
        field_simp
        linear_combination hid
      have hdsmall : ‖(Y : K F v) - (-(C / (E * D)) : (K F v)ˣ)‖ < 1 := by
        rw [hdiff]
        simp only [norm_div, norm_mul, hE, hD, hH, one_mul, div_one]
        have hdle := (det_norm_and_entries F v h).2 1 1
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hdle) hsmall
      have hk : kappa F v ζ hζ (g * h) = B Z Y := by
        simp only [kappa, dif_pos hz, dif_pos ht0, dif_pos hsmall]
        rw [hzX]
      rw [hk]
      dsimp only [B]
      rw [B3_norm_congruent F ζ hζ v hv Z Y (-(C / (E * D))) hy hyr hdsmall]
      have hn : -(C / (E * D)) = (-1 : (K F v)ˣ) * (C / (E * D)) := by simp
      rw [hn, hR, (halt Z).2.1, one_mul]
  · have hn : ‖c F v (g * h)‖ = 1 := le_antisymm
        ((det_norm_and_entries F v (g * h)).2 1 0) (le_of_not_gt hsmall)
    have hz : c F v (g * h) ≠ 0 := by intro hz; simp [hz] at hn
    rw [kappa_norm_one F v ζ hζ (g * h) hn]
    symm
    apply B3_norm_units F ζ hζ v hv Z (C / (E * D)) _ hratio
    rw [show Z = Units.mk0 (c F v (g * h)) hz from X_inclusion F v hv (g * h) hz]
    exact hn

end
end DedekindZetaZeroFree.KPTameCompact

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.TameCompact.IntegralCompactSplitting
section










open scoped NumberField ValuativeRel Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGoodCompactSplitting

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (v : HeightOneSpectrum (𝓞 F))
variable (hv : ringChar (KPTameCompact.O F v ⧸ KPTameCompact.p F v) ≠ 3)

include hv

theorem kappa_mul (g h : KPTameCompact.K0 F v) :
    KPTameCompact.kappa F v ζ hζ (g * h) =
      KPTameCompact.kappa F v ζ hζ g *
        KPTameCompact.kappa F v ζ hζ h *
          KPLocalCover.sigmaTwo F ζ hζ (Sum.inr v)
            (KPTameCompact.inclusion F v g)
            (KPTameCompact.inclusion F v h) := by
  have hg := (KPTameCompact.det_norm_and_entries F v g).2 1 0
  have hh := (KPTameCompact.det_norm_and_entries F v h).2 1 0
  rcases hg.lt_or_eq with hg | hg <;> rcases hh.lt_or_eq with hh | hh
  · by_cases hz : KPTameCompact.c F v g = 0 ∨ KPTameCompact.c F v h = 0
    · exact KPTameCompact.kappa_mul_small_zero F ζ hζ v hv g h hg hh hz
    · push Not at hz
      exact KPTameCompact.kappa_mul_small_nonzero F v ζ hζ hv g h hz.1 hz.2 hg hh
  · exact KPTameCompact.kappa_mul_small_unit F ζ hζ v hv g h ⟨hg, hh⟩
  · exact KPTameCompact.kappa_mul_unit_small F ζ hζ v hv g h ⟨hg, hh⟩
  · exact KPTameCompact.unit_unit F ζ hζ v hv g h hg hh

theorem kappa_one :
    KPTameCompact.kappa F v ζ hζ (1 : KPTameCompact.K0 F v) = 1 := by
  apply KPTameCompact.kappa_zero F v ζ hζ
  simp [KPTameCompact.c, Matrix.one_apply]

def kStar : KPTameCompact.K0 F v →*
    KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr v) where
  toFun g := ⟨KPTameCompact.inclusion F v g, KPTameCompact.kappa F v ζ hζ g⟩
  map_one' := by
    exact congrArg₂ KPLocalCover.CubicGL2Raw.mk
      ((KPTameCompact.inclusion F v).map_one) (kappa_one F ζ hζ v hv)
  map_mul' g h := by
    exact congrArg₂ KPLocalCover.CubicGL2Raw.mk
      ((KPTameCompact.inclusion F v).map_mul g h) (kappa_mul F ζ hζ v hv g h)

theorem kStar_eq_section_on_Gamma (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F v m)
    (g : KPTameCompact.K0 F v)
    (hg : KPTameCompact.inclusion F v g ∈ KPLocalCube.Gamma F v m) :
    kStar F ζ hζ v hv g =
      KPLocalCover.sectionMap F ζ hζ (Sum.inr v)
        (KPTameCompact.inclusion F v g) := by
  apply congrArg (@KPLocalCover.CubicGL2Raw.mk F _ _ ζ hζ (Sum.inr v)
    (KPTameCompact.inclusion F v g))
  obtain ⟨td, htd⟩ := (hm.2 _ hg).1 1
  obtain ⟨te, hte⟩ := (hm.2 _ hg).2
  have hd : ((td ^ 3 : (KPTameCompact.K F v)ˣ) : KPTameCompact.K F v) =
      KPTameCompact.d F v g := htd
  have hdet : te ^ 3 = Matrix.GeneralLinearGroup.det (KPTameCompact.inclusion F v g) := hte
  simp only [KPTameCompact.kappa]
  split_ifs with hc hd' hn
  · have he : Units.mk0 (KPTameCompact.d F v g / KPTameCompact.Δ F v g)
        (div_ne_zero hd' (Matrix.GeneralLinearGroup.det_ne_zero
          (KPTameCompact.inclusion F v g))) = (td / te) ^ 3 := by
      apply Units.ext
      simp only [div_pow, Units.val_div_eq_div_val]
      rw [hd, hdet]
      rfl
    rw [he]
    exact ((KPHilbert.B3_laws F ζ hζ (Sum.inr v)).2.2.2.2.1 _ _).2
  all_goals rfl

theorem kStar_continuous (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F v m) :
    letI := KPLocalChartTopology.translatedTopology F ζ hζ v m
    Continuous (kStar F ζ hζ v hv) := by
  letI := KPLocalChartTopology.translatedTopology F ζ hζ v m
  letI := (KPLocalChartTopology.finite_topological_group F ζ hζ v m hm).2.2
  have hi : Continuous (KPTameCompact.inclusion F v) :=
    (continuous_subtype_val : Continuous (KPTameCompact.O F v).subtype).generalLinearGroup_map
  let S : Set (KPTameCompact.K0 F v) :=
    KPTameCompact.inclusion F v ⁻¹' (KPLocalCube.Gamma F v m : Set _)
  have hS : IsOpen S := (KPLocalCube.Gamma_compact_open F v m hm.1).2.preimage hi
  let q : S → KPLocalCube.Gamma F v m := fun g =>
    ⟨KPTameCompact.inclusion F v g.val, g.property⟩
  have hq : Continuous q := (hi.comp continuous_subtype_val).subtype_mk _
  have hchart := (KPLocalChartTopology.translatedChart_isOpenEmbedding
    F ζ hζ v m hm 1).continuous
  have hres : Continuous (fun g : S => kStar F ζ hζ v hv g.val) := by
    convert hchart.comp hq using 1
    ext g
    simp only [Function.comp_apply, KPLocalChartTopology.translatedChart, one_mul]
    exact kStar_eq_section_on_Gamma F ζ hζ v hv m hm g.val g.property
  apply continuous_of_continuousAt_one (kStar F ζ hζ v hv)
  apply (continuousOn_iff_continuous_restrict.mpr hres).continuousAt
  apply hS.mem_nhds
  change KPTameCompact.inclusion F v 1 ∈ KPLocalCube.Gamma F v m
  rw [map_one]
  exact Subgroup.one_mem _

theorem kStar_compact_image (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F v m) :
    letI := KPLocalChartTopology.translatedTopology F ζ hζ v m
    IsCompact (Set.range (kStar F ζ hζ v hv)) := by
  letI := KPLocalChartTopology.translatedTopology F ζ hζ v m
  letI : ValuativeRel (KPTameCompact.K F v) :=
    ClassFieldTheory.finitePlaceCompletionValuativeRel F v
  letI : IsNonarchimedeanLocalField (KPTameCompact.K F v) :=
    ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F v
  letI : CompactSpace (KPTameCompact.O F v) := inferInstance
  letI : CompactSpace (Matrix (Fin 2) (Fin 2) (KPTameCompact.O F v)) :=
    inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → KPTameCompact.O F v))
  letI : CompactSpace (KPTameCompact.K0 F v) := inferInstance
  exact isCompact_range (kStar_continuous F ζ hζ v hv m hm)

theorem kStar_open_image (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F v m) :
    letI := KPLocalChartTopology.translatedTopology F ζ hζ v m
    IsOpen (Set.range (kStar F ζ hζ v hv)) := by
  letI := KPLocalChartTopology.translatedTopology F ζ hζ v m
  letI := (KPLocalChartTopology.finite_topological_group F ζ hζ v m hm).2.2
  have hopen := (KPLocalChartTopology.translatedChart_isOpenEmbedding
    F ζ hζ v m hm 1).isOpen_range
  have hsub : Set.range (KPLocalChartTopology.translatedChart F ζ hζ v m 1) ⊆
      Set.range (kStar F ζ hζ v hv) := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨g, hg, he⟩ := k.property
    refine ⟨g, ?_⟩
    simp only [KPLocalChartTopology.translatedChart, one_mul]
    rw [kStar_eq_section_on_Gamma F ζ hζ v hv m hm g (he ▸ k.property), he]
  rw [← MonoidHom.coe_range]
  apply Subgroup.isOpen_of_mem_nhds
  apply Filter.mem_of_superset (hopen.mem_nhds (x := 1) ?_) hsub
  refine ⟨1, ?_⟩
  simp only [KPLocalChartTopology.translatedChart, one_mul]
  rfl

theorem kStar_upper_triangular (g : KPTameCompact.K0 F v)
    (hc : KPTameCompact.c F v g = 0) :
    kStar F ζ hζ v hv g =
      KPLocalCover.sectionMap F ζ hζ (Sum.inr v)
        (KPTameCompact.inclusion F v g) := by
  exact congrArg (@KPLocalCover.CubicGL2Raw.mk F _ _ ζ hζ (Sum.inr v) (KPTameCompact.inclusion F v g))
    (KPTameCompact.kappa_zero F v ζ hζ g hc)

theorem kStar_swap (g : KPTameCompact.K0 F v)
    (hc : KPTameCompact.c F v g = 1) :
    kStar F ζ hζ v hv g =
      KPLocalCover.sectionMap F ζ hζ (Sum.inr v)
        (KPTameCompact.inclusion F v g) := by
  exact congrArg (@KPLocalCover.CubicGL2Raw.mk F _ _ ζ hζ (Sum.inr v) (KPTameCompact.inclusion F v g))
    (KPTameCompact.kappa_norm_one F v ζ hζ g (by rw [hc, norm_one]))

theorem kStar_unit_diagonal (u u' : (KPTameCompact.O F v)ˣ)
    (g : KPTameCompact.K0 F v)
    (hg : (g : Matrix (Fin 2) (Fin 2) (KPTameCompact.O F v)) =
      !![(u : KPTameCompact.O F v), 0; 0, (u' : KPTameCompact.O F v)]) :
    kStar F ζ hζ v hv g =
      KPLocalCover.sectionMap F ζ hζ (Sum.inr v)
        (KPTameCompact.inclusion F v g) := by
  apply kStar_upper_triangular F ζ hζ v hv
  simp [KPTameCompact.c, hg]

theorem kStar_swap_matrix (g : KPTameCompact.K0 F v)
    (hg : (g : Matrix (Fin 2) (Fin 2) (KPTameCompact.O F v)) = !![0, 1; 1, 0]) :
    kStar F ζ hζ v hv g =
      KPLocalCover.sectionMap F ζ hζ (Sum.inr v)
        (KPTameCompact.inclusion F v g) := by
  apply kStar_swap F ζ hζ v hv
  simp [KPTameCompact.c, hg]

theorem kStar_upper_root_matrix (t : KPTameCompact.O F v)
    (g : KPTameCompact.K0 F v)
    (hg : (g : Matrix (Fin 2) (Fin 2) (KPTameCompact.O F v)) = !![1, t; 0, 1]) :
    kStar F ζ hζ v hv g =
      KPLocalCover.sectionMap F ζ hζ (Sum.inr v)
        (KPTameCompact.inclusion F v g) := by
  apply kStar_upper_triangular F ζ hζ v hv
  simp [KPTameCompact.c, hg]

end
end DedekindZetaZeroFree.KPGoodCompactSplitting

section

open scoped NumberField ValuativeRel Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGoodCompactSplitting

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (v : HeightOneSpectrum (𝓞 F))
variable (hv : ringChar (KPTameCompact.O F v ⧸ KPTameCompact.p F v) ≠ 3)

include hv

theorem projection_kStar (g : KPTameCompact.K0 F v) :
    KPLocalCover.projection F ζ hζ (Sum.inr v)
      (kStar F ζ hζ v hv g) = KPTameCompact.inclusion F v g := rfl

end
end DedekindZetaZeroFree.KPGoodCompactSplitting

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.PGL.LocalCover
section








open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPPGLLocalCover

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (v : KPHilbert.Place F)

def scalarSubgroup : Subgroup (KPLocalCover.LocalGL2 F v) :=
  (KPScalarSplitCentral.scalarMatrix F v).range

theorem scalarSubgroup_le_center :
    scalarSubgroup F v ≤ Subgroup.center (KPLocalCover.LocalGL2 F v) := by
    rintro x ⟨z, rfl⟩
    exact Subgroup.mem_center_iff.mpr (fun g =>
      (Matrix.GeneralLinearGroup.scalar_commute z g).symm)

instance scalarSubgroup_normal : (scalarSubgroup F v).Normal :=
  Subgroup.normal_of_le_center (scalarSubgroup_le_center F v)

abbrev LocalPGL2 := KPLocalCover.LocalGL2 F v ⧸ scalarSubgroup F v

def splitScalarSubgroup : Subgroup (KPLocalCover.CubicGL2Raw F ζ hζ v) :=
  (KPScalarSplitCentral.scalarHom F ζ hζ v).range

instance splitScalarSubgroup_normal : (splitScalarSubgroup F ζ hζ v).Normal :=
  Subgroup.normal_of_le_center (KPScalarSplitCentral.scalarHom_range_le_center F ζ hζ v)

abbrev CubicPGL2 := KPLocalCover.CubicGL2Raw F ζ hζ v ⧸ splitScalarSubgroup F ζ hζ v

def baseQuotient : KPLocalCover.LocalGL2 F v →* LocalPGL2 F v :=
  QuotientGroup.mk' (scalarSubgroup F v)

def coverQuotient : KPLocalCover.CubicGL2Raw F ζ hζ v →* CubicPGL2 F ζ hζ v :=
  QuotientGroup.mk' (splitScalarSubgroup F ζ hζ v)

theorem splitScalarSubgroup_le_ker :
    splitScalarSubgroup F ζ hζ v ≤
      ((baseQuotient F v).comp (KPLocalCover.projection F ζ hζ v)).ker := by
    rintro x ⟨z, rfl⟩
    change baseQuotient F v
      (KPLocalCover.projection F ζ hζ v (KPScalarSplitCentral.scalarHom F ζ hζ v z)) = 1
    rw [KPScalarSplitCentral.projection_scalarHom]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨z, rfl⟩

def projection : CubicPGL2 F ζ hζ v →* LocalPGL2 F v :=
  QuotientGroup.lift (splitScalarSubgroup F ζ hζ v)
    ((baseQuotient F v).comp (KPLocalCover.projection F ζ hζ v))
    (splitScalarSubgroup_le_ker F ζ hζ v)

def centralInjection : rootsOfUnity 3 F →* CubicPGL2 F ζ hζ v :=
  (coverQuotient F ζ hζ v).comp (KPLocalCover.centralInjection F ζ hζ v)

@[simp] theorem projection_coverQuotient (g : KPLocalCover.CubicGL2Raw F ζ hζ v) :
    projection F ζ hζ v (coverQuotient F ζ hζ v g) =
      baseQuotient F v (KPLocalCover.projection F ζ hζ v g) := by
  rfl

theorem splitScalar_inf_kernel :
    splitScalarSubgroup F ζ hζ v ⊓ (KPLocalCover.projection F ζ hζ v).ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨z, hz⟩ := hx.1
    have he : KPScalarSplitCentral.scalarMatrix F v z = 1 := by
      rw [← KPScalarSplitCentral.projection_scalarHom F ζ hζ v z, hz]
      exact hx.2
    have hz1 : z = 1 := by
      apply_fun (fun g : KPLocalCover.LocalGL2 F v => (g : Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F v)) 0 0) at he
      simpa [KPScalarSplitCentral.scalarMatrix, Matrix.GeneralLinearGroup.coe_scalar] using he
    rw [← hz, hz1, map_one]
    exact Subgroup.one_mem _

theorem centralInjection_injective : Function.Injective (centralInjection F ζ hζ v) := by
  apply (injective_iff_map_eq_one (centralInjection F ζ hζ v)).mpr
  intro e he
  have hs : KPLocalCover.centralInjection F ζ hζ v e ∈ splitScalarSubgroup F ζ hζ v :=
    (QuotientGroup.eq_one_iff _).mp he
  have hk : KPLocalCover.centralInjection F ζ hζ v e ∈
      (KPLocalCover.projection F ζ hζ v).ker := by rfl
  have h1 : KPLocalCover.centralInjection F ζ hζ v e = 1 := by
    have hmem : KPLocalCover.centralInjection F ζ hζ v e ∈
        splitScalarSubgroup F ζ hζ v ⊓ (KPLocalCover.projection F ζ hζ v).ker := ⟨hs, hk⟩
    rw [splitScalar_inf_kernel] at hmem
    exact hmem
  exact (map_eq_one_iff _ (KPLocalCover.centralInjection_injective F ζ hζ v)).mp h1

theorem projection_surjective : Function.Surjective (projection F ζ hζ v) := by
    intro x
    induction x using QuotientGroup.induction_on with | _ g =>
      obtain ⟨h, rfl⟩ := KPLocalCover.projection_surjective F ζ hζ v g
      exact ⟨coverQuotient F ζ hζ v h, projection_coverQuotient F ζ hζ v h⟩

theorem range_centralInjection_eq_ker_projection :
    (centralInjection F ζ hζ v).range = (projection F ζ hζ v).ker := by
  ext x
  induction x using QuotientGroup.induction_on with | _ g =>
    constructor
    · rintro ⟨e, he⟩
      rw [← he]
      change baseQuotient F v (KPLocalCover.projection F ζ hζ v
        (KPLocalCover.centralInjection F ζ hζ v e)) = 1
      exact map_one _
    · intro hx
      change baseQuotient F v (KPLocalCover.projection F ζ hζ v g) = 1 at hx
      obtain ⟨z, hz⟩ := (QuotientGroup.eq_one_iff _).mp hx
      have he : KPScalarSplitCentral.scalarHom F ζ hζ v z *
          KPLocalCover.centralInjection F ζ hζ v g.epsilon = g := by
        cases g with | mk a e =>
          change KPScalarSplitCentral.scalarMatrix F v z = a at hz
          change KPLocalCover.CubicGL2Raw.mk _ _ = KPLocalCover.CubicGL2Raw.mk _ _
          simp [KPScalarSplitCentral.scalarHom, KPScalarSplitCentral.scalarLift,
            KPLocalCover.sectionMap, hz]
      refine ⟨g.epsilon, ?_⟩
      change coverQuotient F ζ hζ v (KPLocalCover.centralInjection F ζ hζ v g.epsilon) = _
      calc
        coverQuotient F ζ hζ v (KPLocalCover.centralInjection F ζ hζ v g.epsilon) =
            1 * coverQuotient F ζ hζ v (KPLocalCover.centralInjection F ζ hζ v g.epsilon) :=
          (one_mul _).symm
        _ = coverQuotient F ζ hζ v (KPScalarSplitCentral.scalarHom F ζ hζ v z) *
            coverQuotient F ζ hζ v (KPLocalCover.centralInjection F ζ hζ v g.epsilon) := by
          have hs : coverQuotient F ζ hζ v (KPScalarSplitCentral.scalarHom F ζ hζ v z) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr ⟨z, rfl⟩
          rw [hs]
        _ = coverQuotient F ζ hζ v g := by rw [← map_mul, he]

theorem centralInjection_range_le_center :
    (centralInjection F ζ hζ v).range ≤ Subgroup.center (CubicPGL2 F ζ hζ v) := by
    rintro x ⟨e, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro y
    induction y using QuotientGroup.induction_on with | _ g =>
      exact congrArg (coverQuotient F ζ hζ v)
        ((Subgroup.mem_center_iff.mp
          (KPLocalCover.centralInjection_range_le_center F ζ hζ v
            ⟨e, rfl⟩)) g)

def finiteTopology (w : HeightOneSpectrum (𝓞 F)) (m : ℕ) :
    TopologicalSpace (CubicPGL2 F ζ hζ (Sum.inr w)) :=
  letI := KPLocalChartTopology.translatedTopology F ζ hζ w m
  inferInstance

def complexTopology (w : InfinitePlace F) :
    TopologicalSpace (CubicPGL2 F ζ hζ (Sum.inl w)) :=
  letI := KPLocalChartTopology.complexTopology F ζ hζ w
  inferInstance

theorem finiteTopology_independent (w : HeightOneSpectrum (𝓞 F)) (m n : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (hn : KPLocalChartTopology.MatrixChartDepth F w n) :
    finiteTopology F ζ hζ w m = finiteTopology F ζ hζ w n := by
    unfold finiteTopology
    rw [KPLocalChartTopology.translatedTopology_independent F ζ hζ w m n hm hn]

 def kernelEquiv : rootsOfUnity 3 F ≃ (projection F ζ hζ v).ker :=
  Equiv.ofBijective
    (fun ε => ⟨centralInjection F ζ hζ v ε, by
      rw [← range_centralInjection_eq_ker_projection]
      exact ⟨ε, rfl⟩⟩)
    ⟨fun _ _ h => centralInjection_injective F ζ hζ v (congrArg Subtype.val h), by
      intro x
      have hx := x.property
      have hx : x.val ∈ (centralInjection F ζ hζ v).range := by
        simpa only [range_centralInjection_eq_ker_projection] using hx
      obtain ⟨ε, hε⟩ := hx
      exact ⟨ε, Subtype.ext hε⟩⟩

private theorem kernel_finite : Finite (projection F ζ hζ v).ker :=
  Finite.of_equiv (rootsOfUnity 3 F) (kernelEquiv F ζ hζ v)

private theorem fiber_card (g : LocalPGL2 F v) :
    Nat.card {x : CubicPGL2 F ζ hζ v | projection F ζ hζ v x = g} = 3 := by
  obtain ⟨a, ha⟩ := projection_surjective F ζ hζ v g
  let e : (projection F ζ hζ v).ker ≃
      {x : CubicPGL2 F ζ hζ v | projection F ζ hζ v x = g} := {
    toFun x := ⟨x.val * a, by
      change projection F ζ hζ v (x.val * a) = g
      rw [map_mul, show projection F ζ hζ v x.val = 1 from x.property, one_mul, ha]⟩
    invFun x := ⟨x.val * a⁻¹, by
      change projection F ζ hζ v (x.val * a⁻¹) = 1
      rw [map_mul, map_inv, show projection F ζ hζ v x.val = g from x.property, ha,
        mul_inv_cancel]⟩
    left_inv x := Subtype.ext (by simp)
    right_inv x := Subtype.ext (by simp)
  }
  exact (Nat.card_congr e.symm).trans ((Nat.card_congr (kernelEquiv F ζ hζ v).symm).trans
    (KPHilbert.primitive_three F ζ hζ).card_rootsOfUnity)

private theorem quotient_cover
    [IsTopologicalGroup (KPLocalCover.LocalGL2 F v)]
    [TopologicalSpace (KPLocalCover.CubicGL2Raw F ζ hζ v)]
    [T2Space (KPLocalCover.CubicGL2Raw F ζ hζ v)]
    [LocallyCompactSpace (KPLocalCover.CubicGL2Raw F ζ hζ v)]
    [IsTopologicalGroup (KPLocalCover.CubicGL2Raw F ζ hζ v)]
    (hs : IsClosed (Set.range (KPScalarSplitCentral.scalarHom F ζ hζ v)))
    (hp : IsLocalHomeomorph (KPLocalCover.projection F ζ hζ v)) :
    T2Space (CubicPGL2 F ζ hζ v) ∧
      LocallyCompactSpace (CubicPGL2 F ζ hζ v) ∧
      IsTopologicalGroup (CubicPGL2 F ζ hζ v) ∧
      IsLocalHomeomorph (projection F ζ hζ v) ∧
      ∀ g : LocalPGL2 F v,
        Nat.card {x : CubicPGL2 F ζ hζ v | projection F ζ hζ v x = g} = 3 := by
  letI : IsClosed (splitScalarSubgroup F ζ hζ v :
      Set (KPLocalCover.CubicGL2Raw F ζ hζ v)) := hs
  haveI : T2Space (CubicPGL2 F ζ hζ v) := inferInstance
  haveI : Finite (projection F ζ hζ v).ker := kernel_finite F ζ hζ v
  haveI : DiscreteTopology (projection F ζ hζ v).ker := inferInstance
  have hc : Continuous (projection F ζ hζ v) :=
    (QuotientGroup.isQuotientMap_mk (splitScalarSubgroup F ζ hζ v)).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp hp.continuous)
  have ho : IsOpenMap (projection F ζ hζ v) :=
    IsOpenMap.of_comp QuotientGroup.continuous_mk
      (QuotientGroup.mk'_surjective (splitScalarSubgroup F ζ hζ v))
      (QuotientGroup.isOpenMap_coe.comp hp.isOpenMap)
  have hq := ho.isQuotientMap hc (projection_surjective F ζ hζ v)
  exact ⟨inferInstance, inferInstance, inferInstance,
    (hq.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
      (SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance)).isLocalHomeomorph,
    fiber_card F ζ hζ v⟩

theorem finite_topological_cover (w : HeightOneSpectrum (𝓞 F)) (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F w m) :
    letI := finiteTopology F ζ hζ w m
    T2Space (CubicPGL2 F ζ hζ (Sum.inr w)) ∧
      LocallyCompactSpace (CubicPGL2 F ζ hζ (Sum.inr w)) ∧
      IsTopologicalGroup (CubicPGL2 F ζ hζ (Sum.inr w)) ∧
      IsLocalHomeomorph (projection F ζ hζ (Sum.inr w)) ∧
      ∀ g : LocalPGL2 F (Sum.inr w),
        Nat.card {x : CubicPGL2 F ζ hζ (Sum.inr w) | projection F ζ hζ (Sum.inr w) x = g} = 3 := by
  letI := KPLocalChartTopology.translatedTopology F ζ hζ w m
  obtain ⟨ht, hl, hg⟩ := KPLocalChartTopology.finite_topological_group F ζ hζ w m hm
  letI := ht
  letI := hl
  letI := hg
  exact quotient_cover F ζ hζ (Sum.inr w)
    (KPScalarSplitCentral.finite_continuous_closed F ζ hζ w m hm).2
    (KPLocalChartTopology.finite_projection F ζ hζ w m hm).1

theorem complex_topological_cover (w : InfinitePlace F) :
    letI := complexTopology F ζ hζ w
    T2Space (CubicPGL2 F ζ hζ (Sum.inl w)) ∧
      LocallyCompactSpace (CubicPGL2 F ζ hζ (Sum.inl w)) ∧
      IsTopologicalGroup (CubicPGL2 F ζ hζ (Sum.inl w)) ∧
      IsLocalHomeomorph (projection F ζ hζ (Sum.inl w)) ∧
      ∀ g : LocalPGL2 F (Sum.inl w),
        Nat.card {x : CubicPGL2 F ζ hζ (Sum.inl w) | projection F ζ hζ (Sum.inl w) x = g} = 3 := by
  letI := KPLocalChartTopology.complexTopology F ζ hζ w
  obtain ⟨ht, hl, hg, hp, _⟩ := KPLocalChartTopology.complex_topological_cover F ζ hζ w
  letI := ht
  letI := hl
  letI := hg
  exact quotient_cover F ζ hζ (Sum.inl w)
    (KPScalarSplitCentral.complex_continuous_closed F ζ hζ w).2 hp

theorem finite_discrete_kernel (w : HeightOneSpectrum (𝓞 F)) (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F w m) :
    letI := finiteTopology F ζ hζ w m
    letI : Group (LocalPGL2 F (Sum.inr w)) :=
      @QuotientGroup.Quotient.group _ _ (scalarSubgroup F (Sum.inr w))
        (scalarSubgroup_normal F (Sum.inr w))
    letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
    DiscreteTopology (projection F ζ hζ (Sum.inr w)).ker ∧
      ∃ e : rootsOfUnity 3 F ≃ₜ (projection F ζ hζ (Sum.inr w)).ker,
        ∀ ε, (e ε).val = centralInjection F ζ hζ (Sum.inr w) ε := by
  letI := finiteTopology F ζ hζ w m
  letI : Group (LocalPGL2 F (Sum.inr w)) :=
    @QuotientGroup.Quotient.group _ _ (scalarSubgroup F (Sum.inr w))
      (scalarSubgroup_normal F (Sum.inr w))
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  letI : DiscreteTopology (rootsOfUnity 3 F) := ⟨rfl⟩
  letI := (finite_topological_cover F ζ hζ w m hm).1
  letI := kernel_finite F ζ hζ (Sum.inr w)
  haveI : DiscreteTopology (projection F ζ hζ (Sum.inr w)).ker := inferInstance
  exact ⟨inferInstance,
    ⟨{ kernelEquiv F ζ hζ (Sum.inr w) with
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }, fun _ => rfl⟩⟩

def N (t : KPHilbert.Completion F v) : CubicPGL2 F ζ hζ v :=
  coverQuotient F ζ hζ v (KPStandardLocalRootLifts.N F ζ hζ v t)

def LowerN (t : KPHilbert.Completion F v) : CubicPGL2 F ζ hζ v :=
  coverQuotient F ζ hζ v (KPStandardLocalRootLifts.LowerN F ζ hζ v t)

def A (y : (KPHilbert.Completion F v)ˣ) : CubicPGL2 F ζ hζ v :=
  coverQuotient F ζ hζ v (KPStandardLocalRootLifts.A F ζ hζ v y)

def W : CubicPGL2 F ζ hζ v :=
  coverQuotient F ζ hζ v (KPStandardLocalRootLifts.W F ζ hζ v)

def signedW : CubicPGL2 F ζ hζ v :=
  coverQuotient F ζ hζ v (KPStandardLocalRootLifts.signedW F ζ hζ v)

theorem N_add (t u : KPHilbert.Completion F v) :
    N F ζ hζ v (t + u) = N F ζ hζ v t * N F ζ hζ v u := by
    change coverQuotient F ζ hζ v (KPStandardLocalRootLifts.N F ζ hζ v (t + u)) = _
    rw [KPStandardLocalRootLifts.N_add, map_mul]
    rfl

theorem LowerN_add (t u : KPHilbert.Completion F v) :
    LowerN F ζ hζ v (t + u) = LowerN F ζ hζ v t * LowerN F ζ hζ v u := by
    change coverQuotient F ζ hζ v (KPStandardLocalRootLifts.LowerN F ζ hζ v (t + u)) = _
    rw [KPStandardLocalRootLifts.LowerN_add, map_mul]
    rfl

theorem A_mul (x y : (KPHilbert.Completion F v)ˣ) :
    A F ζ hζ v x * A F ζ hζ v y =
      centralInjection F ζ hζ v (KPHilbert.B3 F ζ hζ v x y ^ 2) * A F ζ hζ v (x * y) := by
    change coverQuotient F ζ hζ v (KPStandardLocalRootLifts.A F ζ hζ v x) *
      coverQuotient F ζ hζ v (KPStandardLocalRootLifts.A F ζ hζ v y) = _
    rw [← map_mul, KPStandardLocalRootLifts.A_mul, map_mul]
    rfl

theorem W_sq : W F ζ hζ v ^ 2 = 1 := by
    change (coverQuotient F ζ hζ v (KPStandardLocalRootLifts.W F ζ hζ v)) ^ 2 = 1
    rw [← map_pow, KPStandardLocalRootLifts.W_sq, map_one]

theorem signedW_sq : signedW F ζ hζ v ^ 2 = 1 := by
    change (coverQuotient F ζ hζ v (KPStandardLocalRootLifts.signedW F ζ hζ v)) ^ 2 = 1
    rw [← map_pow, KPStandardLocalRootLifts.signedW_sq]
    have h : KubotaRankTwo.d (KPHilbert.Completion F v) (-1) (-1) =
        KPScalarSplitCentral.scalarMatrix F v (-1) := by
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [KubotaRankTwo.d, KPScalarSplitCentral.scalarMatrix,
        Matrix.GeneralLinearGroup.coe_scalar, Matrix.GeneralLinearGroup.mkOfDetNeZero]
    rw [h]
    change coverQuotient F ζ hζ v (KPScalarSplitCentral.scalarHom F ζ hζ v (-1)) = 1
    exact (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩

theorem finite_lifts_continuous (w : HeightOneSpectrum (𝓞 F)) (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F w m) :
    letI := finiteTopology F ζ hζ w m
    Continuous (N F ζ hζ (Sum.inr w)) ∧ Continuous (LowerN F ζ hζ (Sum.inr w)) ∧
      Continuous (A F ζ hζ (Sum.inr w)) := by
  letI := KPLocalChartTopology.translatedTopology F ζ hζ w m
  have hq : Continuous (coverQuotient F ζ hζ (Sum.inr w)) := QuotientGroup.continuous_mk
  exact ⟨hq.comp (KPStandardLocalRootLifts.finite_N_continuous F ζ hζ w m hm),
    hq.comp (KPStandardLocalRootLifts.finite_LowerN_continuous F ζ hζ w m hm),
    hq.comp (KPStandardLocalRootLifts.finite_A_continuous F ζ hζ w m hm)⟩

def compactScalarSubgroup (w : HeightOneSpectrum (𝓞 F)) : Subgroup (KPTameCompact.K0 F w) :=
  (Matrix.GeneralLinearGroup.scalar (Fin 2) : (KPTameCompact.O F w)ˣ →*
    KPTameCompact.K0 F w).range

theorem compactScalarSubgroup_normal (w : HeightOneSpectrum (𝓞 F)) :
    (compactScalarSubgroup F w).Normal := by
    apply Subgroup.normal_of_le_center
    rintro x ⟨u, rfl⟩
    exact Subgroup.mem_center_iff.mpr (fun g =>
      (Matrix.GeneralLinearGroup.scalar_commute u g).symm)

attribute [instance] compactScalarSubgroup_normal

abbrev CompactPGL2 (w : HeightOneSpectrum (𝓞 F)) :=
  KPTameCompact.K0 F w ⧸ compactScalarSubgroup F w

theorem compactScalarSubgroup_le_ker (w : HeightOneSpectrum (𝓞 F))
    (hw : ringChar (KPTameCompact.O F w ⧸ KPTameCompact.p F w) ≠ 3) :
    compactScalarSubgroup F w ≤
      ((coverQuotient F ζ hζ (Sum.inr w)).comp
        (KPGoodCompactSplitting.kStar F ζ hζ w hw)).ker := by
    rintro x ⟨u, rfl⟩
    change coverQuotient F ζ hζ (Sum.inr w)
      (KPGoodCompactSplitting.kStar F ζ hζ w hw
        (Matrix.GeneralLinearGroup.scalar (Fin 2) u)) = 1
    change coverQuotient F ζ hζ (Sum.inr w) (KPLocalCover.CubicGL2Raw.mk _ _) = 1
    rw [← KPScalarSplitCentral.good_compact_unit_scalar F ζ hζ w hw u]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩

def compactSplitting (w : HeightOneSpectrum (𝓞 F))
    (hw : ringChar (KPTameCompact.O F w ⧸ KPTameCompact.p F w) ≠ 3) :
    CompactPGL2 F w →* CubicPGL2 F ζ hζ (Sum.inr w) :=
  QuotientGroup.lift (compactScalarSubgroup F w)
    ((coverQuotient F ζ hζ (Sum.inr w)).comp (KPGoodCompactSplitting.kStar F ζ hζ w hw))
    (compactScalarSubgroup_le_ker F ζ hζ w hw)

@[simp] theorem compactSplitting_mk (w : HeightOneSpectrum (𝓞 F))
    (hw : ringChar (KPTameCompact.O F w ⧸ KPTameCompact.p F w) ≠ 3)
    (g : KPTameCompact.K0 F w) :
    compactSplitting F ζ hζ w hw (QuotientGroup.mk g) =
      coverQuotient F ζ hζ (Sum.inr w) (KPGoodCompactSplitting.kStar F ζ hζ w hw g) := by
  rfl

theorem compactSplitting_topology (w : HeightOneSpectrum (𝓞 F))
    (hw : ringChar (KPTameCompact.O F w ⧸ KPTameCompact.p F w) ≠ 3)
    (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F w m) :
    letI := finiteTopology F ζ hζ w m
    Continuous (compactSplitting F ζ hζ w hw) ∧
      IsCompact (Set.range (compactSplitting F ζ hζ w hw)) ∧
      IsOpen (Set.range (compactSplitting F ζ hζ w hw)) := by
  letI := KPLocalChartTopology.translatedTopology F ζ hζ w m
  letI := (KPLocalChartTopology.finite_topological_group F ζ hζ w m hm).2.2
  have hq : Continuous (coverQuotient F ζ hζ (Sum.inr w)) := QuotientGroup.continuous_mk
  have hr : Set.range (compactSplitting F ζ hζ w hw) =
      coverQuotient F ζ hζ (Sum.inr w) '' Set.range (KPGoodCompactSplitting.kStar F ζ hζ w hw) := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      induction g using QuotientGroup.induction_on with | _ g =>
        exact ⟨_, ⟨g, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · apply (QuotientGroup.isQuotientMap_mk (compactScalarSubgroup F w)).continuous_iff.mpr
    exact hq.comp (KPGoodCompactSplitting.kStar_continuous F ζ hζ w hw m hm)
  · rw [hr]
    exact (KPGoodCompactSplitting.kStar_compact_image F ζ hζ w hw m hm).image hq
  · rw [hr]
    exact QuotientGroup.isOpenMap_coe _
      (KPGoodCompactSplitting.kStar_open_image F ζ hζ w hw m hm)

end
end DedekindZetaZeroFree.KPPGLLocalCover

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.AdelicCover.RestrictedCentralTuples
section






open scoped NumberField Classical BigOperators
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def depth (q : HeightOneSpectrum (𝓞 F)) : ℕ :=
  (KPLocalChartTopology.deep_chart_topology F ζ hζ q).choose

theorem depth_admissible (q : HeightOneSpectrum (𝓞 F)) :
    KPLocalChartTopology.MatrixChartDepth F q (depth F ζ hζ q) :=
  (KPLocalChartTopology.deep_chart_topology F ζ hζ q).choose_spec.1

def localTopology (v : KPHilbert.Place F) :
    TopologicalSpace (KPLocalCover.CubicGL2Raw F ζ hζ v) :=
  match v with
  | Sum.inl w => KPLocalChartTopology.complexTopology F ζ hζ w
  | Sum.inr q => KPLocalChartTopology.translatedTopology F ζ hζ q (depth F ζ hζ q)

attribute [local instance] localTopology

def Bad (q : HeightOneSpectrum (𝓞 F)) : Prop :=
  ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) = 2 ∨
    ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) = 3

lemma char_mem (q : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (hn : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) = n) :
    (n : 𝓞 F) ∈ q.asIdeal := by
  letI : ValuativeRel (KPTameCompact.K F q) :=
    ClassFieldTheory.finitePlaceCompletionValuativeRel F q
  let ν : Valuation (KPTameCompact.K F q) (WithZero (Multiplicative ℤ)) := Valued.v
  letI : ν.Compatible := Valuation.Compatible.ofValuation ν
  have hz : (n : KPTameCompact.O F q ⧸ KPTameCompact.p F q) = 0 := by
    rw [← hn]
    exact CharP.cast_eq_zero _ (ringChar _)
  have hp : (n : KPTameCompact.O F q) ∈ KPTameCompact.p F q := by
    exact (Ideal.Quotient.eq_zero_iff_mem).mp (by simpa using hz)
  have hnu : ¬ IsUnit (n : KPTameCompact.O F q) := by
    exact (IsLocalRing.mem_maximalIdeal _).mp hp
  have hlt := Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp hnu
  have ht : ν (n : KPTameCompact.K F q) < 1 := by
    rw [← Valuation.vlt_one_iff, Valuation.vlt_one_iff (ValuativeRel.valuation _)]
    exact hlt
  have he : ν (n : KPTameCompact.K F q) = q.valuation F (algebraMap (𝓞 F) F (n : 𝓞 F)) := by
    simpa only [map_natCast] using q.valuedAdicCompletion_eq_valuation (K := F) (n : 𝓞 F)
  rw [he, q.valuation_lt_one_iff_mem] at ht
  exact ht

theorem bad_finite : {q : HeightOneSpectrum (𝓞 F) | Bad F q}.Finite := by
  have hfin : {q : HeightOneSpectrum (𝓞 F) | q.asIdeal ∣ Ideal.span {(6 : 𝓞 F)}}.Finite :=
    Ideal.finite_factors (by
      simpa only [Submodule.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot] using
        (show (6 : 𝓞 F) ≠ 0 by norm_num))
  apply hfin.subset
  intro q hq
  change q.asIdeal ∣ Ideal.span {(6 : 𝓞 F)}
  rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
  rcases hq with h2 | h3
  · have h := char_mem F q 2 h2
    convert q.asIdeal.mul_mem_left 3 h using 1 <;> norm_num
  · have h := char_mem F q 3 h3
    convert q.asIdeal.mul_mem_left 2 h using 1 <;> norm_num

theorem deepLift_mul (q : HeightOneSpectrum (𝓞 F))
    (g h : KPLocalCube.Gamma F q (depth F ζ hζ q)) :
    KPLocalCover.sectionMap F ζ hζ (Sum.inr q) (g * h).val =
      KPLocalCover.sectionMap F ζ hζ (Sum.inr q) g.val *
        KPLocalCover.sectionMap F ζ hζ (Sum.inr q) h.val := by
  obtain ⟨s, hs, _, _⟩ := KPDeepRawSplitting.raw_section_splitting F ζ hζ q
    (depth F ζ hζ q) (fun g hg h hh =>
      KPDeepRawSplitting.sigmaTwo_eq_one_on_Gamma F ζ hζ q (depth F ζ hζ q)
        (depth_admissible F ζ hζ q).2 g h hg hh)
  rw [← hs, ← hs, ← hs]
  exact s.map_mul g h

def deepLift (q : HeightOneSpectrum (𝓞 F)) :
    KPLocalCube.Gamma F q (depth F ζ hζ q) →*
      KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q) where
  toFun g := KPLocalCover.sectionMap F ζ hζ (Sum.inr q) g.val
  map_one' := rfl
  map_mul' := deepLift_mul F ζ hζ q

def finiteCompact (q : HeightOneSpectrum (𝓞 F)) :
    Subgroup (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) :=
  if h : Bad F q then (deepLift F ζ hζ q).range
  else (KPGoodCompactSplitting.kStar F ζ hζ q
    (fun h3 => h (Or.inr h3))).range

def compact (v : KPHilbert.Place F) : Subgroup (KPLocalCover.CubicGL2Raw F ζ hζ v) :=
  match v with
  | Sum.inl _ => ⊤
  | Sum.inr q => finiteCompact F ζ hζ q

abbrev RestrictedCover := RestrictedProduct
  (fun v : KPHilbert.Place F => KPLocalCover.CubicGL2Raw F ζ hζ v)
  (fun v => (compact F ζ hζ v : Set _)) Filter.cofinite

instance restrictedTopology : TopologicalSpace (RestrictedCover F ζ hζ) :=
  inferInstanceAs (TopologicalSpace (RestrictedProduct
    (fun v : KPHilbert.Place F => KPLocalCover.CubicGL2Raw F ζ hζ v)
    (fun v => (compact F ζ hζ v : Set _)) Filter.cofinite))

def localToRestricted (v : KPHilbert.Place F) :
    KPLocalCover.CubicGL2Raw F ζ hζ v →* RestrictedCover F ζ hζ :=
  RestrictedProduct.mulSingleMonoidHom (compact F ζ hζ) v

abbrev CentralTuples := RestrictedProduct
  (fun _ : KPHilbert.Place F => rootsOfUnity 3 F)
  (fun _ => ((⊥ : Subgroup (rootsOfUnity 3 F)) : Set _)) Filter.cofinite

theorem centralTuples_finiteSupport (ε : CentralTuples F) :
    Function.HasFiniteMulSupport (fun v => ε v) := by
  have h : ∀ᶠ v in Filter.cofinite, ε v = 1 :=
    ε.eventually.mono (fun _ hv => hv)
  simpa only [Filter.eventually_cofinite, Function.HasFiniteMulSupport,
    Function.mulSupport] using h

def centralProduct : CentralTuples F →* rootsOfUnity 3 F where
  toFun ε := ∏ᶠ v, ε v
  map_one' := by simp
  map_mul' ε δ := finprod_mul_distrib
    (centralTuples_finiteSupport F ε) (centralTuples_finiteSupport F δ)

def centralTupleMap : CentralTuples F →* RestrictedCover F ζ hζ :=
  RestrictedProduct.mapAlongMonoidHom _ _ id Filter.tendsto_id
    (fun v => KPLocalCover.centralInjection F ζ hζ v)
    (Filter.Eventually.of_forall (fun v => by
      intro ε hε
      have : ε = 1 := hε
      simpa [this] using (compact F ζ hζ v).one_mem))

theorem finiteCompact_compact_open (q : HeightOneSpectrum (𝓞 F)) :
    IsCompact (finiteCompact F ζ hζ q : Set (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))) ∧
      IsOpen (finiteCompact F ζ hζ q : Set (KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))) := by
  let m := depth F ζ hζ q
  have hm := depth_admissible F ζ hζ q
  change @IsCompact _ (KPLocalChartTopology.translatedTopology F ζ hζ q m) _ ∧
    @IsOpen _ (KPLocalChartTopology.translatedTopology F ζ hζ q m) _
  letI := KPLocalChartTopology.translatedTopology F ζ hζ q m
  unfold finiteCompact
  split_ifs with hb
  · have he : (deepLift F ζ hζ q : KPLocalCube.Gamma F q m → _ ) =
        KPLocalChartTopology.translatedChart F ζ hζ q m 1 := by
      funext g
      exact (one_mul _).symm
    rw [MonoidHom.coe_range, he]
    letI : CompactSpace (KPLocalCube.Gamma F q m) :=
      isCompact_iff_compactSpace.mp (KPLocalCube.Gamma_compact_open F q m hm.1).1
    have ho := KPLocalChartTopology.translatedChart_isOpenEmbedding F ζ hζ q m hm 1
    exact ⟨isCompact_range ho.continuous, ho.isOpen_range⟩
  · rw [MonoidHom.coe_range]
    exact ⟨KPGoodCompactSplitting.kStar_compact_image F ζ hζ q _ m hm,
      KPGoodCompactSplitting.kStar_open_image F ζ hζ q _ m hm⟩

theorem compact_open (v : KPHilbert.Place F) :
    IsOpen (compact F ζ hζ v : Set (KPLocalCover.CubicGL2Raw F ζ hζ v)) := by
  cases v with
  | inl w => exact isOpen_univ
  | inr q => exact (finiteCompact_compact_open F ζ hζ q).2

theorem compact_inf_kernel (v : KPHilbert.Place F) :
    v ∈ Set.range Sum.inr →
      compact F ζ hζ v ⊓ (KPLocalCover.projection F ζ hζ v).ker = ⊥ := by
  rintro ⟨q, rfl⟩
  apply le_antisymm _ bot_le
  intro x hx
  change x = 1
  have hc : x ∈ finiteCompact F ζ hζ q := hx.1
  have hk : KPLocalCover.projection F ζ hζ (Sum.inr q) x = 1 := hx.2
  unfold finiteCompact at hc
  split_ifs at hc with hb
  · obtain ⟨g, rfl⟩ := hc
    have hg : g = 1 := Subtype.ext hk
    rw [hg, map_one]
  · obtain ⟨g, rfl⟩ := hc
    have hg : g = 1 := KPTameCompact.inclusion_injective F q (by
      rw [map_one]
      exact hk)
    rw [hg, map_one]

end
end DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.BruhatLiftsAndScalarQuotients
section






namespace DedekindZetaZeroFree.KPCorrectedBruhatLifts

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (v : KPHilbert.Place F)

 abbrev K := KPHilbert.Completion F v

 abbrev B := KPHilbert.B3 F ζ hζ v
private theorem B_one_left (a : (K F v)ˣ) : B F ζ hζ v 1 a = 1 :=
  KubotaDefectSymbolAlgebra.one_left _ _ _ (KPHilbert.B3_laws F ζ hζ v).1 a
private theorem B_one_right (a : (K F v)ˣ) : B F ζ hζ v a 1 = 1 :=
  KubotaDefectSymbolAlgebra.one_right _ _ _ (KPHilbert.B3_laws F ζ hζ v).2.1 a
private theorem sigma_n_left (x : K F v) (g : KPLocalCover.LocalGL2 F v) :
 KPLocalCover.sigmaTwo F ζ hζ v (KubotaRankTwo.n (K F v) x) g = 1 := by
 simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, B_one_right, B_one_left]
private theorem sigma_n_right (x : K F v) (g : KPLocalCover.LocalGL2 F v) :
 KPLocalCover.sigmaTwo F ζ hζ v g (KubotaRankTwo.n (K F v) x) = 1 := by
 simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, B_one_right, B_one_left]

 abbrev L := KPHilbert.Completion F v
 abbrev symb := KPHilbert.B3 F ζ hζ v
private theorem symb_cub (a b : (L F v)ˣ) : symb F ζ hζ v a b ^ 3 = 1 := by
 apply Subtype.ext
 exact (KPHilbert.B3 F ζ hζ v a b).property
private theorem symb_negL (a : (L F v)ˣ) : symb F ζ hζ v (-1) a = 1 :=
 KubotaDefectSymbolAlgebra.neg_one_left _ _ _ (KPHilbert.B3_laws F ζ hζ v).1 (symb_cub F ζ hζ v) a
private theorem symb_negR (a : (L F v)ˣ) : symb F ζ hζ v a (-1) = 1 :=
 KubotaDefectSymbolAlgebra.neg_one_right _ _ _ (KPHilbert.B3_laws F ζ hζ v).2.1 (symb_cub F ζ hζ v) a
private theorem X_scalar (z : (L F v)ˣ) :
 KubotaRankTwo.X (L F v) (KPScalarSplitCentral.scalarMatrix F v z) = z := by
 apply Units.ext
 simp [KubotaRankTwo.X, KubotaRankTwo.x, KPScalarSplitCentral.scalarMatrix, Matrix.scalar]
private theorem X_swap : KubotaRankTwo.X (L F v) (KPStandardLocalRootLifts.weylSwap (L F v)) = 1 := by
 apply Units.ext
 simp [KubotaRankTwo.X, KubotaRankTwo.x, KPStandardLocalRootLifts.weylSwap]
private theorem det_swap : KubotaRankTwo.det (L F v) (KPStandardLocalRootLifts.weylSwap (L F v)) = -1 := by
 apply Units.ext
 simp [KubotaRankTwo.det, KPStandardLocalRootLifts.weylSwap, Matrix.det_fin_two]

theorem upper_diagonal (x : K F v) (y : (K F v)ˣ) :
    KPStandardLocalRootLifts.N F ζ hζ v x * KPStandardLocalRootLifts.A F ζ hζ v y =
      KPStandardLocalRootLifts.A F ζ hζ v y *
        KPStandardLocalRootLifts.N F ζ hζ v (x / (y : K F v)) := by
 unfold KPStandardLocalRootLifts.N KPStandardLocalRootLifts.A
 change KPLocalCover.CubicGL2Raw.mk _ _ = KPLocalCover.CubicGL2Raw.mk _ _
 congr 1
 · apply Units.ext
   ext i j
   fin_cases i <;> fin_cases j <;> simp [KubotaRankTwo.n, KubotaRankTwo.d, Matrix.mul_apply, Matrix.GeneralLinearGroup.coe_mul, mul_comm, div_mul_cancel₀ _ y.ne_zero, KPLocalCover.sectionMap] <;> field_simp
 · simp only [KPLocalCover.sectionMap_g, KPLocalCover.sectionMap_epsilon, one_mul, sigma_n_left, sigma_n_right]

theorem weyl_diagonal (y : (K F v)ˣ) :
    KPStandardLocalRootLifts.W F ζ hζ v * KPStandardLocalRootLifts.A F ζ hζ v y =
      KPScalarSplitCentral.scalarHom F ζ hζ v y *
        KPStandardLocalRootLifts.A F ζ hζ v y⁻¹ * KPStandardLocalRootLifts.W F ζ hζ v := by
 let S := KPScalarSplitCentral.scalarMatrix F v y
 let D := KubotaRankTwo.d (L F v) y⁻¹ 1
 let W := KPStandardLocalRootLifts.weylSwap (L F v)
 have hx1 : KubotaRankTwo.X (L F v) (W * KubotaRankTwo.d (L F v) y 1) = y := by
  apply Units.ext
  simp [W, KubotaRankTwo.X, KubotaRankTwo.x, KPStandardLocalRootLifts.weylSwap, Matrix.mul_apply]
 have hx2 : KubotaRankTwo.X (L F v) (S * D) = y := by
  apply Units.ext
  simp [S, D, KubotaRankTwo.X, KubotaRankTwo.x, KPScalarSplitCentral.scalarMatrix, Matrix.scalar, Matrix.mul_apply]
 have hx3 : KubotaRankTwo.X (L F v) (S * D * W) = y := by
  apply Units.ext
  simp [S, D, W, KubotaRankTwo.X, KubotaRankTwo.x, KPScalarSplitCentral.scalarMatrix, Matrix.scalar, KPStandardLocalRootLifts.weylSwap, Matrix.mul_apply]
 obtain ⟨hL, hR, _, _, _, ha⟩ := KPHilbert.B3_laws F ζ hζ v
 have hAlt (a : (L F v)ˣ) := (ha a).1
 have hiL := KubotaDefectSymbolAlgebra.inv_left _ _ _ hL
 have hiR := KubotaDefectSymbolAlgebra.inv_right _ _ _ hR
 change KPLocalCover.sectionMap F ζ hζ v W * KPLocalCover.sectionMap F ζ hζ v (KubotaRankTwo.d (L F v) y 1) =
  KPLocalCover.sectionMap F ζ hζ v S * KPLocalCover.sectionMap F ζ hζ v D * KPLocalCover.sectionMap F ζ hζ v W
 change KPLocalCover.CubicGL2Raw.mk _ _ = KPLocalCover.CubicGL2Raw.mk _ _
 congr 1
 · apply Units.ext
   ext i j
   fin_cases i <;> fin_cases j <;> simp [S, D, W, KPScalarSplitCentral.scalarMatrix, Matrix.scalar, KPStandardLocalRootLifts.weylSwap, KubotaRankTwo.d, Matrix.mul_apply, KPLocalCover.sectionMap, MonoidHom.coe_mk] <;> try field_simp
 · dsimp [KPLocalCover.rawMul, KPLocalCover.sectionMap]
   simp only [one_mul, mul_one]
   change KPLocalCover.sigmaTwo F ζ hζ v (W) (KubotaRankTwo.d (L F v) y 1) =
    KPLocalCover.sigmaTwo F ζ hζ v S D * KPLocalCover.sigmaTwo F ζ hζ v (S * D) W
   simp only [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, hx1, hx2, hx3,
    show KubotaRankTwo.X (L F v) S = y from X_scalar F v y,
    show KubotaRankTwo.X (L F v) D = 1 from KubotaRankTwo.X_d _ _ _,
    show KubotaRankTwo.X (L F v) W = 1 from X_swap F v,
    show KubotaRankTwo.det (L F v) W = -1 from det_swap F v,
    show KubotaRankTwo.det (L F v) S = y^2 from by simp [S, KPScalarSplitCentral.scalarMatrix, KubotaRankTwo.det],
    show KubotaRankTwo.det (L F v) D = y⁻¹ from by simp [D],
    KubotaRankTwo.X_d, KubotaRankTwo.det_d, map_mul, mul_one, one_mul]
   simp only [div_eq_mul_inv, pow_two, hL, hR, hiL, hiR, hAlt,
     B_one_left, B_one_right, symb_negL, symb_negR, mul_inv_cancel, inv_mul_cancel,
     inv_one, one_mul, mul_one, one_pow]

theorem weyl_upper (H : (K F v)ˣ) :
    KPStandardLocalRootLifts.W F ζ hζ v *
        KPStandardLocalRootLifts.N F ζ hζ v (H : K F v) =
      KPScalarSplitCentral.scalarHom F ζ hζ v H *
        KPStandardLocalRootLifts.N F ζ hζ v ((H⁻¹ : (K F v)ˣ) : K F v) *
        KPStandardLocalRootLifts.A F ζ hζ v (-(H⁻¹ ^ (2 : ℕ))) *
        KPStandardLocalRootLifts.LowerN F ζ hζ v ((H⁻¹ : (K F v)ˣ) : K F v) := by
 let S := KPScalarSplitCentral.scalarMatrix F v H
 let U := KubotaRankTwo.n (L F v) ((H⁻¹ : (L F v)ˣ) : L F v)
 let D := KubotaRankTwo.d (L F v) (-(H⁻¹ ^ (2 : ℕ))) 1
 let T := KPStandardLocalRootLifts.lowerN (L F v) ((H⁻¹ : (L F v)ˣ) : L F v)
 let W := KPStandardLocalRootLifts.weylSwap (L F v)
 have hxSU : KubotaRankTwo.X (L F v) (S * U) = H := by
  simpa [U] using (KubotaRankTwo.X_mul_n (L F v) S ((H⁻¹ : (L F v)ˣ) : L F v)).trans (X_scalar F v H)
 have hxSUD : KubotaRankTwo.X (L F v) (S * U * D) = H := by
  apply Units.ext
  simp [S, U, D, KubotaRankTwo.X, KubotaRankTwo.x, KPScalarSplitCentral.scalarMatrix, Matrix.scalar, Matrix.mul_apply]
 have hxT : KubotaRankTwo.X (L F v) T = H⁻¹ := by
  apply Units.ext
  simp [T, KubotaRankTwo.X, KubotaRankTwo.x, KPStandardLocalRootLifts.lowerN]
 have hxSUDT : KubotaRankTwo.X (L F v) (S * U * D * T) = 1 := by
  apply Units.ext
  simp [S, U, D, T, KubotaRankTwo.X, KubotaRankTwo.x, KPScalarSplitCentral.scalarMatrix, Matrix.scalar, KPStandardLocalRootLifts.lowerN, Matrix.mul_apply]
 have hdT : KubotaRankTwo.det (L F v) T = 1 := by
  apply Units.ext
  simp [T, KubotaRankTwo.det, KPStandardLocalRootLifts.lowerN, Matrix.det_fin_two]
 obtain ⟨hL, hR, _, _, _, ha⟩ := KPHilbert.B3_laws F ζ hζ v
 have hAlt (a : (L F v)ˣ) := (ha a).1
 have hiL := KubotaDefectSymbolAlgebra.inv_left _ _ _ hL
 have hiR := KubotaDefectSymbolAlgebra.inv_right _ _ _ hR
 change KPLocalCover.sectionMap F ζ hζ v W * KPLocalCover.sectionMap F ζ hζ v (KubotaRankTwo.n (L F v) (H : L F v)) =
  KPLocalCover.sectionMap F ζ hζ v S * KPLocalCover.sectionMap F ζ hζ v U * KPLocalCover.sectionMap F ζ hζ v D * KPLocalCover.sectionMap F ζ hζ v T
 change KPLocalCover.CubicGL2Raw.mk _ _ = KPLocalCover.CubicGL2Raw.mk _ _
 congr 1
 · apply Units.ext
   ext i j
   fin_cases i <;> fin_cases j <;>
    simp [S, U, D, T, W, KPScalarSplitCentral.scalarMatrix, Matrix.scalar, KPStandardLocalRootLifts.weylSwap, KPStandardLocalRootLifts.lowerN, KubotaRankTwo.n, KubotaRankTwo.d, Matrix.mul_apply, KPLocalCover.sectionMap] <;> try field_simp <;> try ring
 · dsimp [KPLocalCover.rawMul, KPLocalCover.sectionMap]
   simp only [one_mul, mul_one]
   change KPLocalCover.sigmaTwo F ζ hζ v W (KubotaRankTwo.n (L F v) (H : L F v)) =
    KPLocalCover.sigmaTwo F ζ hζ v S U * KPLocalCover.sigmaTwo F ζ hζ v (S * U) D * KPLocalCover.sigmaTwo F ζ hζ v (S * U * D) T
   rw [sigma_n_right, show KPLocalCover.sigmaTwo F ζ hζ v S U = 1 from sigma_n_right F ζ hζ v _ _, one_mul]
   simp only [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, hxSU, hxSUD, hxSUDT, hxT,
    show KubotaRankTwo.X (L F v) D = 1 from KubotaRankTwo.X_d _ _ _,
    show KubotaRankTwo.det (L F v) S = H^2 from by simp [S, KPScalarSplitCentral.scalarMatrix, KubotaRankTwo.det],
    show KubotaRankTwo.det (L F v) U = 1 from KubotaRankTwo.det_n _ _,
    show KubotaRankTwo.det (L F v) D = -(H⁻¹^2) from by simp [D],
    hdT, map_mul, mul_one, one_mul]
   simp only [div_eq_mul_inv, pow_two, neg_mul, inv_neg, inv_inv, hL, hR, hiL, hiR, hAlt,
     B_one_left, B_one_right, symb_negL, symb_negR, mul_inv_cancel, inv_mul_cancel,
     inv_one, one_mul, mul_one, one_pow]
   simp only [show -(H⁻¹ * H⁻¹) = (-1) * (H⁻¹ * H⁻¹) from by simp, hR, symb_negR, hiR, hAlt, one_mul, mul_one, inv_one]

private theorem quotient_scalar (z : (K F v)ˣ) :
    KPPGLLocalCover.coverQuotient F ζ hζ v (KPScalarSplitCentral.scalarHom F ζ hζ v z) = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  exact ⟨z, rfl⟩

theorem quotient_upper_diagonal (x : K F v) (y : (K F v)ˣ) :
    KPPGLLocalCover.N F ζ hζ v x * KPPGLLocalCover.A F ζ hζ v y =
      KPPGLLocalCover.A F ζ hζ v y *
        KPPGLLocalCover.N F ζ hζ v (x / (y : K F v)) := by
  simpa only [KPPGLLocalCover.N, KPPGLLocalCover.A, map_mul] using
    congrArg (KPPGLLocalCover.coverQuotient F ζ hζ v) (upper_diagonal F ζ hζ v x y)

theorem quotient_weyl_diagonal (y : (K F v)ˣ) :
    KPPGLLocalCover.W F ζ hζ v * KPPGLLocalCover.A F ζ hζ v y =
      KPPGLLocalCover.A F ζ hζ v y⁻¹ * KPPGLLocalCover.W F ζ hζ v := by
  simpa only [KPPGLLocalCover.W, KPPGLLocalCover.A, map_mul, quotient_scalar, one_mul] using
    congrArg (KPPGLLocalCover.coverQuotient F ζ hζ v) (weyl_diagonal F ζ hζ v y)

theorem quotient_weyl_upper (H : (K F v)ˣ) :
    KPPGLLocalCover.W F ζ hζ v * KPPGLLocalCover.N F ζ hζ v (H : K F v) =
      KPPGLLocalCover.N F ζ hζ v ((H⁻¹ : (K F v)ˣ) : K F v) *
        KPPGLLocalCover.A F ζ hζ v (-(H⁻¹ ^ (2 : ℕ))) *
        KPPGLLocalCover.LowerN F ζ hζ v ((H⁻¹ : (K F v)ˣ) : K F v) := by
  simpa only [KPPGLLocalCover.W, KPPGLLocalCover.N, KPPGLLocalCover.A,
    KPPGLLocalCover.LowerN, map_mul, quotient_scalar, one_mul] using
    congrArg (KPPGLLocalCover.coverQuotient F ζ hζ v) (weyl_upper F ζ hζ v H)

end
end DedekindZetaZeroFree.KPCorrectedBruhatLifts

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.RankOne.CartanDecomposition
section






open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPRankOneCartanGeometry

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (w : HeightOneSpectrum (𝓞 F))

local instance baseGroup : Group (KPPGLLocalCover.LocalPGL2 F (Sum.inr w)) :=
  @QuotientGroup.Quotient.group _ _ (KPPGLLocalCover.scalarSubgroup F (Sum.inr w))
    (KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr w))

local instance : ValuativeRel (KPLocalCube.LocalField F w) :=
  ClassFieldTheory.finitePlaceCompletionValuativeRel F w

local instance : IsNonarchimedeanLocalField (KPLocalCube.LocalField F w) :=
  ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F w

def K0 : Subgroup (KPPGLLocalCover.LocalPGL2 F (Sum.inr w)) :=
  ((KPPGLLocalCover.baseQuotient F (Sum.inr w)).comp
    (KPTameCompact.inclusion F w)).range

def coveredK0 : Subgroup (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr w)) :=
  (K0 F w).comap (KPPGLLocalCover.projection F ζ hζ (Sum.inr w))

def diagonalLift (π : (w.adicCompletion F)ˣ) (n : ℕ) :
    KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr w) :=
  KPPGLLocalCover.A F ζ hζ (Sum.inr w) (π ^ n)

def doubleCoset (π : (w.adicCompletion F)ˣ) (n : ℕ) :
    Set (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr w)) :=
  {g | ∃ k₁ k₂ : coveredK0 F ζ hζ w,
    g = k₁.val * diagonalLift F ζ hζ w π n * k₂.val}

def cartanTruncation (π : (w.adicCompletion F)ˣ) (M : ℕ) :
    Set (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr w)) :=
  ⋃ n ≤ M, doubleCoset F ζ hζ w π n

theorem finite_kernel_proper {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G]
    (p : G →* H) (hp : IsLocalHomeomorph p) (hs : Function.Surjective p)
    (hf : ∀ y : H, (p ⁻¹' {y}).Finite) : IsProperMap p := by
  have hq := hp.isOpenMap.isQuotientMap hp.continuous hs
  apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
  refine ⟨hp.continuous, ?_, fun y => (hf y).isCompact⟩
  intro S hS
  apply (hq.isClosed_preimage).mp
  have he : p ⁻¹' (p '' S) = ⋃ k ∈ (p ⁻¹' {1}), (fun x : G => x * k) '' S := by
    ext x
    constructor
    · rintro ⟨s, hs, he⟩
      apply Set.mem_iUnion₂.mpr
      refine ⟨s⁻¹ * x, ?_, s, hs, ?_⟩
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, map_mul, map_inv, he, inv_mul_cancel]
      · simp
    · intro hx
      obtain ⟨k, hk, s, hs, rfl⟩ := Set.mem_iUnion₂.mp hx
      refine ⟨s, hs, ?_⟩
      have hk' : p k = 1 := hk
      simp [hk']
  rw [he]
  exact (hf 1).isClosed_biUnion fun k _ => isClosedMap_mul_right k S hS

theorem coveredK0_compact_open (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F w m) :
    letI := KPPGLLocalCover.finiteTopology F ζ hζ w m
    IsCompact (↑(coveredK0 F ζ hζ w) : Set (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr w))) ∧
      IsOpen (↑(coveredK0 F ζ hζ w) : Set (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr w))) := by
  letI := KPPGLLocalCover.finiteTopology F ζ hζ w m
  have ht := KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm
  letI := ht.2.2.1
  letI : ValuativeRel (KPTameCompact.K F w) :=
    ClassFieldTheory.finitePlaceCompletionValuativeRel F w
  letI : IsNonarchimedeanLocalField (KPTameCompact.K F w) :=
    ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F w
  letI : CompactSpace (KPTameCompact.O F w) := inferInstance
  letI : CompactSpace (Matrix (Fin 2) (Fin 2) (KPTameCompact.O F w)) :=
    inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → KPTameCompact.O F w))
  letI : CompactSpace (KPTameCompact.K0 F w) := inferInstance
  have hi : Topology.IsOpenEmbedding (KPTameCompact.O F w).subtype :=
    (ValuativeRel.valuation (KPTameCompact.K F w)).isOpen_integer.isOpenEmbedding_subtypeVal
  have hc : Continuous (KPTameCompact.inclusion F w) := hi.continuous.generalLinearGroup_map
  have ho : IsOpenMap (KPTameCompact.inclusion F w) :=
    Units.isOpenMap_map hi.matrix_map.injective hi.matrix_map.isOpenMap
  have hqc : Continuous (KPPGLLocalCover.baseQuotient F (Sum.inr w)) :=
    QuotientGroup.continuous_mk
  have hqo : IsOpenMap (KPPGLLocalCover.baseQuotient F (Sum.inr w)) :=
    QuotientGroup.isOpenQuotientMap_mk.isOpenMap
  have hKc : IsCompact (↑(K0 F w) : Set (KPPGLLocalCover.LocalPGL2 F (Sum.inr w))) := by
    change IsCompact (Set.range ((KPPGLLocalCover.baseQuotient F (Sum.inr w)).comp
      (KPTameCompact.inclusion F w)))
    exact isCompact_range (hqc.comp hc)
  have hKo : IsOpen (↑(K0 F w) : Set (KPPGLLocalCover.LocalPGL2 F (Sum.inr w))) := by
    change IsOpen (Set.range ((KPPGLLocalCover.baseQuotient F (Sum.inr w)).comp
      (KPTameCompact.inclusion F w)))
    rw [← Set.image_univ]
    exact (hqo.comp ho) _ isOpen_univ
  have hf (y : KPPGLLocalCover.LocalPGL2 F (Sum.inr w)) :
      (KPPGLLocalCover.projection F ζ hζ (Sum.inr w) ⁻¹' {y}).Finite := by
    change Set.Finite {x : KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr w) |
      KPPGLLocalCover.projection F ζ hζ (Sum.inr w) x = y}
    haveI := Nat.finite_of_card_ne_zero (ht.2.2.2.2 y ▸ (by decide : (3 : ℕ) ≠ 0))
    exact Set.toFinite _
  have hp := finite_kernel_proper (KPPGLLocalCover.projection F ζ hζ (Sum.inr w))
    ht.2.2.2.1 (KPPGLLocalCover.projection_surjective F ζ hζ (Sum.inr w)) hf
  exact ⟨hp.isCompact_preimage hKc, hKo.preimage ht.2.2.2.1.continuous⟩

local instance cartanValuativeRel : ValuativeRel (w.adicCompletion F) :=
  ClassFieldTheory.finitePlaceCompletionValuativeRel F w
local instance cartanValuationCompatible :
    (Valued.v : Valuation (w.adicCompletion F) (WithZero (Multiplicative ℤ))).Compatible :=
  Valuation.Compatible.ofValuation _

private theorem mem_integer_valuation (x : w.adicCompletion F) :
    x ∈ KPTameCompact.O F w ↔ Valued.v x ≤ 1 := by
  rw [Valuation.mem_integer_iff]
  exact ((ValuativeRel.isEquiv (Valued.v : Valuation (w.adicCompletion F) (WithZero (Multiplicative ℤ)))
    (ValuativeRel.valuation (w.adicCompletion F))).le_iff_le (x := x) (y := 1)).symm.trans (by simp)
theorem nonzero_integer_unit_times_uniformizer_pow (π : (w.adicCompletion F)ˣ)
    (hπ : Valued.v (π : w.adicCompletion F) = WithZero.exp (-1 : ℤ))
    (x : w.adicCompletion F) (hx : x ≠ 0) (hv : Valued.v x ≤ 1) :
    ∃ n : ℕ, ∃ u : (KPTameCompact.O F w)ˣ,
      x = (u.val : w.adicCompletion F) * (π.val ^ n) := by
  let v : Valuation (w.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
  have hnz : v x ≠ 0 := v.ne_zero_iff.mpr hx
  let e : ℤ := (v x).log
  have he : v x = WithZero.exp e := (WithZero.exp_log hnz).symm
  have he0 : e ≤ 0 := by
    have hv' : v x ≤ 1 := hv
    simpa only [he, ← WithZero.exp_zero, WithZero.exp_le_exp] using hv'
  let n := (-e).toNat
  have hn : (n : ℤ) = -e := Int.toNat_of_nonneg (neg_nonneg.mpr he0)
  have hp : v (π.val ^ n) = WithZero.exp e := by
    rw [map_pow, hπ, ← WithZero.exp_nsmul]
    congr 1
    simp [nsmul_eq_mul, hn]
  let t := x / π.val ^ n
  have ht : v t = 1 := by
    dsimp [t]
    rw [v.map_div, he, hp, div_self WithZero.exp_ne_zero]
  have hti : v t⁻¹ = 1 := by rw [map_inv₀, ht, inv_one]
  have htn : t ≠ 0 := by
    intro h
    rw [h, map_zero] at ht
    exact zero_ne_one ht
  let u : (KPTameCompact.O F w)ˣ :=
    { val := ⟨t, (mem_integer_valuation F w t).mpr ht.le⟩
      inv := ⟨t⁻¹, (mem_integer_valuation F w t⁻¹).mpr hti.le⟩
      val_inv := by apply Subtype.ext; change t * t⁻¹ = 1; exact mul_inv_cancel₀ htn
      inv_val := by apply Subtype.ext; change t⁻¹ * t = 1; exact inv_mul_cancel₀ htn }
  exact ⟨n, u, (div_mul_cancel₀ x (pow_ne_zero n π.ne_zero)).symm⟩

private theorem pivot_data (g : KPLocalCover.LocalGL2 F (Sum.inr w))
    (hmax : ∀ i j : Fin 2, Valued.v (g i j) ≤ Valued.v (g 0 0)) :
    g 0 0 ≠ 0 ∧
      Valued.v (g 0 1 / g 0 0) ≤ 1 ∧ Valued.v (g 1 0 / g 0 0) ≤ 1 ∧
      g 1 1 / g 0 0 - (g 1 0 / g 0 0) * (g 0 1 / g 0 0) ≠ 0 ∧
      Valued.v (g 1 1 / g 0 0 - (g 1 0 / g 0 0) * (g 0 1 / g 0 0)) ≤ 1 := by
  let v : Valuation (w.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
  have ha : g 0 0 ≠ 0 := by
    intro ha
    have hz (i j : Fin 2) : g i j = 0 := by
      apply v.map_eq_zero_iff.mp
      apply le_antisymm
      · simpa [ha] using hmax i j
      · exact zero_le
    apply Matrix.GeneralLinearGroup.det_ne_zero g
    simp [Matrix.det_fin_two, hz]
  have hdiv (i j : Fin 2) : v (g i j / g 0 0) ≤ 1 := by
    rw [v.map_div, div_le_one₀ (v.pos_iff.mpr ha)]
    exact hmax i j
  have hx : g 1 1 / g 0 0 - (g 1 0 / g 0 0) * (g 0 1 / g 0 0) ≠ 0 := by
    intro hx
    have hdet : (g : Matrix (Fin 2) (Fin 2) (w.adicCompletion F)).det = 0 := by
      rw [Matrix.det_fin_two]
      field_simp [ha] at hx
      linear_combination hx
    exact Matrix.GeneralLinearGroup.det_ne_zero g hdet
  refine ⟨ha, hdiv 0 1, hdiv 1 0, hx, ?_⟩
  apply (v.map_sub _ _).trans
  apply max_le (hdiv 1 1)
  rw [map_mul]
  exact mul_le_one₀ (hdiv 1 0) zero_le (hdiv 0 1)
private theorem pivot_factor (π : (w.adicCompletion F)ˣ)
    (hπ : Valued.v (π : w.adicCompletion F) = WithZero.exp (-1 : ℤ))
    (g : KPLocalCover.LocalGL2 F (Sum.inr w))
    (hmax : ∀ i j : Fin 2, Valued.v (g i j) ≤ Valued.v (g 0 0)) :
    ∃ n : ℕ, ∃ l r : KPTameCompact.K0 F w,
      KPPGLLocalCover.baseQuotient F (Sum.inr w) g =
        KPPGLLocalCover.baseQuotient F (Sum.inr w) (KPTameCompact.inclusion F w l) *
        KPPGLLocalCover.baseQuotient F (Sum.inr w)
          (KubotaRankTwo.d (w.adicCompletion F) (π ^ n) 1) *
        KPPGLLocalCover.baseQuotient F (Sum.inr w) (KPTameCompact.inclusion F w r) := by
  obtain ⟨ha, hb, hc, hx, hvx⟩ := pivot_data F w g hmax
  let b : KPTameCompact.O F w := ⟨g 0 1 / g 0 0, (mem_integer_valuation F w _).mpr hb⟩
  let c : KPTameCompact.O F w := ⟨g 1 0 / g 0 0, (mem_integer_valuation F w _).mpr hc⟩
  let x := g 1 1 / g 0 0 - (g 1 0 / g 0 0) * (g 0 1 / g 0 0)
  obtain ⟨n, u, hu⟩ := nonzero_integer_unit_times_uniformizer_pow F w π hπ x hx hvx
  let W := KPStandardLocalRootLifts.integralW F w
  let l := KPStandardLocalRootLifts.integralLowerN F w c * W *
    KPStandardLocalRootLifts.integralA F w u
  let r := W * KPStandardLocalRootLifts.integralN F w b
  let a : (w.adicCompletion F)ˣ := Units.mk0 (g 0 0) ha
  have he : g = KPScalarSplitCentral.scalarMatrix F (Sum.inr w) a *
      KPTameCompact.inclusion F w l * KubotaRankTwo.d (w.adicCompletion F) (π ^ n) 1 *
      KPTameCompact.inclusion F w r := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [l, r, W, KPTameCompact.inclusion, KPLocalCube.integerInclusion, KPStandardLocalRootLifts.integralLowerN, KPStandardLocalRootLifts.integralN,
        KPStandardLocalRootLifts.integralA, KPStandardLocalRootLifts.integralW,
        KPScalarSplitCentral.scalarMatrix, Matrix.GeneralLinearGroup.map_apply, map_mul,
        Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.val_mk'',
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar, KubotaRankTwo.coe_d,
        a, b, c, Units.val_pow_eq_pow_val, ← hu]
    all_goals dsimp [x] at *; field_simp [ha] at hu ⊢ <;> first | assumption | linear_combination hu | ring
  letI := KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr w)
  have hs : KPPGLLocalCover.baseQuotient F (Sum.inr w)
      (KPScalarSplitCentral.scalarMatrix F (Sum.inr w) a) = 1 := by
    exact (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
  refine ⟨n, l, r, ?_⟩
  rw [he, map_mul, map_mul, map_mul, hs, one_mul]
private theorem unpermute_factor (π : (w.adicCompletion F)ˣ)
    (g : KPLocalCover.LocalGL2 F (Sum.inr w)) (L R : KPTameCompact.K0 F w)
    (h : ∃ n : ℕ, ∃ l r : KPTameCompact.K0 F w,
      KPPGLLocalCover.baseQuotient F (Sum.inr w)
        (KPTameCompact.inclusion F w L * g * KPTameCompact.inclusion F w R) =
        KPPGLLocalCover.baseQuotient F (Sum.inr w) (KPTameCompact.inclusion F w l) *
        KPPGLLocalCover.baseQuotient F (Sum.inr w)
          (KubotaRankTwo.d (w.adicCompletion F) (π ^ n) 1) *
        KPPGLLocalCover.baseQuotient F (Sum.inr w) (KPTameCompact.inclusion F w r)) :
    ∃ n : ℕ, ∃ l r : KPTameCompact.K0 F w,
      KPPGLLocalCover.baseQuotient F (Sum.inr w) g =
        KPPGLLocalCover.baseQuotient F (Sum.inr w) (KPTameCompact.inclusion F w l) *
        KPPGLLocalCover.baseQuotient F (Sum.inr w)
          (KubotaRankTwo.d (w.adicCompletion F) (π ^ n) 1) *
        KPPGLLocalCover.baseQuotient F (Sum.inr w) (KPTameCompact.inclusion F w r) := by
  obtain ⟨n, l, r, h⟩ := h
  refine ⟨n, L⁻¹ * l, r * R⁻¹, ?_⟩
  simp only [map_mul, map_inv] at h ⊢
  calc
    _ = (KPPGLLocalCover.baseQuotient F (Sum.inr w) (KPTameCompact.inclusion F w L))⁻¹ *
      (KPPGLLocalCover.baseQuotient F (Sum.inr w) (KPTameCompact.inclusion F w L) *
        KPPGLLocalCover.baseQuotient F (Sum.inr w) g *
        KPPGLLocalCover.baseQuotient F (Sum.inr w) (KPTameCompact.inclusion F w R)) *
      (KPPGLLocalCover.baseQuotient F (Sum.inr w) (KPTameCompact.inclusion F w R))⁻¹ := by group
    _ = _ := by rw [h]; group
theorem ordinary_matrix_cartan_factorization (π : (w.adicCompletion F)ˣ)
    (hπ : Valued.v (π : w.adicCompletion F) = WithZero.exp (-1 : ℤ))
    (g : KPLocalCover.LocalGL2 F (Sum.inr w)) :
    ∃ n : ℕ, ∃ l r : KPTameCompact.K0 F w,
      KPPGLLocalCover.baseQuotient F (Sum.inr w) g =
        KPPGLLocalCover.baseQuotient F (Sum.inr w) (KPTameCompact.inclusion F w l) *
        KPPGLLocalCover.baseQuotient F (Sum.inr w)
          (KubotaRankTwo.d (w.adicCompletion F) (π ^ n) 1) *
        KPPGLLocalCover.baseQuotient F (Sum.inr w) (KPTameCompact.inclusion F w r) := by
  obtain ⟨⟨i,j⟩, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin 2 × Fin 2)) (fun p => Valued.v (g p.1 p.2)) (by simp)
  have hmax' (a b : Fin 2) : Valued.v (g a b) ≤ Valued.v (g i j) := hmax (a,b) (by simp)
  let W := KPStandardLocalRootLifts.integralW F w
  have entry (a b : Fin 2) : KPTameCompact.inclusion F w W a b =
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (w.adicCompletion F)) a b := by
    fin_cases a <;> fin_cases b <;>
      simp [W, KPStandardLocalRootLifts.integralW, KPTameCompact.inclusion,
        KPLocalCube.integerInclusion, Matrix.GeneralLinearGroup.map_apply]
  fin_cases i <;> fin_cases j
  · exact pivot_factor F w π hπ g hmax'
  · apply unpermute_factor F w π g 1 W
    apply pivot_factor F w π hπ
    intro a b
    fin_cases a <;> fin_cases b <;>
      first
      | simpa [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, entry] using hmax' 0 0
      | simpa [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, entry] using hmax' 0 1
      | simpa [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, entry] using hmax' 1 0
      | simpa [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, entry] using hmax' 1 1
  · apply unpermute_factor F w π g W 1
    apply pivot_factor F w π hπ
    intro a b
    fin_cases a <;> fin_cases b <;>
      first
      | simpa [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, entry] using hmax' 0 0
      | simpa [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, entry] using hmax' 0 1
      | simpa [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, entry] using hmax' 1 0
      | simpa [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, entry] using hmax' 1 1
  · apply unpermute_factor F w π g W W
    apply pivot_factor F w π hπ
    intro a b
    fin_cases a <;> fin_cases b <;>
      first
      | simpa [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, entry] using hmax' 0 0
      | simpa [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, entry] using hmax' 0 1
      | simpa [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, entry] using hmax' 1 0
      | simpa [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, entry] using hmax' 1 1

theorem lift_projected_factorization (π : (w.adicCompletion F)ˣ) (n : ℕ)
    (g : KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr w))
    (b₁ b₂ : K0 F w)
    (hg : KPPGLLocalCover.projection F ζ hζ (Sum.inr w) g =
      b₁.val * KPPGLLocalCover.projection F ζ hζ (Sum.inr w)
        (diagonalLift F ζ hζ w π n) * b₂.val) :
    ∃ k₁ k₂ : coveredK0 F ζ hζ w,
      g = k₁.val * diagonalLift F ζ hζ w π n * k₂.val := by
  obtain ⟨k, hk⟩ := KPPGLLocalCover.projection_surjective F ζ hζ (Sum.inr w) b₁.val
  have hk₁ : k ∈ coveredK0 F ζ hζ w := by
    change KPPGLLocalCover.projection F ζ hζ (Sum.inr w) k ∈ K0 F w
    rw [hk]
    exact b₁.property
  let k' := (diagonalLift F ζ hζ w π n)⁻¹ * k⁻¹ * g
  have hk' : KPPGLLocalCover.projection F ζ hζ (Sum.inr w) k' = b₂.val := by
    dsimp [k']
    rw [map_mul, map_mul, map_inv, map_inv, hk, hg]
    group
  have hk₂ : k' ∈ coveredK0 F ζ hζ w := by
    change KPPGLLocalCover.projection F ζ hζ (Sum.inr w) k' ∈ K0 F w
    rw [hk']
    exact b₂.property
  refine ⟨⟨k, hk₁⟩, ⟨k', hk₂⟩, ?_⟩
  dsimp [k']
  group

theorem cartan_decomposition (π : (w.adicCompletion F)ˣ)
    (hπ : Valued.v (π : w.adicCompletion F) = WithZero.exp (-1 : ℤ))
    (g : KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr w)) :
    ∃ n : ℕ, ∃ k₁ k₂ : coveredK0 F ζ hζ w,
      g = k₁.val * diagonalLift F ζ hζ w π n * k₂.val := by
  obtain ⟨G, hG⟩ := QuotientGroup.mk_surjective
    (KPPGLLocalCover.projection F ζ hζ (Sum.inr w) g)
  obtain ⟨n, l, r, h⟩ := ordinary_matrix_cartan_factorization F w π hπ G
  let b₁ : K0 F w := ⟨KPPGLLocalCover.baseQuotient F (Sum.inr w)
    (KPTameCompact.inclusion F w l), ⟨l, rfl⟩⟩
  let b₂ : K0 F w := ⟨KPPGLLocalCover.baseQuotient F (Sum.inr w)
    (KPTameCompact.inclusion F w r), ⟨r, rfl⟩⟩
  refine ⟨n, ?_⟩
  apply lift_projected_factorization F ζ hζ w π n g b₁ b₂
  rw [← hG]
  exact h

theorem cartanTruncation_compact (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (π : (w.adicCompletion F)ˣ) (M : ℕ) :
    letI := KPPGLLocalCover.finiteTopology F ζ hζ w m
    IsCompact (cartanTruncation F ζ hζ w π M) := by
  letI := KPPGLLocalCover.finiteTopology F ζ hζ w m
  letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
  have hK := (coveredK0_compact_open F ζ hζ w m hm).1
  have hd (n : ℕ) : IsCompact (doubleCoset F ζ hζ w π n) := by
    have he : doubleCoset F ζ hζ w π n =
        (fun p => p.1 * diagonalLift F ζ hζ w π n * p.2) ''
          ((↑(coveredK0 F ζ hζ w) : Set _) ×ˢ ↑(coveredK0 F ζ hζ w)) := by
      ext g
      constructor
      · rintro ⟨k₁, k₂, rfl⟩
        exact ⟨(k₁.val, k₂.val), ⟨k₁.property, k₂.property⟩, rfl⟩
      · rintro ⟨⟨k₁, k₂⟩, ⟨hk₁, hk₂⟩, rfl⟩
        exact ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, rfl⟩
    rw [he]
    exact (hK.prod hK).image ((continuous_fst.mul continuous_const).mul continuous_snd)
  exact (Set.finite_le_nat M).isCompact_biUnion (fun n _ => hd n)

end
end DedekindZetaZeroFree.KPRankOneCartanGeometry

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.AdelicCover.GL2Projection
section






open scoped NumberField Classical BigOperators
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

attribute [local instance] localTopology

abbrev Adeles := NumberField.AdeleRing (𝓞 F) F
abbrev AdelicGL2 := Matrix.GeneralLinearGroup (Fin 2) (Adeles F)

def adeleEval (v : KPHilbert.Place F) : Adeles F →+* KPHilbert.Completion F v :=
  match v with
  | Sum.inl w => (Pi.evalRingHom _ w).comp (RingHom.fst _ _)
  | Sum.inr q => (RestrictedProduct.evalRingHom (fun q : HeightOneSpectrum (𝓞 F) => q.adicCompletion F) q).comp (RingHom.snd _ _)

def matrixEval (v : KPHilbert.Place F) : AdelicGL2 F →* KPLocalCover.LocalGL2 F v :=
  Matrix.GeneralLinearGroup.map (adeleEval F v)

private theorem localIntegers_eq (q : HeightOneSpectrum (𝓞 F)) :
    KPLocalCube.LocalIntegers F q = (q.adicCompletionIntegers F).toSubring := by
  letI : ValuativeRel (q.adicCompletion F) := ClassFieldTheory.finitePlaceCompletionValuativeRel F q
  letI : (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ))).Compatible :=
    Valuation.Compatible.ofValuation _
  ext a
  rw [Valuation.mem_integer_iff]
  rw [← Valuation.vle_one_iff]
  exact Valuation.vle_one_iff (Valued.v : Valuation (q.adicCompletion F) (WithZero (Multiplicative ℤ)))

private theorem compact_entry (q : HeightOneSpectrum (𝓞 F))
    (x : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))
    (hx : x ∈ finiteCompact F ζ hζ q) (i j : Fin 2) :
    x.g i j ∈ q.adicCompletionIntegers F := by
  unfold finiteCompact at hx
  split_ifs at hx with hb
  · obtain ⟨g, hg⟩ := hx
    rw [← hg]
    obtain ⟨k, hk, he⟩ := g.property
    have he' : g.val = KPLocalCube.integerInclusion F q k := he.symm
    change g.val.val i j ∈ q.adicCompletionIntegers F
    rw [he']
    change (k.val i j).val ∈ (q.adicCompletionIntegers F).toSubring
    rw [← localIntegers_eq F q]
    exact (k.val i j).property
  · obtain ⟨g, hg⟩ := hx
    rw [← hg]
    change (g.val i j).val ∈ (q.adicCompletionIntegers F).toSubring
    rw [← localIntegers_eq F q]
    exact (g.val i j).property

theorem matrixEntry_integral (x : RestrictedCover F ζ hζ) (i j : Fin 2) :
    ∀ᶠ q in Filter.cofinite,
      (x (Sum.inr q)).g i j ∈ q.adicCompletionIntegers F := by
  have hx := Sum.inr_injective.tendsto_cofinite.eventually x.property
  filter_upwards [hx] with q hq
  exact compact_entry F ζ hζ q _ hq i j

def matrixEntry (x : RestrictedCover F ζ hζ) (i j : Fin 2) : Adeles F :=
  (fun w => (x (Sum.inl w)).g i j,
    RestrictedProduct.mk (fun q => (x (Sum.inr q)).g i j)
      (matrixEntry_integral F ζ hζ x i j))

def matrixValue (x : RestrictedCover F ζ hζ) : Matrix (Fin 2) (Fin 2) (Adeles F) :=
  fun i j => matrixEntry F ζ hζ x i j

private theorem adele_ext {a b : Adeles F}
    (h : ∀ v, adeleEval F v a = adeleEval F v b) : a = b := by
  apply Prod.ext
  · funext w
    exact h (Sum.inl w)
  · apply RestrictedProduct.ext
    intro q
    exact h (Sum.inr q)

private theorem matrixValue_eval (x : RestrictedCover F ζ hζ)
    (v : KPHilbert.Place F) (i j : Fin 2) :
    adeleEval F v (matrixValue F ζ hζ x i j) = (x v).g i j := by
  cases v <;> rfl

private theorem matrix_ext {a b : Matrix (Fin 2) (Fin 2) (Adeles F)}
    (h : ∀ v, a.map (adeleEval F v) = b.map (adeleEval F v)) : a = b := by
  ext i j
  apply adele_ext F
  intro v
  exact congrFun (congrFun (h v) i) j

private theorem matrixValue_map (x : RestrictedCover F ζ hζ)
    (v : KPHilbert.Place F) :
    (matrixValue F ζ hζ x).map (adeleEval F v) = (x v).g.val := by
  ext i j
  exact matrixValue_eval F ζ hζ x v i j

theorem matrixValue_inv (x : RestrictedCover F ζ hζ) :
    matrixValue F ζ hζ x * matrixValue F ζ hζ x⁻¹ = 1 := by
  apply matrix_ext F
  intro v
  rw [Matrix.map_mul, matrixValue_map, matrixValue_map]
  simpa using (x v).g.val_inv

theorem matrixValue_inv_left (x : RestrictedCover F ζ hζ) :
    matrixValue F ζ hζ x⁻¹ * matrixValue F ζ hζ x = 1 := by
  simpa using matrixValue_inv F ζ hζ x⁻¹

theorem matrixValue_one : matrixValue F ζ hζ 1 = 1 := by
  apply matrix_ext F
  intro v
  rw [matrixValue_map]
  simp

theorem matrixValue_mul (x y : RestrictedCover F ζ hζ) :
    matrixValue F ζ hζ (x * y) = matrixValue F ζ hζ x * matrixValue F ζ hζ y := by
  apply matrix_ext F
  intro v
  rw [Matrix.map_mul, matrixValue_map, matrixValue_map, matrixValue_map]
  rfl

def restrictedProjection : RestrictedCover F ζ hζ →* AdelicGL2 F where
  toFun x := ⟨matrixValue F ζ hζ x, matrixValue F ζ hζ x⁻¹,
    matrixValue_inv F ζ hζ x, matrixValue_inv_left F ζ hζ x⟩
  map_one' := Units.ext (matrixValue_one F ζ hζ)
  map_mul' x y := Units.ext (matrixValue_mul F ζ hζ x y)

theorem restrictedProjection_eval (x : RestrictedCover F ζ hζ) (v : KPHilbert.Place F) :
    matrixEval F v (restrictedProjection F ζ hζ x) =
      KPLocalCover.projection F ζ hζ v (x v) := by
  apply Units.ext
  exact matrixValue_map F ζ hζ x v

private theorem integral_matrix_lift (q : HeightOneSpectrum (𝓞 F))
    (g : KPLocalCover.LocalGL2 F (Sum.inr q))
    (hg : ∀ i j, g i j ∈ KPLocalCube.LocalIntegers F q)
    (hgi : ∀ i j, g.inv i j ∈ KPLocalCube.LocalIntegers F q) :
    ∃ k : KPTameCompact.K0 F q, KPTameCompact.inclusion F q k = g := by
  let a : Matrix (Fin 2) (Fin 2) (KPLocalCube.LocalIntegers F q) := fun i j => ⟨g i j, hg i j⟩
  let b : Matrix (Fin 2) (Fin 2) (KPLocalCube.LocalIntegers F q) := fun i j => ⟨g.inv i j, hgi i j⟩
  have ha : a.map (KPLocalCube.LocalIntegers F q).subtype = g.val := rfl
  have hb : b.map (KPLocalCube.LocalIntegers F q).subtype = g.inv := rfl
  have hinj : Function.Injective (fun c : Matrix (Fin 2) (Fin 2) (KPLocalCube.LocalIntegers F q) =>
      c.map (KPLocalCube.LocalIntegers F q).subtype) := by
    intro c d h
    apply Matrix.ext
    intro i j
    apply Subtype.ext
    exact congrFun (congrFun h i) j
  have hab : a * b = 1 := by
    apply hinj
    dsimp only
    rw [Matrix.map_mul, ha, hb]
    simpa using g.val_inv
  have hba : b * a = 1 := by
    apply hinj
    dsimp only
    rw [Matrix.map_mul, hb, ha]
    simpa using g.inv_val
  exact ⟨⟨a, b, hab, hba⟩, Units.ext rfl⟩

private theorem adelic_integral (g : AdelicGL2 F) :
    ∀ᶠ q in Filter.cofinite, ∃ k : KPTameCompact.K0 F q,
      KPTameCompact.inclusion F q k = matrixEval F (Sum.inr q) g := by
  have hval : ∀ i j, ∀ᶠ q in Filter.cofinite,
      (g.val i j).2 q ∈ q.adicCompletionIntegers F := fun i j => (g.val i j).2.property
  have hinv : ∀ i j, ∀ᶠ q in Filter.cofinite,
      (g.inv i j).2 q ∈ q.adicCompletionIntegers F := fun i j => (g.inv i j).2.property
  have hval' := (Filter.eventually_all).mpr (fun i => Filter.eventually_all.mpr (hval i))
  have hinv' := (Filter.eventually_all).mpr (fun i => Filter.eventually_all.mpr (hinv i))
  filter_upwards [hval', hinv'] with q hq hqi
  apply integral_matrix_lift F q (matrixEval F (Sum.inr q) g)
  · intro i j
    rw [localIntegers_eq F q]
    exact hq i j
  · intro i j
    rw [localIntegers_eq F q]
    exact hqi i j

theorem restrictedProjection_surjective : Function.Surjective (restrictedProjection F ζ hζ) := by
  intro g
  have hc : ∀ᶠ v in Filter.cofinite, ∃ x : KPLocalCover.CubicGL2Raw F ζ hζ v,
      x ∈ compact F ζ hζ v ∧ KPLocalCover.projection F ζ hζ v x = matrixEval F v g := by
    have hf : ∀ᶠ q in Filter.cofinite, ∃ x : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q),
        x ∈ compact F ζ hζ (Sum.inr q) ∧
          KPLocalCover.projection F ζ hζ (Sum.inr q) x = matrixEval F (Sum.inr q) g := by
      filter_upwards [adelic_integral F g, (bad_finite F).compl_mem_cofinite] with q hq hb
      change ¬ Bad F q at hb
      obtain ⟨k, hk⟩ := hq
      refine ⟨KPGoodCompactSplitting.kStar F ζ hζ q (fun h3 => hb (Or.inr h3)) k, ?_, hk⟩
      change _ ∈ finiteCompact F ζ hζ q
      rw [finiteCompact, dif_neg hb]
      exact ⟨k, rfl⟩
    rw [Filter.eventually_cofinite] at hf ⊢
    apply Set.Finite.subset (hf.image Sum.inr)
    intro v hv
    cases v with
    | inl w => exact False.elim (hv ⟨KPLocalCover.sectionMap F ζ hζ _ _, Subgroup.mem_top _, rfl⟩)
    | inr q => exact ⟨q, hv, rfl⟩
  let x : ∀ v, KPLocalCover.CubicGL2Raw F ζ hζ v := fun v =>
    if h : ∃ x : KPLocalCover.CubicGL2Raw F ζ hζ v,
        x ∈ compact F ζ hζ v ∧ KPLocalCover.projection F ζ hζ v x = matrixEval F v g
    then h.choose else KPLocalCover.sectionMap F ζ hζ v (matrixEval F v g)
  have hx : ∀ v, KPLocalCover.projection F ζ hζ v (x v) = matrixEval F v g := by
    intro v
    unfold x
    split_ifs with h
    · exact h.choose_spec.2
    · rfl
  let xr : RestrictedCover F ζ hζ := RestrictedProduct.mk x (by
    filter_upwards [hc] with v hv
    unfold x
    rw [dif_pos hv]
    exact hv.choose_spec.1)
  refine ⟨xr, ?_⟩
  apply Units.ext
  apply matrix_ext F
  intro v
  exact congrArg Units.val ((restrictedProjection_eval F ζ hζ xr v).trans (hx v))

private theorem projection_ext {a b : AdelicGL2 F}
    (h : ∀ v, matrixEval F v a = matrixEval F v b) : a = b := by
  apply Units.ext
  apply matrix_ext F
  intro v
  exact congrArg Units.val (h v)

private theorem kernel_local (x : (restrictedProjection F ζ hζ).ker)
    (v : KPHilbert.Place F) : (x.val v).g = 1 := by
  have h := congrArg (matrixEval F v) x.property
  rw [restrictedProjection_eval, map_one] at h
  exact h

private theorem kernel_eventually_one (x : (restrictedProjection F ζ hζ).ker) :
    ∀ᶠ v in Filter.cofinite, x.val v = 1 := by
  have hi : (Set.range (Sum.inl : InfinitePlace F → KPHilbert.Place F)).Finite :=
    Set.finite_range _
  filter_upwards [x.val.property, hi.compl_mem_cofinite] with v hv hfin
  have hlocal : x.val v ∈ (KPLocalCover.projection F ζ hζ v).ker := kernel_local F ζ hζ x v
  have hinr : v ∈ Set.range Sum.inr := by
    cases v with
    | inl w => exact False.elim (hfin ⟨w, rfl⟩)
    | inr q => exact ⟨q, rfl⟩
  have hbot : x.val v ∈ (⊥ : Subgroup _) := by
    rw [← compact_inf_kernel F ζ hζ v hinr]
    exact ⟨hv, hlocal⟩
  exact hbot

theorem restrictedProjection_kernel :
    (restrictedProjection F ζ hζ).ker = (centralTupleMap F ζ hζ).range := by
  apply le_antisymm
  · intro x hx
    let ε : CentralTuples F := RestrictedProduct.mk (fun v => (x v).epsilon) (by
      filter_upwards [kernel_eventually_one F ζ hζ ⟨x, hx⟩] with v hv
      change (x v).epsilon = 1
      rw [hv]
      rfl)
    refine ⟨ε, ?_⟩
    apply RestrictedProduct.ext
    intro v
    have hg : (x v).g = 1 := kernel_local F ζ hζ ⟨x, hx⟩ v
    change KPLocalCover.CubicGL2Raw.mk 1 (x v).epsilon = x v
    cases he : x v with
    | mk g e =>
      rw [he] at hg
      change g = 1 at hg
      simp_all
  · rintro x ⟨ε, rfl⟩
    change restrictedProjection F ζ hζ (centralTupleMap F ζ hζ ε) = 1
    apply projection_ext F
    intro v
    rw [restrictedProjection_eval, map_one]
    rfl

private theorem local_projection_continuous (v : KPHilbert.Place F) :
    Continuous (KPLocalCover.projection F ζ hζ v) := by
  cases v with
  | inl w => exact (KPLocalChartTopology.complex_topological_cover F ζ hζ w).2.2.2.1.continuous
  | inr q => exact (KPLocalChartTopology.finite_projection F ζ hζ q _
      (depth_admissible F ζ hζ q)).1.continuous

 instance localCubicGL2Raw_isTopologicalGroup_GL2Projection (v : KPHilbert.Place F) :
    IsTopologicalGroup (KPLocalCover.CubicGL2Raw F ζ hζ v) := by
  cases v with
  | inl w => exact (KPLocalChartTopology.complex_topological_cover F ζ hζ w).2.2.1
  | inr q => exact (KPLocalChartTopology.finite_topological_group F ζ hζ q _
      (depth_admissible F ζ hζ q)).2.2

private theorem entry_continuous (i j : Fin 2) : Continuous (matrixEntry F ζ hζ · i j) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro w
    exact (continuous_apply j).comp ((continuous_apply i).comp
      ((Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F (Sum.inl w)))).comp ((local_projection_continuous F ζ hζ (Sum.inl w)).comp
        (RestrictedProduct.continuous_eval _))))
  · let φ := fun q : HeightOneSpectrum (𝓞 F) =>
      fun x : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q) => x.g i j
    have hm : ∀ᶠ q in Filter.cofinite, Set.MapsTo (φ q)
        (compact F ζ hζ (Sum.inr q)) (q.adicCompletionIntegers F) :=
      Filter.Eventually.of_forall (fun q x hx => compact_entry F ζ hζ q x hx i j)
    exact RestrictedProduct.mapAlong_continuous _ _ Sum.inr
      Sum.inr_injective.tendsto_cofinite φ hm (fun q =>
        (continuous_apply j).comp ((continuous_apply i).comp
          ((Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (KPHilbert.Completion F (Sum.inr q)))).comp (local_projection_continuous F ζ hζ (Sum.inr q)))))

theorem restrictedProjection_continuous : Continuous (restrictedProjection F ζ hζ) := by
  apply Units.continuous_iff.mpr
  constructor
  · exact continuous_pi (fun i => continuous_pi (fun j => entry_continuous F ζ hζ i j))
  · exact (continuous_pi (fun i => continuous_pi (fun j =>
      entry_continuous F ζ hζ i j))).comp continuous_inv

theorem restricted_kernel_discrete :
    DiscreteTopology (restrictedProjection F ζ hζ).ker ∧
      IsClosed ((restrictedProjection F ζ hζ).ker : Set (RestrictedCover F ζ hζ)) := by
  letI : Fact (∀ v : KPHilbert.Place F,
      IsOpen (compact F ζ hζ v : Set (KPLocalCover.CubicGL2Raw F ζ hζ v))) :=
    ⟨compact_open F ζ hζ⟩
  letI : IsTopologicalGroup (RestrictedCover F ζ hζ) :=
    RestrictedProduct.isTopologicalGroup
      (R := fun v => KPLocalCover.CubicGL2Raw F ζ hζ v) (B := compact F ζ hζ)
  letI : T2Space (Adeles F) := by
    change T2Space ((∀ w : InfinitePlace F, w.Completion) ×
      RestrictedProduct (fun q : HeightOneSpectrum (𝓞 F) => q.adicCompletion F)
        (fun q => (q.adicCompletionIntegers F : Set _)) Filter.cofinite)
    infer_instance
  letI : T2Space (AdelicGL2 F) := inferInstance
  constructor
  · apply discreteTopology_of_isOpen_singleton_one
    let U : Set (restrictedProjection F ζ hζ).ker :=
      {x | ∀ v, x.val v ∈ compact F ζ hζ v}
    have hu : IsOpen U :=
      (RestrictedProduct.isOpen_forall_mem (compact_open F ζ hζ)).preimage continuous_subtype_val
    let ev := fun w : InfinitePlace F =>
      fun x : (restrictedProjection F ζ hζ).ker =>
        (⟨x.val (Sum.inl w), kernel_local F ζ hζ x (Sum.inl w)⟩ :
          (KPLocalCover.projection F ζ hζ (Sum.inl w)).ker)
    have hev : ∀ w, Continuous (ev w) := fun w =>
      ((RestrictedProduct.continuous_eval (Sum.inl w)).comp continuous_subtype_val).subtype_mk _
    have ho : ∀ w, IsOpen {x : (restrictedProjection F ζ hζ).ker | ev w x = 1} := by
      intro w
      letI : DiscreteTopology (KPLocalCover.projection F ζ hζ (Sum.inl w)).ker :=
        (KPLocalChartTopology.complex_topological_cover F ζ hζ w).2.2.2.2.1
      exact (isOpen_discrete ({1} : Set (KPLocalCover.projection F ζ hζ (Sum.inl w)).ker)).preimage (hev w)
    have hV : IsOpen (⋂ w, {x : (restrictedProjection F ζ hζ).ker | ev w x = 1}) :=
      isOpen_iInter_of_finite ho
    convert hu.inter hV using 1
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · intro hx
      subst x
      exact ⟨fun v => (compact F ζ hζ v).one_mem, fun w => rfl⟩
    · rintro ⟨hx, hw⟩
      apply Subtype.ext
      apply RestrictedProduct.ext
      intro v
      cases v with
      | inl w => exact congrArg Subtype.val (hw w)
      | inr q =>
        have hbot : x.val (Sum.inr q) ∈ (⊥ : Subgroup _) := by
          rw [← compact_inf_kernel F ζ hζ (Sum.inr q) ⟨q, rfl⟩]
          exact ⟨hx _, kernel_local F ζ hζ x _⟩
        exact hbot
  · exact isClosed_singleton.preimage (restrictedProjection_continuous F ζ hζ)

end
end DedekindZetaZeroFree.KPAdelicCoverCertificatesRaw

end
