-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0479
public import DZ436.P0485
public import DZ436.P0499
public import DZ436.P0465
public import DZ436.P0489
public import DZ436.P0456
public import DZ436.P0446
public import DZ436.P0483
public import DZ436.P0475
public import DZ436.P0429
public import DZ436.P0488

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Analysis.WeakH2.CoerciveDifferenceTest
section







noncomputable section

namespace DedekindZetaZeroFree.WeakH2

open MeasureTheory Filter Topology KPContLocalNorm
open KPContLocalEnergy.SobolevEnergyEstimates.Raw

def WeightedFirstBound {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : Coefficients B cρ Cρ κ Λ) (L : ℝ) : Prop :=
  ∀ x ∈ B.carrier, ∀ i j k : Fin n,
    ‖fderiv ℝ (fun y => D.density y * D.matrix y i j) x
      (EuclideanSpace.single k 1)‖ ≤ L

def cutoffValue {n : ℕ} {B : LocalBall n} (η : TestFunction B.toOpens ℝ ⊤)
    (q : IntegerSobolev B 1) : Space n → ℂ :=
  B.carrier.indicator (fun x => (η x : ℂ) ^ 2 * value q x)

def cutoffGradient {n : ℕ} {B : LocalBall n} (η : TestFunction B.toOpens ℝ ⊤)
    (q : IntegerSobolev B 1) (j : Fin n) : Space n → ℂ :=
  B.carrier.indicator (fun x => (η x : ℂ) ^ 2 * gradient q j x +
    2 * (η x : ℂ) * coordinateDerivativeList [j] (fun y => (η y : ℂ)) x * value q x)

namespace DifferenceTestAtoms

theorem zeroExtension_memLp {n : ℕ} {B : LocalBall n} (f : BallL2 B) :
    MemLp (zeroExtension f) 2 volume := by
  exact (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet).2 (Lp.memLp f)

theorem quotient_memLp {n : ℕ} (f : Space n → ℂ) (hf : MemLp f 2 volume)
    (k : Fin n) (t : ℝ) : MemLp (differenceQuotient k t f) 2 volume := by
  exact ((hf.comp_measurePreserving (measurePreserving_add_right volume _)).sub hf).const_mul _

theorem exactIBP {n : ℕ} (f g : Space n → ℂ) (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (k : Fin n) (t : ℝ) :
    (∫ x, f x * (-differenceQuotient k (-t) g x)) =
      ∫ x, differenceQuotient k t f x * g x := by
  have hfg := hf.integrable_mul hg
  have hfgt := hf.integrable_mul
    (hg.comp_measurePreserving (measurePreserving_add_right volume ((-t) • EuclideanSpace.single k 1)))
  have hftg := (hf.comp_measurePreserving
    (measurePreserving_add_right volume (t • EuclideanSpace.single k 1))).integrable_mul hg
  change Integrable (fun x => f x * g x) volume at hfg
  change Integrable (fun x => f x * g (x + (-t) • EuclideanSpace.single k 1)) volume at hfgt
  change Integrable (fun x => f (x + t • EuclideanSpace.single k 1) * g x) volume at hftg
  have hshift : (∫ x, f x * g (x + (-t) • EuclideanSpace.single k 1)) =
      ∫ x, f (x + t • EuclideanSpace.single k 1) * g x := by
    have h := integral_add_right_eq_self
      (fun x => f x * g (x + (-t) • EuclideanSpace.single k 1))
      (t • EuclideanSpace.single k 1) (μ := volume)
    simpa only [neg_smul, add_neg_cancel_right] using h.symm
  simp only [differenceQuotient, Complex.ofReal_neg, inv_neg, neg_mul, neg_neg]
  have hleft : (∫ x, f x * ((t : ℂ)⁻¹ *
      (g (x + (-t) • EuclideanSpace.single k 1) - g x))) =
      (t : ℂ)⁻¹ * ((∫ x, f x * g (x + (-t) • EuclideanSpace.single k 1)) - ∫ x, f x * g x) := by
    simp_rw [mul_left_comm (f _) (t : ℂ)⁻¹]
    change (∫ x, (t : ℂ)⁻¹ * (f x * (g (x + (-t) • EuclideanSpace.single k 1) - g x))) = _
    rw [integral_const_mul]
    simp_rw [mul_sub]
    rw [integral_sub hfgt hfg, mul_sub]
  have hright : (∫ x, (t : ℂ)⁻¹ *
      (f (x + t • EuclideanSpace.single k 1) - f x) * g x) =
      (t : ℂ)⁻¹ * ((∫ x, f (x + t • EuclideanSpace.single k 1) * g x) - ∫ x, f x * g x) := by
    simp_rw [mul_assoc, sub_mul]
    rw [integral_const_mul, integral_sub hftg hfg]
  rw [hleft, hright, hshift]

theorem cutoffValue_memLp {n : ℕ} {B : LocalBall n}
    (η : TestFunction B.toOpens ℝ ⊤) (q : IntegerSobolev B 1) :
    MemLp (cutoffValue η q) 2 volume := by
  change MemLp (B.carrier.indicator (fun x => (η x : ℂ)^2 * KPContLocalEnergy.SobolevEnergyEstimates.Raw.value q x)) 2 volume
  apply (memLp_indicator_iff_restrict (s := B.carrier) Metric.isOpen_ball.measurableSet.nullMeasurableSet).2
  have hη : MemLp (fun x => (η x : ℂ)) ⊤ (volume.restrict B.carrier) := η.memLp_top.ofReal
  have hprod : MemLp (fun x => (η x : ℂ) * KPContLocalEnergy.SobolevEnergyEstimates.Raw.value q x) 2
      (volume.restrict B.carrier) := hη.fun_mul (Lp.memLp _)
  simpa only [pow_two, mul_assoc] using hη.fun_mul hprod

theorem cutoffValue_zero_off {n : ℕ} {B : LocalBall n}
    (η : TestFunction B.toOpens ℝ ⊤) (q : IntegerSobolev B 1) (x : Space n)
    (hx : x ∉ tsupport (fun y => η y)) : cutoffValue η q x = 0 := by
  unfold cutoffValue
  by_cases hxB : x ∈ B.carrier
  · simp [Set.indicator_of_mem hxB, image_eq_zero_of_notMem_tsupport hx]
  · simp [hxB]

theorem cutoffDifference_zero_off {n : ℕ} {B : LocalBall n}
    (η : TestFunction B.toOpens ℝ ⊤) (q : IntegerSobolev B 1)
    (k : Fin n) (t : ℝ) (x : Space n)
    (hx : x ∉ Metric.cthickening |t| (tsupport (fun y => η y))) :
    -differenceQuotient k (-t) (cutoffValue η q) x = 0 := by
  have hx0 : x ∉ tsupport (fun y => η y) := by
    intro h
    exact hx (Metric.mem_cthickening_of_dist_le x x |t| _ h (by simp))
  have hx1 : x + (-t) • EuclideanSpace.single k 1 ∉ tsupport (fun y => η y) := by
    intro h
    apply hx
    apply Metric.mem_cthickening_of_dist_le x (x + (-t) • EuclideanSpace.single k 1) |t| _ h
    simp [dist_eq_norm, norm_smul, PiLp.norm_single]
  unfold differenceQuotient
  rw [cutoffValue_zero_off η q x hx0, cutoffValue_zero_off η q _ hx1]
  simp

theorem cutoff_exactIBP {n : ℕ} (mid outer : LocalBall n)
    (η : TestFunction mid.toOpens ℝ ⊤) (q : IntegerSobolev mid 1)
    (k : Fin n) (t : ℝ)
    (f : BallL2 outer) :
    (∫ x in outer.carrier, f x * (-differenceQuotient k (-t) (cutoffValue η q) x)) =
      ∫ x in mid.carrier,
        differenceQuotient k t (zeroExtension f) x * (η x : ℂ) ^ 2 *
          KPContLocalEnergy.SobolevEnergyEstimates.Raw.value q x := by
  have hl : (∫ x in outer.carrier, f x *
      (-differenceQuotient k (-t) (cutoffValue η q) x)) =
      ∫ x, zeroExtension f x * (-differenceQuotient k (-t) (cutoffValue η q) x) := by
    calc
      _ = ∫ x in outer.carrier, zeroExtension f x *
          (-differenceQuotient k (-t) (cutoffValue η q) x) := by
        apply setIntegral_congr_fun (s := outer.carrier) Metric.isOpen_ball.measurableSet
        intro x hx
        change x ∈ outer.carrier at hx
        simp [zeroExtension, hx]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [zeroExtension, hx])
  rw [hl, exactIBP _ _ (zeroExtension_memLp f) (cutoffValue_memLp η q) k t]
  calc
    _ = ∫ x in mid.carrier, differenceQuotient k t (zeroExtension f) x * cutoffValue η q x := by
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [cutoffValue, hx])
    _ = _ := by
      apply setIntegral_congr_fun (s := mid.carrier) Metric.isOpen_ball.measurableSet
      intro x hx
      simp [cutoffValue, hx, mul_assoc]

theorem localized_weighted_quotient_memLp {n : ℕ} (mid outer : LocalBall n)
    (η : TestFunction mid.toOpens ℝ ⊤) (f : BallL2 outer) (k : Fin n) (t : ℝ) :
    MemLp (fun x => (η x : ℂ) * differenceQuotient k t (zeroExtension f) x)
      2 (volume.restrict mid.carrier) := by
  have hf := (quotient_memLp _ (zeroExtension_memLp f) k t).mono_measure
    (Measure.restrict_le_self (s := mid.carrier))
  have hη : MemLp (fun x => (η x : ℂ)) ⊤ (volume.restrict mid.carrier) := η.memLp_top.ofReal
  exact hη.fun_mul hf

theorem derivativeDifference {n : ℕ} (α : MultiIndex n 1)
    (φ : Space n → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (k : Fin n) (t : ℝ) :
    coordinateDerivative α (differenceQuotient k t φ) =
      differenceQuotient k t (coordinateDerivative α φ) := by
  have hlen : α.directions.length ≤ 1 := by
    rw [KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.directions_length_h1]
    exact α.property
  obtain hnil | ⟨i, hi⟩ : α.directions = [] ∨ ∃ i, α.directions = [i] := by
    cases h : α.directions with
    | nil => exact Or.inl rfl
    | cons i l =>
      right
      have : l = [] := by simpa [h] using hlen
      exact ⟨i, by simp [this]⟩
  · simp [coordinateDerivative, hnil, coordinateDerivativeList]
  · funext x
    have hd := hφ.differentiable (by simp)
    simp only [coordinateDerivative, hi, coordinateDerivativeList, differenceQuotient]
    change (fderiv ℝ (fun y => (t : ℂ)⁻¹ * (φ (y + t • EuclideanSpace.single k 1) - φ y)) x) _ = _
    have hds : Differentiable ℝ (fun y => φ (y + t • EuclideanSpace.single k 1)) := by fun_prop
    have hdsub : DifferentiableAt ℝ (fun y => φ (y + t • EuclideanSpace.single k 1) - φ y) x :=
      (hds x).sub (hd x)
    rw [fderiv_const_mul hdsub,
      fderiv_fun_sub (hds x) (hd x),
      fderiv_comp_add_right]
    simp

theorem global_indicator_ae {n : ℕ} {B : LocalBall n}
    (K : Set (Space n)) (hKB : K ⊆ B.carrier) (f : BallL2 B) (g : Space n → ℂ)
    (hfg : ∀ᵐ x ∂volume.restrict B.carrier, f x = g x)
    (hg : ∀ x, x ∉ K → g x = 0) :
    KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.compactZeroExtension K f =ᵐ[volume]
      B.carrier.indicator g := by
  filter_upwards [(ae_restrict_iff' Metric.isOpen_ball.measurableSet).1 hfg] with x hx
  by_cases hxK : x ∈ K
  · simp [KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.compactZeroExtension,
      hxK, hKB hxK, hx (hKB hxK)]
  · by_cases hxB : x ∈ B.carrier
    · simp [KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.compactZeroExtension, hxK, hxB, hg x hxK]
    · simp [KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.compactZeroExtension, hxK, hxB]

private theorem derivative_support {n : ℕ} (l : List (Fin n)) (f : Space n → ℂ) :
    tsupport (coordinateDerivativeList l f) ⊆ tsupport f := by
  induction l with
  | nil => exact Set.Subset.rfl
  | cons i l ih => exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans ih

private theorem test_derivative_memLp {n : ℕ} {B : LocalBall n}
    (φ : TestFunction B.toOpens ℂ ⊤) (α : MultiIndex n 1) :
    MemLp (coordinateDerivative α (fun y => φ y)) 2 volume := by
  have hlen : α.directions.length ≤ 1 := by
    rw [KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.directions_length_h1]
    exact α.property
  obtain hnil | ⟨i, hi⟩ : α.directions = [] ∨ ∃ i, α.directions = [i] := by
    cases h : α.directions with
    | nil => exact Or.inl rfl
    | cons i l =>
      have : l = [] := by simpa [h] using hlen
      exact Or.inr ⟨i, by simp [this]⟩
  · simpa [coordinateDerivative, hnil, coordinateDerivativeList] using
      φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport
  · have hs : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fun y => φ y)) :=
      φ.contDiff.fderiv_right (by simp)
    have hc : HasCompactSupport (fun x => fderiv ℝ (fun y => φ y) x (EuclideanSpace.single i 1)) :=
      φ.hasCompactSupport.isCompact.of_isClosed_subset isClosed_closure
        (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1))
    simpa [coordinateDerivative, hi, coordinateDerivativeList] using
      (hs.continuous.clm_apply continuous_const).memLp_of_hasCompactSupport (p := 2) hc

theorem compact_difference_data {n : ℕ} (mid outer : LocalBall n)
    (v : IntegerSobolev mid 1) (K : Set (Space n)) (hK : IsCompact K)
    (hKB : K ⊆ mid.carrier)
    (hv : ∀ᵐ x ∂volume.restrict mid.carrier, x ∉ K → value v x = 0)
    (k : Fin n) (t : ℝ) :
    ∃ w : IntegerSobolev outer 1, ∀ α : MultiIndex n 1,
      ∀ᵐ x ∂volume.restrict outer.carrier, w.derivatives α x =
        -differenceQuotient k (-t)
          (KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.compactZeroExtension K (v.derivatives α)) x := by
  let F := fun α => KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.compactZeroExtension K (v.derivatives α)
  have hF : ∀ α, MemLp (F α) 2 volume := fun α =>
    KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.compactZeroExtension_memLp hK hKB _
  let G := fun α => fun x => -differenceQuotient k (-t) (F α) x
  have hG : ∀ α, MemLp (G α) 2 (volume.restrict outer.carrier) := fun α =>
    ((quotient_memLp _ (hF α) k (-t)).neg).mono_measure Measure.restrict_le_self
  let d := fun α => (hG α).toLp (G α)
  have hd : ∀ α, ∀ᵐ x ∂volume.restrict outer.carrier, d α x = G α x := fun α => MemLp.coeFn_toLp _
  refine ⟨⟨d, ?_⟩, hd⟩
  intro α φ
  change (∫ x in outer.carrier, d (zeroIndex n 1) x * coordinateDerivative α (fun y => φ y) x) =
    (-1 : ℂ) ^ α.degree * (∫ x in outer.carrier, d α x * φ x)
  have hs (x : Space n) (hx : x ∉ outer.carrier) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h))
  have hds (x : Space n) (hx : x ∉ outer.carrier) : coordinateDerivative α (fun y => φ y) x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset (derivative_support _ _ h)))
  have hleft : (∫ x in outer.carrier, d (zeroIndex n 1) x * coordinateDerivative α (fun y => φ y) x) =
      ∫ x, G (zeroIndex n 1) x * coordinateDerivative α (fun y => φ y) x := by
    calc
      _ = ∫ x in outer.carrier, G (zeroIndex n 1) x * coordinateDerivative α (fun y => φ y) x := by
        apply integral_congr_ae
        filter_upwards [hd (zeroIndex n 1)] with x hx
        rw [hx]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hds x hx, mul_zero])
  have hright : (∫ x in outer.carrier, d α x * φ x) = ∫ x, G α x * φ x := by
    calc
      _ = ∫ x in outer.carrier, G α x * φ x := by
        apply integral_congr_ae
        filter_upwards [hd α] with x hx
        rw [hx]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hs x hx, mul_zero])
  rw [hleft, hright]
  have hφ := φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport (μ := volume)
  have he := KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.compactZeroExtension_weak_identity
    mid v K hK hKB hv α (differenceQuotient k t (fun y => φ y)) (by
      unfold differenceQuotient
      apply ContDiff.mul contDiff_const
      apply ContDiff.sub
      · exact φ.contDiff.comp (contDiff_id.add contDiff_const)
      · exact φ.contDiff)
  rw [derivativeDifference α _ φ.contDiff k t] at he
  have hl := exactIBP (coordinateDerivative α (fun y => φ y)) (F (zeroIndex n 1))
    (test_derivative_memLp φ α) (hF _) k t
  have hr := exactIBP (fun y => φ y) (F α) hφ (hF α) k t
  simp_rw [mul_comm (coordinateDerivative α (fun y => φ y) _) _,
    mul_comm (differenceQuotient k t (coordinateDerivative α (fun y => φ y)) _) _] at hl
  simp_rw [mul_comm (φ _) _, mul_comm (differenceQuotient k t (fun y => φ y) _) _] at hr
  change (∫ x, G (zeroIndex n 1) x * coordinateDerivative α (fun y => φ y) x) = _ at hl
  change (∫ x, G α x * φ x) = _ at hr
  rw [hl, hr]
  exact he
open KPContLocalEnergy.SobolevEnergyEstimates KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation

theorem construct_difference_test {n : ℕ} (mid outer : LocalBall n)
    (hsub : mid.carrier ⊆ outer.carrier) (η : TestFunction mid.toOpens ℝ ⊤)
    (q : IntegerSobolev mid 1) (k : Fin n) (t : ℝ) (ht : t ≠ 0) :
    ∃ w : IntegerSobolev outer 1,
      (∀ᵐ x ∂volume.restrict outer.carrier,
        KPContLocalEnergy.SobolevEnergyEstimates.Raw.value w x = -differenceQuotient k (-t) (cutoffValue η q) x) ∧
      (∀ j : Fin n, ∀ᵐ x ∂volume.restrict outer.carrier,
        KPContLocalEnergy.SobolevEnergyEstimates.Raw.gradient w j x = -differenceQuotient k (-t) (cutoffGradient η q j) x) := by
  obtain ⟨v, hv, hgv⟩ := KPContLocalEnergy.SobolevEnergyEstimates.multiply_smooth_compact mid η q
  let S := tsupport (fun x => η x)
  have hS : IsCompact S := η.hasCompactSupport
  have hSB : S ⊆ mid.carrier := η.tsupport_subset
  have hvs : ∀ᵐ x ∂volume.restrict mid.carrier, x ∉ S → value v x = 0 := by
    filter_upwards [hv] with x hx hnot
    rw [hx, image_eq_zero_of_notMem_tsupport hnot]
    simp
  have hvalue : KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.compactZeroExtension S (value v)
      =ᵐ[volume] cutoffValue η q := by
    exact DifferenceTestAtoms.global_indicator_ae S hSB _ _ hv (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx]
      simp)
  have hgradient (j : Fin n) :
      KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.compactZeroExtension S (gradient v j)
        =ᵐ[volume] cutoffGradient η q j := by
    exact DifferenceTestAtoms.global_indicator_ae S hSB _ _ (hgv j) (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx]
      simp)
  have hdq (f g : Space n → ℂ) (hfg : f =ᵐ[volume] g) :
      differenceQuotient k (-t) f =ᵐ[volume] differenceQuotient k (-t) g := by
    filter_upwards [hfg, (measurePreserving_add_right volume
      ((-t) • EuclideanSpace.single k 1)).quasiMeasurePreserving.ae_eq_comp hfg] with x hx hxs
    change f (x + (-t) • EuclideanSpace.single k 1) = g (x + (-t) • EuclideanSpace.single k 1) at hxs
    simp only [differenceQuotient, hx, hxs]
  obtain ⟨w, hw⟩ := DifferenceTestAtoms.compact_difference_data mid outer v S hS hSB hvs k t
  refine ⟨w, ?_, ?_⟩
  · filter_upwards [hw (zeroIndex n 1), (hdq _ _ hvalue).filter_mono
      (ae_mono Measure.restrict_le_self)] with x hx hy
    exact hx.trans (congrArg Neg.neg hy)
  · intro j
    filter_upwards [hw (firstIndex j), (hdq _ _ (hgradient j)).filter_mono
      (ae_mono Measure.restrict_le_self)] with x hx hy
    exact hx.trans (congrArg Neg.neg hy)

theorem difference_energy_absorption {a A B E N : ℝ}
    (ha : 0 < a) (hE : 0 ≤ E) (henergy : a * E ≤ A * N ^ 2 + B * N * Real.sqrt E) :
    E ≤ (2 * A / a + B ^ 2 / a ^ 2) * N ^ 2 := by
  have hsq : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE
  have hyoung : B * N * Real.sqrt E ≤ a / 2 * E + B ^ 2 / (2 * a) * N ^ 2 := by
    have hs := sq_nonneg (a * Real.sqrt E - B * N)
    have hm : 0 ≤ a * (a * E + B ^ 2 / a * N ^ 2 - 2 * B * N * Real.sqrt E) := by
      field_simp
      nlinarith
    have hh := (mul_nonneg_iff_of_pos_left ha).mp hm
    have heq : B ^ 2 / (2 * a) = (B ^ 2 / a) / 2 := by field_simp
    rw [heq]
    linarith
  have he : a / 2 * E ≤ (A + B ^ 2 / (2 * a)) * N ^ 2 := by
    nlinarith
  have hid : (a / 2) * ((2 * A / a + B ^ 2 / a ^ 2) * N ^ 2) =
      (A + B ^ 2 / (2 * a)) * N ^ 2 := by
    field_simp
    <;> ring
  apply (mul_le_mul_iff_right₀ (half_pos ha)).mp
  rw [hid]
  exact he

end DifferenceTestAtoms

theorem admissible_difference_test {n : ℕ} (mid outer : LocalBall n)
    (hsub : mid.carrier ⊆ outer.carrier) (η : TestFunction mid.toOpens ℝ ⊤)
    (q : IntegerSobolev mid 1) (k : Fin n) (t : ℝ) (ht : t ≠ 0)
    (hsafe : Metric.cthickening |t| (tsupport (fun x => η x)) ⊆ mid.carrier) :
    ∃ w : IntegerSobolev outer 1,
      (∀ᵐ x ∂volume.restrict outer.carrier,
        value w x = -differenceQuotient k (-t) (cutoffValue η q) x) ∧
      (∀ j : Fin n, ∀ᵐ x ∂volume.restrict outer.carrier,
        gradient w j x = -differenceQuotient k (-t) (cutoffGradient η q j) x) ∧
      (∀ᵐ x ∂volume.restrict outer.carrier,
        x ∉ Metric.cthickening |t| (tsupport (fun y => η y)) → value w x = 0) ∧
      (∃ φ : ℕ → TestFunction outer.toOpens ℂ ⊤,
        ∀ α : MultiIndex n 1,
          Tendsto (fun m => ∫ x in outer.carrier,
            ‖coordinateDerivative α (fun y => φ m y) x - w.derivatives α x‖ ^ 2)
            atTop (𝓝 0)) ∧
      (∀ f : BallL2 outer,
        (∫ x in outer.carrier, f x * value w x) =
          ∫ x in mid.carrier,
            differenceQuotient k t (zeroExtension f) x * (η x : ℂ) ^ 2 * value q x) := by
  obtain ⟨w, hwvalue, hwgradient⟩ :=
    DifferenceTestAtoms.construct_difference_test mid outer hsub η q k t ht
  have hwsupport : ∀ᵐ x ∂volume.restrict outer.carrier,
      x ∉ Metric.cthickening |t| (tsupport (fun y => η y)) → value w x = 0 := by
    filter_upwards [hwvalue] with x hx
    intro hnot
    rw [hx]
    exact DifferenceTestAtoms.cutoffDifference_zero_off η q k t x hnot
  obtain ⟨φ, hφ⟩ := KPContLocalEnergy.SobolevEnergyEstimates.approximate_compact_integerSobolev outer w
    (Metric.cthickening |t| (tsupport (fun y => η y)))
    η.hasCompactSupport.cthickening (hsafe.trans hsub) hwsupport
  refine ⟨w, hwvalue, hwgradient, hwsupport, ⟨φ, hφ⟩, ?_⟩
  intro f
  calc
    _ = ∫ x in outer.carrier, f x *
        (-differenceQuotient k (-t) (cutoffValue η q) x) := by
      apply integral_congr_ae
      filter_upwards [hwvalue] with x hx
      rw [hx]
    _ = _ := DifferenceTestAtoms.cutoff_exactIBP mid outer η q k t f

theorem weak_equation_difference_test {n : ℕ} (mid outer : LocalBall n)
    (hsub : mid.carrier ⊆ outer.carrier) (η : TestFunction mid.toOpens ℝ ⊤)
    (q : IntegerSobolev mid 1) (k : Fin n) (t : ℝ) (ht : t ≠ 0)
    (hsafe : Metric.cthickening |t| (tsupport (fun y => η y)) ⊆ mid.carrier)
    {cρ Cρ κ Λ : ℝ} (hcρ : 0 < cρ) (hκ : 0 < κ)
    (D : Coefficients outer cρ Cρ κ Λ) (z : ℂ)
    (u : IntegerSobolev outer 1) (h : BallL2 outer) (heq : WeakEquation D z u h) :
    ∃ w : IntegerSobolev outer 1,
      (∀ᵐ x ∂volume.restrict outer.carrier,
        value w x = -differenceQuotient k (-t) (cutoffValue η q) x) ∧
      (∀ j : Fin n, ∀ᵐ x ∂volume.restrict outer.carrier,
        gradient w j x = -differenceQuotient k (-t) (cutoffGradient η q j) x) ∧
      (∫ x in outer.carrier, (D.density x : ℂ) *
        ∑ i, ∑ j, (D.matrix x i j : ℂ) * gradient u j x * star (gradient w i x)) -
        z * (∫ x in outer.carrier, (D.density x : ℂ) * value u x * star (value w x)) =
          ∫ x in outer.carrier, (D.density x : ℂ) * h x * star (value w x) := by
  obtain ⟨w, hwv, hwg, _, ⟨φ, hφ⟩, _⟩ :=
    admissible_difference_test mid outer hsub η q k t ht hsafe
  exact ⟨w, hwv, hwg, KPContLocalEnergy.SobolevEnergyEstimates.weakEquation_of_test_limit outer
    cρ Cρ κ Λ hcρ hκ D z u h heq w φ hφ⟩

theorem coercive_difference_estimate (n : ℕ) (hn : 0 < n)
    (r R cρ Cρ κ Λ L M : ℝ) (hr : 0 < r) (hrR : r < R)
    (hcρ : 0 < cρ) (hκ : 0 < κ) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ (inner mid outer : LocalBall n),
      inner.center = outer.center → mid.center = outer.center →
      inner.radius = r → mid.radius = (r + R) / 2 → outer.radius = R →
      ∃ η : TestFunction mid.toOpens ℝ ⊤,
        (∀ x ∈ inner.carrier, η x = 1) ∧
        ∀ D : Coefficients outer cρ Cρ κ Λ, WeightedFirstBound D L →
          ∀ z : ℂ, ‖z‖ ≤ M → ∀ (u : IntegerSobolev outer 1) (h : BallL2 outer),
            WeakEquation D z u h → ∀ (k : Fin n) (t : ℝ),
              t ≠ 0 → |t| < (R - r) / 8 →
              (∀ j : Fin n, MemLp (fun x => (η x : ℂ) *
                differenceQuotient k t (zeroExtension (gradient u j)) x)
                2 (volume.restrict mid.carrier)) ∧
              (∑ j : Fin n, ∫ x in mid.carrier,
                ‖(η x : ℂ) * differenceQuotient k t (zeroExtension (gradient u j)) x‖ ^ 2)
                ≤ K ^ 2 * (u.sobolevNorm + ‖h‖) ^ 2 := by
  obtain ⟨G, hG, hcutoff⟩ :=
    CoerciveDifference.uniform_concentric_cutoff n r R hr hrR
  obtain ⟨A, B, hA, hB, henergy⟩ :=
    CoerciveDifference.uniform_difference_energy_inequality n hn
      r R cρ Cρ κ Λ L M G hr hrR hcρ hκ hL hM hG
  let C : ℝ := 2 * A / (cρ * κ) + B ^ 2 / (cρ * κ) ^ 2
  have ha : 0 < cρ * κ := mul_pos hcρ hκ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨Real.sqrt C + 1, by positivity, ?_⟩
  intro inner mid outer hic hmc hir hmr hor
  obtain ⟨η, hηone, hηrange, hηgradient, hηmargin⟩ :=
    hcutoff inner mid outer hic hmc hir hmr hor
  refine ⟨η, hηone, ?_⟩
  intro D hD z hz u h heq k t ht htsmall
  have hgap : mid.radius < outer.radius := by rw [hmr, hor]; linarith
  have hsub : mid.carrier ⊆ outer.carrier := by
    rw [LocalBall.carrier, LocalBall.carrier, hmc]
    exact Metric.ball_subset_ball hgap.le
  have htsafe : |t| < outer.radius - mid.radius := by rw [hor, hmr]; linarith
  have hηsafe : Metric.cthickening |t| (tsupport (fun x => η x)) ⊆ mid.carrier :=
    (Metric.cthickening_mono htsmall.le _).trans hηmargin
  obtain ⟨q, hqv, hqg⟩ :=
    localized_difference_quotient_data mid outer hmc hgap u k t htsafe
  obtain ⟨w, hwv, hwg, hweq⟩ := weak_equation_difference_test mid outer hsub
    η q k t ht hηsafe hcρ hκ D z u h heq
  refine ⟨fun j => DifferenceTestAtoms.localized_weighted_quotient_memLp
    mid outer η (gradient u j) k t, ?_⟩
  have he := henergy mid outer hmc hmr hor η hηrange hηgradient hηmargin
    D hD z hz u h k t ht htsmall q w hqv hqg hwv hwg hweq
  have hEnonneg : 0 ≤ ∑ j : Fin n, ∫ x in mid.carrier,
      ‖(η x : ℂ) * differenceQuotient k t (zeroExtension (gradient u j)) x‖ ^ 2 := by
    apply Finset.sum_nonneg
    intro j _
    exact integral_nonneg (fun x => sq_nonneg _)
  have habs := DifferenceTestAtoms.difference_energy_absorption ha hEnonneg he
  have hK : C ≤ (Real.sqrt C + 1) ^ 2 := by
    nlinarith [Real.sq_sqrt hC, Real.sqrt_nonneg C]
  exact habs.trans (mul_le_mul_of_nonneg_right hK (sq_nonneg _))

end DedekindZetaZeroFree.WeakH2

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.WeakH2.SecondWeakDerivatives
section







noncomputable section

namespace DedekindZetaZeroFree.WeakH2

open MeasureTheory KPContLocalNorm
open KPContLocalEnergy.SobolevEnergyEstimates.Raw

namespace RawRecovery

 theorem bounded_range_extension {T E : Type*} [AddCommGroup T] [Module ℂ T]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : T →ₗ[ℂ] E) (f : T →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ t, ‖f t‖ ≤ C * ‖e t‖) :
    ∃ g : E →L[ℂ] ℂ, (∀ t, g (e t) = f t) ∧ ‖g‖ ≤ C := by
  classical
  have hker : e.ker ≤ f.ker := by
    intro t ht
    apply LinearMap.mem_ker.mpr
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa only [LinearMap.mem_ker.mp ht, norm_zero, mul_zero] using hf t
  let fq := e.ker.liftQ f hker
  let fr : e.range →ₗ[ℂ] ℂ := fq.comp e.quotKerEquivRange.symm.toLinearMap
  have hfr : ∀ t, fr (e.rangeRestrict t) = f t := by
    intro t
    change (e.ker.liftQ f hker) (e.quotKerEquivRange.symm ⟨e t, _⟩) = f t
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hb : ∀ y : e.range, ‖fr y‖ ≤ C * ‖y‖ := by
    intro y
    obtain ⟨t, ht⟩ := y.property
    have he : e.rangeRestrict t = y := Subtype.ext ht
    rw [← he, hfr]
    exact hf t
  let fc : e.range →L[ℂ] ℂ := fr.mkContinuous C hb
  obtain ⟨g, hg, hgnorm⟩ := exists_extension_norm_eq e.range fc
  refine ⟨g, ?_, ?_⟩
  · intro t
    exact (hg (e.rangeRestrict t)).trans (hfr t)
  · rw [hgnorm]
    exact LinearMap.mkContinuous_norm_le _ hC hb
open KPContLocalNorm

 def testL2 {n : ℕ} (B : LocalBall n) :
    TestFunction B.toOpens ℂ ⊤ →ₗ[ℂ] BallL2 B where
  toFun φ := (φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport).toLp φ
  map_add' φ ψ := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp
        ((φ + ψ).continuous.memLp_of_hasCompactSupport (p := 2) (φ + ψ).hasCompactSupport),
      Lp.coeFn_add
        ((φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport).toLp φ)
        ((ψ.continuous.memLp_of_hasCompactSupport (p := 2) ψ.hasCompactSupport).toLp ψ),
      MemLp.coeFn_toLp
        (φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport),
      MemLp.coeFn_toLp
        (ψ.continuous.memLp_of_hasCompactSupport (p := 2) ψ.hasCompactSupport)] with x h h' hφ hψ
    rw [h, h']
    change φ x + ψ x = _ + _
    rw [hφ, hψ]
  map_smul' c φ := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp
        ((c • φ).continuous.memLp_of_hasCompactSupport (p := 2) (c • φ).hasCompactSupport),
      Lp.coeFn_smul c
        ((φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport).toLp φ),
      MemLp.coeFn_toLp
        (φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport)] with x h h' hφ
    simp only [RingHom.id_apply]
    rw [h, h']
    change c • φ x = c • _
    rw [hφ]

 theorem testL2_ae {n : ℕ} (B : LocalBall n) (φ : TestFunction B.toOpens ℂ ⊤) :
    testL2 B φ =ᵐ[volume.restrict B.carrier] φ :=
    MemLp.coeFn_toLp (φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport)

 def derivativeTest {n : ℕ} (B : LocalBall n) : List (Fin n) →
    TestFunction B.toOpens ℂ ⊤ →L[ℂ] TestFunction B.toOpens ℂ ⊤
  | [] => ContinuousLinearMap.id ℂ _
  | i :: is => (TestFunction.lineDerivCLM ℂ (EuclideanSpace.single i 1)).comp
      (derivativeTest B is)

 theorem derivativeTest_eq {n : ℕ} (B : LocalBall n) (is : List (Fin n))
    (φ : TestFunction B.toOpens ℂ ⊤) (x : Space n) :
    derivativeTest B is φ x = coordinateDerivativeList is (fun y => φ y) x := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
    simp only [derivativeTest, ContinuousLinearMap.comp_apply]
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le _ (by simp)]
    change fderiv ℝ (fun y => derivativeTest B is φ y) x _ = _
    rw [show (fun y => derivativeTest B is φ y) = coordinateDerivativeList is (fun y => φ y)
      from funext ih]
    rfl

 theorem norm_star_L2 {n : ℕ} (B : LocalBall n) (u : BallL2 B) : ‖star u‖ = ‖u‖ := by
  simp only [Lp.norm_def]
  congr 1
  exact (eLpNorm_congr_ae (Lp.coeFn_star u)).trans (by simp)

 theorem integral_mul_eq_inner {n : ℕ} (B : LocalBall n) (u : BallL2 B)
    (φ : TestFunction B.toOpens ℂ ⊤) :
    (∫ x in B.carrier, u x * φ x) = inner ℂ (star u) (testL2 B φ) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star u, testL2_ae B φ] with x hu hφ
  simp [hu, hφ, RCLike.inner_apply, mul_comm]

 theorem weak_derivative_of_test_bound {n k : ℕ} (B : LocalBall n)
    (α : MultiIndex n k) (u : BallL2 B) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ φ : TestFunction B.toOpens ℂ ⊤,
      ‖∫ x in B.carrier, u x * coordinateDerivative α (fun y => φ y) x‖ ≤
        C * ‖testL2 B φ‖) :
    ∃ v : BallL2 B, IsWeakDerivative B α u v ∧ ‖v‖ ≤ C := by
  let f : TestFunction B.toOpens ℂ ⊤ →ₗ[ℂ] ℂ :=
    ((innerSL ℂ (star u)).toLinearMap.comp (testL2 B)).comp
      (derivativeTest B α.directions).toLinearMap
  have hf : ∀ φ, f φ =
      ∫ x in B.carrier, u x * coordinateDerivative α (fun y => φ y) x := by
    intro φ
    change inner ℂ (star u) (testL2 B (derivativeTest B α.directions φ)) = _
    rw [← integral_mul_eq_inner]
    simp only [derivativeTest_eq, coordinateDerivative]
  obtain ⟨g, hg, hgnorm⟩ := bounded_range_extension (testL2 B) f hC
    (by intro φ; rw [hf]; exact hb φ)
  let w : BallL2 B := (InnerProductSpace.toDual ℂ (BallL2 B)).symm g
  let v : BallL2 B := ((-1 : ℂ) ^ α.degree) • star w
  refine ⟨v, ?_, ?_⟩
  · intro φ
    rw [← hf φ, ← hg φ]
    have hw : g (testL2 B φ) = ∫ x in B.carrier, star w x * φ x := by
      rw [integral_mul_eq_inner, star_star]
      exact (InnerProductSpace.toDual_symm_apply).symm
    rw [hw]
    change _ = (-1 : ℂ) ^ α.degree *
      (∫ x in B.carrier, (((-1 : ℂ) ^ α.degree) • star w : BallL2 B) x * φ x)
    have heq : (∫ x in B.carrier, (((-1 : ℂ) ^ α.degree) • star w : BallL2 B) x * φ x) =
        (-1 : ℂ) ^ α.degree * (∫ x in B.carrier, star w x * φ x) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul ((-1 : ℂ) ^ α.degree) (star w)] with x hx
      simp only [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [heq, ← mul_assoc, ← mul_pow]
    simp
  · calc
      ‖v‖ = ‖w‖ := by
        rw [norm_smul, norm_star_L2, norm_pow]
        simp
      _ = ‖g‖ := (InnerProductSpace.toDual ℂ (BallL2 B)).symm.norm_map g
      _ ≤ C := hgnorm

theorem testL2_norm {n : ℕ} (B : LocalBall n) (φ : TestFunction B.toOpens ℂ ⊤) :
    ‖testL2 B φ‖ = Real.sqrt (∫ x in B.carrier, ‖φ x‖ ^ 2) := by
  have hs : ‖testL2 B φ‖ ^ 2 = ∫ x in B.carrier, ‖φ x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    apply integral_congr_ae
    filter_upwards [testL2_ae B φ] with x hx
    rw [hx]
  rw [← hs, Real.sqrt_sq (norm_nonneg _)]

theorem weak_derivative_of_integral_test_bound {n k : ℕ} (B : LocalBall n)
    (α : MultiIndex n k) (u : BallL2 B) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ φ : TestFunction B.toOpens ℂ ⊤,
      ‖∫ x in B.carrier, u x * coordinateDerivative α (fun y => φ y) x‖ ≤
        C * Real.sqrt (∫ x in B.carrier, ‖φ x‖ ^ 2)) :
    ∃ v : BallL2 B, IsWeakDerivative B α u v ∧ ‖v‖ ≤ C := by
  apply weak_derivative_of_test_bound B α u hC
  intro φ
  rw [testL2_norm]
  exact hb φ

end RawRecovery

open Filter Topology

private theorem finiteBall {n : ℕ} (B : LocalBall n) :
    IsFiniteMeasure (volume.restrict B.carrier) :=
  isFiniteMeasure_restrict.mpr
    (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall B.center B.radius).measure_lt_top).ne

private theorem zeroExtension_integrable {n : ℕ} {B : LocalBall n} (g : BallL2 B) :
    Integrable (zeroExtension g) volume := by
  letI := finiteBall B
  exact (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
    ((Lp.memLp g).integrable (by norm_num))

private theorem integral_mul_test_bound {n : ℕ} (B : LocalBall n)
    (f : Space n → ℂ) (hf : MemLp f 2 (volume.restrict B.carrier))
    (φ : TestFunction B.toOpens ℂ ⊤) :
    ‖∫ x in B.carrier, f x * φ x‖ ≤
      Real.sqrt (∫ x in B.carrier, ‖f x‖ ^ 2) *
      Real.sqrt (∫ x in B.carrier, ‖φ x‖ ^ 2) := by
  let u : BallL2 B := hf.toLp f
  have hφ := φ.continuous.memLp_of_hasCompactSupport
    (μ := volume.restrict B.carrier) (p := 2) φ.hasCompactSupport
  let v : BallL2 B := hφ.toLp φ
  have heq : (∫ x in B.carrier, f x * φ x) = inner ℂ (star u) v := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_star u, MemLp.coeFn_toLp hf,
      MemLp.coeFn_toLp hφ] with x hs hu hv
    change f x * φ x = inner ℂ (star u x) (v x)
    rw [hs]
    change f x * φ x = inner ℂ (star ((hf.toLp f) x)) ((hφ.toLp φ) x)
    simp [hu, hv, RCLike.inner_apply, mul_comm]
  rw [heq]
  have hstar : ‖star u‖ = ‖u‖ := by
    simp only [Lp.norm_def]
    congr 1
    exact (eLpNorm_congr_ae (Lp.coeFn_star u)).trans (by simp)
  have hnorm (w : BallL2 B) (a : Space n → ℂ) (ha : w =ᵐ[volume.restrict B.carrier] a) :
      ‖w‖ = Real.sqrt (∫ x in B.carrier, ‖a x‖ ^ 2) := by
    have hs : ‖w‖ ^ 2 = ∫ x in B.carrier, ‖a x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]
      apply integral_congr_ae
      filter_upwards [ha] with x hx
      rw [hx]
    rw [← hs, Real.sqrt_sq (norm_nonneg _)]
  have hu := hnorm u f (MemLp.coeFn_toLp hf)
  have hv := hnorm v φ (MemLp.coeFn_toLp hφ)
  simpa only [hstar, hu, hv] using (norm_inner_le_norm (star u) v)

private theorem translated_pairing_hasDeriv {n : ℕ} (B : LocalBall n)
    (f : Space n → ℂ) (hf : Integrable f volume)
    (φ : TestFunction B.toOpens ℂ ⊤) (e : Space n) :
    HasDerivAt (fun t : ℝ => ∫ x, f x * φ (x - t • e))
      (∫ x, -(f x * fderiv ℝ (fun y => φ y) x e)) 0 := by
  obtain ⟨C, hC⟩ :=
    (φ.contDiff.continuous_fderiv (by simp)).bounded_above_of_compact_support
      (φ.hasCompactSupport.fderiv ℝ)
  have hm (t : ℝ) : AEStronglyMeasurable (fun x => φ (x - t • e)) volume :=
    (φ.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hd (x : Space n) (t : ℝ) :
      HasDerivAt (fun t : ℝ => f x * φ (x - t • e))
        (-(f x * fderiv ℝ (fun y => φ y) (x - t • e) e)) t := by
    have hp : HasDerivAt (fun t : ℝ => x - t • e) (-e) t := by
      simpa using (hasDerivAt_id t).smul_const e |>.const_sub x
    have hφd : HasFDerivAt (fun y => φ y) (fderiv ℝ (fun y => φ y) (x - t • e))
        (x - t • e) := (φ.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
    convert (hφd.comp_hasDerivAt t hp).const_mul (f x) using 1 <;> simp
  have hmeas (t : ℝ) : AEStronglyMeasurable
      (fun x => -(f x * fderiv ℝ (fun y => φ y) (x - t • e) e)) volume := by
    exact (hf.aestronglyMeasurable.mul
      (((φ.contDiff.continuous_fderiv (by simp)).comp
        (continuous_id.sub continuous_const)).clm_apply continuous_const
        |>.aestronglyMeasurable)).neg
  obtain ⟨Cφ, hCφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hint (t : ℝ) : Integrable (fun x => f x * φ (x - t • e)) volume :=
    hf.mul_bdd (hm t) (Eventually.of_forall fun x => hCφ _)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t : ℝ => fun x => f x * φ (x - t • e))
    (F' := fun t : ℝ => fun x => -(f x * fderiv ℝ (fun y => φ y) (x - t • e) e))
    (s := Set.univ) (bound := fun x => ‖f x‖ * (C * ‖e‖))
    (by simp) (Eventually.of_forall fun t => hf.aestronglyMeasurable.mul (hm t))
    (hint 0) (hmeas 0)
    (Eventually.of_forall fun x t _ => by
      rw [norm_neg, norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))) (norm_nonneg _))
    (hf.norm.mul_const _) (Eventually.of_forall fun x t _ => hd x t)
  simpa using h.2

private theorem global_mul_test {n : ℕ} (B : LocalBall n) (f : Space n → ℂ)
    (φ : TestFunction B.toOpens ℂ ⊤) :
    (∫ x, f x * φ x) = ∫ x in B.carrier, f x * φ x := by
  rw [← integral_indicator (show MeasurableSet B.carrier from Metric.isOpen_ball.measurableSet)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ B.carrier
    · simp [hx]
    · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hx (φ.tsupport_subset h))
      simp [hx, hz]

private theorem shifted_pairing_identity {n : ℕ} (B : LocalBall n)
    (f : Space n → ℂ) (hf : Integrable f volume)
    (φ : TestFunction B.toOpens ℂ ⊤) (k : Fin n) (t : ℝ) :
    (∫ x in B.carrier, differenceQuotient k t f x * φ x) =
      (t : ℂ)⁻¹ * ((∫ x, f x * φ (x - t • EuclideanSpace.single k 1)) -
        (∫ x, f x * φ x)) := by
  rw [← global_mul_test]
  have hc := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  obtain ⟨C, hC⟩ := hc
  have h1 : Integrable (fun x => f x * φ x) volume :=
    hf.mul_bdd φ.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  have h2 : Integrable (fun x => f (x + t • EuclideanSpace.single k 1) * φ x) volume := by
    have hf' : Integrable (fun x => f (x + t • EuclideanSpace.single k 1)) volume :=
      ((measurePreserving_add_right volume _).integrable_comp hf.aestronglyMeasurable).mpr hf
    exact hf'.mul_bdd φ.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  have heq : (∫ x, f (x + t • EuclideanSpace.single k 1) * φ x) =
      ∫ x, f x * φ (x - t • EuclideanSpace.single k 1) := by
    have h := integral_add_right_eq_self
      (fun x => f x * φ (x - t • EuclideanSpace.single k 1))
      (μ := volume) (t • EuclideanSpace.single k 1)
    convert h using 1
    congr 1
    ext x
    congr 2
    abel
  calc
    _ = (t : ℂ)⁻¹ * (∫ x, f (x + t • EuclideanSpace.single k 1) * φ x - f x * φ x) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by simp [differenceQuotient]; ring
    _ = _ := by rw [integral_sub h2 h1, heq]

theorem difference_bound_to_test_pairing {n : ℕ} (inner outer : LocalBall n)
    (hcenter : inner.center = outer.center) (hgap : inner.radius < outer.radius)
    (g : BallL2 outer) (k : Fin n) (δ A : ℝ) (hδ : 0 < δ) (hA : 0 ≤ A)
    (hbound : ∀ t : ℝ, t ≠ 0 → |t| < δ →
      MemLp (differenceQuotient k t (zeroExtension g)) 2 (volume.restrict inner.carrier) ∧
      (∫ x in inner.carrier, ‖differenceQuotient k t (zeroExtension g) x‖ ^ 2) ≤ A ^ 2) :
    ∀ φ : TestFunction inner.toOpens ℂ ⊤,
      ‖∫ x in inner.carrier, g x * coordinateDerivativeList [k] (fun y => φ y) x‖ ≤
        A * Real.sqrt (∫ x in inner.carrier, ‖φ x‖ ^ 2) := by
  intro φ
  let e : Space n := EuclideanSpace.single k 1
  let f := zeroExtension g
  have hf : Integrable f volume := zeroExtension_integrable g
  have hsub : inner.carrier ⊆ outer.carrier := by
    rw [LocalBall.carrier, LocalBall.carrier, hcenter]
    exact Metric.ball_subset_ball hgap.le
  have htarget : (∫ x, f x * fderiv ℝ (fun y => φ y) x e) =
      ∫ x in inner.carrier, g x * coordinateDerivativeList [k] (fun y => φ y) x := by
    let ψ : TestFunction inner.toOpens ℂ ⊤ := TestFunction.lineDerivCLM ℂ e φ
    have hψ : ∀ x, ψ x = fderiv ℝ (fun y => φ y) x e := by
      intro x
      simp only [ψ, TestFunction.lineDerivCLM_eq_fderivCLM,
        TestFunction.fderivCLM_apply_of_le φ (show (⊤ : ℕ∞) + 1 ≤ ⊤ by simp)]
    rw [show (fun x => f x * fderiv ℝ (fun y => φ y) x e) =
        (fun x => f x * ψ x) from funext fun x => by rw [hψ]]
    rw [global_mul_test inner f ψ]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet inner.carrier from
      Metric.isOpen_ball.measurableSet)] with x hx
    simp [f, zeroExtension, hsub hx, hψ, coordinateDerivativeList, e]
  have hlim : Tendsto
      (fun t : ℝ => ∫ x in inner.carrier, differenceQuotient k t f x * φ x)
      (𝓝[≠] 0)
      (𝓝 (-(∫ x in inner.carrier,
        g x * coordinateDerivativeList [k] (fun y => φ y) x))) := by
    have h := (translated_pairing_hasDeriv inner f hf φ e).tendsto_slope_zero
    rw [integral_neg, htarget] at h
    convert h using 1
    ext t
    rw [shifted_pairing_identity inner f hf φ k t]
    simp [Complex.real_smul, e]
  apply le_of_tendsto (by simpa only [norm_neg] using hlim.norm)
  have hevent : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 ∧ |t| < δ := by
    filter_upwards [self_mem_nhdsWithin,
      (Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun ht => by simpa using ht⟩ :
        ∀ᶠ t : ℝ in 𝓝 0, |t| < δ).filter_mono nhdsWithin_le_nhds] with t ht htδ
    exact ⟨ht, htδ⟩
  filter_upwards [hevent] with t ht
  obtain ⟨hm, hb⟩ := hbound t ht.1 ht.2
  exact (integral_mul_test_bound inner _ hm φ).trans
    (mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).mpr ⟨hA, hb⟩)
      (Real.sqrt_nonneg _))

open KPContLocalEnergy.SobolevEnergyEstimates

private theorem dirs_length {n k : ℕ} (α : MultiIndex n k) :
    α.directions.length = α.degree := by
  simp [MultiIndex.directions, MultiIndex.degree, List.length_flatMap,
    ← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]

private theorem dirs_count {n k : ℕ} (α : MultiIndex n k) (i : Fin n) :
    α.directions.count i = (α.val i).val := by
  classical
  rw [MultiIndex.directions, List.count_flatMap,
    ← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]
  simp [Function.comp_def, List.count_replicate]

private theorem dirs_injective {n k : ℕ} :
    Function.Injective (MultiIndex.directions (n := n) (k := k)) := by
  intro α β h
  apply Subtype.ext
  funext i
  apply Fin.ext
  rw [← dirs_count, ← dirs_count, h]

 def low {n : ℕ} (α : MultiIndex n 2) (h : α.degree ≤ 1) : MultiIndex n 1 :=
  ⟨fun i => ⟨(α.val i).val, by
      have hi := Finset.single_le_sum (fun j _ => Nat.zero_le (α.val j).val) (Finset.mem_univ i)
      change (α.val i).val < 2
      change (α.val i).val ≤ α.degree at hi
      omega⟩, h⟩

private theorem low_inj {n : ℕ} : Function.Injective
    (fun α : {α : MultiIndex n 2 // α.degree ≤ 1} => low α.val α.property) := by
  intro α β h
  apply Subtype.ext
  apply Subtype.ext
  funext i
  apply Fin.ext
  exact congrArg (fun γ : MultiIndex n 1 => (γ.val i).val) h

 theorem pair_dirs {n : ℕ} (α : MultiIndex n 2) (h : ¬ α.degree ≤ 1) :
    ∃ j k : Fin n, α.directions = [j,k] := by
  have hd := α.property
  have hl : α.directions.length = 2 := by rw [dirs_length]; change α.degree ≤ 2 at hd; omega
  obtain ⟨j, l, he⟩ := List.exists_cons_of_length_pos (show 0 < α.directions.length by omega)
  have hl' : l.length = 1 := by rw [he] at hl; simpa using hl
  obtain ⟨k, hk⟩ := List.length_eq_one_iff.mp hl'
  exact ⟨j, k, by rw [he, hk]⟩

 def pair {n : ℕ} (α : {α : MultiIndex n 2 // ¬ α.degree ≤ 1}) : Fin n × Fin n :=
  ((pair_dirs α.val α.property).choose,
    (pair_dirs α.val α.property).choose_spec.choose)

private theorem pair_spec {n : ℕ} (α : {α : MultiIndex n 2 // ¬ α.degree ≤ 1}) :
    α.val.directions = [(pair α).1, (pair α).2] :=
  (pair_dirs α.val α.property).choose_spec.choose_spec

private theorem pair_inj {n : ℕ} : Function.Injective (@pair n) := by
  intro α β h
  apply Subtype.ext
  apply dirs_injective
  rw [pair_spec, pair_spec, h]

private theorem high_card {n : ℕ} :
    Fintype.card {α : MultiIndex n 2 // ¬ α.degree ≤ 1} ≤ n ^ 2 := by
  classical
  have h := Fintype.card_le_of_injective (@pair n) pair_inj
  simpa [pow_two] using h
private theorem recover_high {n : ℕ} (B : LocalBall n) (u : IntegerSobolev B 1)
    {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ (j k : Fin n) (φ : TestFunction B.toOpens ℂ ⊤),
      ‖∫ x in B.carrier, gradient u j x * coordinateDerivativeList [k] (fun y => φ y) x‖ ≤
        A * Real.sqrt (∫ x in B.carrier, ‖φ x‖ ^ 2))
    (α : MultiIndex n 2) (ha : ¬ α.degree ≤ 1) :
    ∃ v : BallL2 B, IsWeakDerivative B α (value u) v ∧ ‖v‖ ≤ A := by
  obtain ⟨j, k, hd⟩ := pair_dirs α ha
  apply RawRecovery.weak_derivative_of_integral_test_bound B α (value u) hA
  intro φ
  let ψ := RawRecovery.derivativeTest B [k] φ
  have hψ : ∀ x, ψ x = coordinateDerivativeList [k] (fun y => φ y) x :=
    RawRecovery.derivativeTest_eq B [k] φ
  have hu := u.weak_derivatives (firstIndex j) ψ
  have hdeg : (firstIndex j).degree = 1 := by
    simp only [MultiIndex.degree, firstIndex, apply_ite Fin.val, Fin.val_one, Fin.val_zero]
    simp
  have hl : (∫ x in B.carrier, value u x * coordinateDerivative α (fun y => φ y) x) =
      -(∫ x in B.carrier, gradient u j x * coordinateDerivativeList [k] (fun y => φ y) x) := by
    change (∫ x in B.carrier, value u x * coordinateDerivative α (fun y => φ y) x) = _
    rw [coordinateDerivative, hd]
    have he : (fun y => ψ y) = coordinateDerivativeList [k] (fun y => φ y) := funext hψ
    simpa only [coordinateDerivative, firstIndex_directions, hdeg, pow_one,
      neg_one_mul, he, coordinateDerivativeList, KPContLocalEnergy.SobolevEnergyEstimates.Raw.value,
      KPContLocalEnergy.SobolevEnergyEstimates.Raw.gradient, zeroIndex] using hu
  rw [hl, norm_neg]
  exact hb j k φ

private theorem restrict_normSq {n : ℕ} (inner outer : LocalBall n)
    (hsub : inner.carrier ⊆ outer.carrier) (u : IntegerSobolev outer 1) :
    ∃ w : IntegerSobolev inner 1,
      (∀ α, w.derivatives α =ᵐ[volume.restrict inner.carrier] u.derivatives α) ∧
      w.normSq ≤ u.normSq := by
  let w := KPContLocalEnergy.restrictSobolev hsub u
  refine ⟨w, fun α => KPContLocalEnergy.restrictBallL2_ae hsub _, ?_⟩
  apply Finset.sum_le_sum
  intro α _
  exact pow_le_pow_left₀ (norm_nonneg _) (KPContLocalEnergy.norm_restrictBallL2_le hsub _) 2

theorem assemble_second_weak_derivatives {n : ℕ} (inner outer : LocalBall n)
    (hsub : inner.carrier ⊆ outer.carrier) (u : IntegerSobolev outer 1)
    (A : ℝ) (hA : 0 ≤ A)
    (hpair : ∀ (j k : Fin n) (φ : TestFunction inner.toOpens ℂ ⊤),
      ‖∫ x in inner.carrier,
        gradient u j x * coordinateDerivativeList [k] (fun y => φ y) x‖ ≤
          A * Real.sqrt (∫ x in inner.carrier, ‖φ x‖ ^ 2)) :
    ∃ v : IntegerSobolev inner 2,
      (∀ᵐ x ∂volume.restrict inner.carrier, value v x = value u x) ∧
      v.normSq ≤ u.normSq + (n : ℝ) ^ 2 * A ^ 2 := by
  classical
  obtain ⟨w, hw, hwn⟩ := restrict_normSq inner outer hsub u
  have hb : ∀ (j k : Fin n) (φ : TestFunction inner.toOpens ℂ ⊤),
      ‖∫ x in inner.carrier, gradient w j x * coordinateDerivativeList [k] (fun y => φ y) x‖ ≤
        A * Real.sqrt (∫ x in inner.carrier, ‖φ x‖ ^ 2) := by
    intro j k φ
    have he : (∫ x in inner.carrier, gradient w j x * coordinateDerivativeList [k] (fun y => φ y) x) =
        ∫ x in inner.carrier, gradient u j x * coordinateDerivativeList [k] (fun y => φ y) x := by
      apply integral_congr_ae
      filter_upwards [hw (firstIndex j)] with x hx
      change w.derivatives (firstIndex j) x * _ = u.derivatives (firstIndex j) x * _
      rw [hx]
    rw [he]
    exact hpair j k φ
  have hr := fun α ha => recover_high inner w hA hb α ha
  let d : MultiIndex n 2 → BallL2 inner := fun α =>
    if h : α.degree ≤ 1 then w.derivatives (low α h) else (hr α h).choose
  have dz : d (zeroIndex n 2) = value w := by
    dsimp [d]
    rw [dif_pos (by simp [zeroIndex, MultiIndex.degree])]
    rfl
  have dw : ∀ α, IsWeakDerivative inner α (value w) (d α) := by
    intro α
    dsimp [d]
    split_ifs with h
    · have he := w.weak_derivatives (low α h)
      exact he
    · exact (hr α h).choose_spec.1
  let v : IntegerSobolev inner 2 := ⟨d, by intro α; rw [show
      (⟨fun _ => 0, by simp⟩ : MultiIndex n 2) = zeroIndex n 2 from rfl, dz]; exact dw α⟩
  refine ⟨v, ?_, ?_⟩
  · change d (zeroIndex n 2) =ᵐ[volume.restrict inner.carrier] value u
    rw [dz]
    exact hw (zeroIndex n 1)
  · have hl : (∑ α : {α : MultiIndex n 2 // α.degree ≤ 1}, ‖d α.val‖ ^ 2) ≤ w.normSq := by
      apply Finset.sum_le_sum_of_injOn (fun α => low α.val α.property)
      · exact low_inj.injOn
      · exact Finset.subset_univ _
      · intro α _
        simp only [d, dif_pos α.property]
        exact le_rfl
      · intro α _ _
        exact sq_nonneg _
    have hh : (∑ α : {α : MultiIndex n 2 // ¬ α.degree ≤ 1}, ‖d α.val‖ ^ 2) ≤
        (n : ℝ) ^ 2 * A ^ 2 := by
      calc
        _ ≤ ∑ _α : {α : MultiIndex n 2 // ¬ α.degree ≤ 1}, A ^ 2 := by
          apply Finset.sum_le_sum
          intro α _
          simp only [d, dif_neg α.property]
          exact pow_le_pow_left₀ (norm_nonneg _) (hr α.val α.property).choose_spec.2 2
        _ = (Fintype.card {α : MultiIndex n 2 // ¬ α.degree ≤ 1} : ℝ) * A ^ 2 := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast high_card (n := n)) (sq_nonneg _)
    change (∑ α, ‖d α‖ ^ 2) ≤ _
    rw [← Fintype.sum_subtype_add_sum_subtype (fun α : MultiIndex n 2 => α.degree ≤ 1)]
    exact add_le_add (hl.trans hwn) hh

end DedekindZetaZeroFree.WeakH2

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.EllipticRegularity.DifferenceQuotientH2Estimates
section






noncomputable section

namespace DedekindZetaZeroFree.KPContLocalDifference

open KPContLocalNorm KPContLocalEnergy

def BoundedFirstDerivatives {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : Coefficients B cρ Cρ κ Λ) (L : ℝ) : Prop :=
  ∀ x ∈ B.carrier, ∀ i j k : Fin n,
    ‖fderiv ℝ (fun y => D.density y * D.matrix y i j) x
      (EuclideanSpace.single k 1)‖ ≤ L

def WeakH2Estimate {n : ℕ} (inner outer : LocalBall n)
    {cρ Cρ κ Λ : ℝ} (D : Coefficients outer cρ Cρ κ Λ) (M C : ℝ) : Prop :=
  ∀ (z : ℂ), ‖z‖ ≤ M → ∀ (u : IntegerSobolev outer 1) (h : BallL2 outer),
    WeakEquation D z u h → ∃ v : IntegerSobolev inner 2,
      Represents v (fun x => value u x) ∧
      v.sobolevNorm ≤ C * (u.sobolevNorm + ‖h‖)

end DedekindZetaZeroFree.KPContLocalDifference

namespace DedekindZetaZeroFree

open KPContLocalNorm KPContLocalEnergy KPContLocalDifference

theorem kp_cont_local_difference_h2 (n : ℕ) (hn : 0 < n)
    (r R cρ Cρ κ Λ L M : ℝ) (hr : 0 < r) (hrR : r < R)
    (hcρ : 0 < cρ) (hκ : 0 < κ) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (inner outer : LocalBall n),
      inner.center = outer.center → inner.radius = r → outer.radius = R →
      ∀ D : Coefficients outer cρ Cρ κ Λ,
        BoundedFirstDerivatives D L → WeakH2Estimate inner outer D M C := by
  classical
  obtain ⟨K, hK, hest⟩ := WeakH2.coercive_difference_estimate n hn
    r R cρ Cρ κ Λ L M hr hrR hcρ hκ hL hM
  refine ⟨Real.sqrt (1 + (n : ℝ) ^ 2 * K ^ 2), by positivity, ?_⟩
  intro inner outer hc hir hor D hD z hz u h heq
  let mid : LocalBall n := ⟨hn, outer.center, (r + R) / 2, by linarith⟩
  have hgap : inner.radius < outer.radius := by rw [hir, hor]; exact hrR
  have hsub : inner.carrier ⊆ outer.carrier := by
    rw [LocalBall.carrier, LocalBall.carrier, hc]
    exact Metric.ball_subset_ball hgap.le
  have hsm : inner.carrier ⊆ mid.carrier := by
    change Metric.ball inner.center inner.radius ⊆ Metric.ball outer.center ((r + R) / 2)
    rw [hc, hir]
    exact Metric.ball_subset_ball (by linarith)
  obtain ⟨η, hηone, hη⟩ := hest inner mid outer hc rfl hir rfl hor
  let Dr : KPContLocalEnergy.SobolevEnergyEstimates.Raw.Coefficients outer cρ Cρ κ Λ :=
    { density := D.density
      matrix := D.matrix
      density_smooth := D.density_smooth
      matrix_smooth := D.matrix_smooth
      density_bounds := D.density_bounds
      symmetric := D.symmetric
      ellipticity := D.ellipticity
      upper_bound := D.upper_bound }
  let A : ℝ := K * (u.sobolevNorm + ‖h‖)
  have hA : 0 ≤ A := by dsimp [A, IntegerSobolev.sobolevNorm]; positivity
  have hpair := fun j k => WeakH2.difference_bound_to_test_pairing inner outer hc hgap
    (gradient u j) k ((R - r) / 8) A (by linarith) hA
  have hbound : ∀ (j k : Fin n) (t : ℝ), t ≠ 0 → |t| < (R - r) / 8 →
      MeasureTheory.MemLp (WeakH2.differenceQuotient k t (WeakH2.zeroExtension (gradient u j)))
        2 (MeasureTheory.volume.restrict inner.carrier) ∧
      (∫ x in inner.carrier, ‖WeakH2.differenceQuotient k t
        (WeakH2.zeroExtension (gradient u j)) x‖ ^ 2) ≤ A ^ 2 := by
    intro j k t ht hts
    obtain ⟨hm, hb⟩ := hη Dr hD z hz u h heq k t ht hts
    change (∀ j : Fin n, MeasureTheory.MemLp (fun x => (η x : ℂ) *
      WeakH2.differenceQuotient k t (WeakH2.zeroExtension (gradient u j)) x)
      2 (MeasureTheory.volume.restrict mid.carrier)) at hm
    change (∑ j : Fin n, ∫ x in mid.carrier, ‖(η x : ℂ) *
      WeakH2.differenceQuotient k t (WeakH2.zeroExtension (gradient u j)) x‖ ^ 2)
      ≤ K ^ 2 * (u.sobolevNorm + ‖h‖) ^ 2 at hb
    let f := fun x => (η x : ℂ) * WeakH2.differenceQuotient k t
      (WeakH2.zeroExtension (gradient u j)) x
    have hfe : f =ᵐ[MeasureTheory.volume.restrict inner.carrier]
        WeakH2.differenceQuotient k t (WeakH2.zeroExtension (gradient u j)) := by
      filter_upwards [MeasureTheory.ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      simp [f, hηone x hx]
    refine ⟨((hm j).mono_measure (MeasureTheory.Measure.restrict_mono hsm le_rfl)).ae_eq hfe, ?_⟩
    have hfi : (∫ x in inner.carrier, ‖f x‖ ^ 2) =
        ∫ x in inner.carrier, ‖WeakH2.differenceQuotient k t
          (WeakH2.zeroExtension (gradient u j)) x‖ ^ 2 :=
      MeasureTheory.integral_congr_ae (hfe.fun_comp (fun z : ℂ => ‖z‖ ^ 2))
    rw [← hfi]
    calc
      _ ≤ ∫ x in mid.carrier, ‖f x‖ ^ 2 := by
        have hi : MeasureTheory.IntegrableOn (fun x => ‖f x‖ ^ 2) mid.carrier
            MeasureTheory.volume := (hm j).integrable_norm_pow (by decide)
        exact MeasureTheory.setIntegral_mono_set hi
          (Filter.Eventually.of_forall fun x => sq_nonneg _) (Filter.Eventually.of_forall hsm)
      _ ≤ ∑ i : Fin n, ∫ x in mid.carrier,
          ‖(η x : ℂ) * WeakH2.differenceQuotient k t
            (WeakH2.zeroExtension (gradient u i)) x‖ ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin n => ∫ x in mid.carrier,
          ‖(η x : ℂ) * WeakH2.differenceQuotient k t
            (WeakH2.zeroExtension (gradient u i)) x‖ ^ 2)
          (fun i _ => MeasureTheory.integral_nonneg (fun x => sq_nonneg _))
          (Finset.mem_univ j)
      _ ≤ A ^ 2 := by simpa only [A, mul_pow] using hb
  obtain ⟨v, hv, hvn⟩ := WeakH2.assemble_second_weak_derivatives inner outer hsub u A hA
    (fun j k => hpair j k (hbound j k))
  refine ⟨v, hv, ?_⟩
  have hu0 : 0 ≤ u.sobolevNorm := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v.sobolevNorm := Real.sqrt_nonneg _
  have hs : 0 ≤ 1 + (n : ℝ) ^ 2 * K ^ 2 := by positivity
  apply (sq_le_sq₀ hv0 (mul_nonneg (Real.sqrt_nonneg _) (by positivity))).mp
  rw [v.sobolevNorm_sq, mul_pow, Real.sq_sqrt hs]
  have hu := u.sobolevNorm_sq
  have hsq : u.normSq ≤ (u.sobolevNorm + ‖h‖) ^ 2 := by nlinarith [norm_nonneg h]
  calc
    v.normSq ≤ u.normSq + (n : ℝ) ^ 2 * A ^ 2 := hvn
    _ ≤ (u.sobolevNorm + ‖h‖) ^ 2 + (n : ℝ) ^ 2 * A ^ 2 := add_le_add hsq le_rfl
    _ = (1 + (n : ℝ) ^ 2 * K ^ 2) * (u.sobolevNorm + ‖h‖) ^ 2 := by dsimp [A]; ring

end DedekindZetaZeroFree

noncomputable section
open MeasureTheory
namespace DedekindZetaZeroFree.KPContLocalDifference.WeakRecovery
 theorem bounded_range_extension {T E : Type*} [AddCommGroup T] [Module ℂ T]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : T →ₗ[ℂ] E) (f : T →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ t, ‖f t‖ ≤ C * ‖e t‖) :
    ∃ g : E →L[ℂ] ℂ, (∀ t, g (e t) = f t) ∧ ‖g‖ ≤ C := by
  classical
  have hker : e.ker ≤ f.ker := by
    intro t ht
    apply LinearMap.mem_ker.mpr
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa only [LinearMap.mem_ker.mp ht, norm_zero, mul_zero] using hf t
  let fq := e.ker.liftQ f hker
  let fr : e.range →ₗ[ℂ] ℂ := fq.comp e.quotKerEquivRange.symm.toLinearMap
  have hfr : ∀ t, fr (e.rangeRestrict t) = f t := by
    intro t
    change (e.ker.liftQ f hker) (e.quotKerEquivRange.symm ⟨e t, _⟩) = f t
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hb : ∀ y : e.range, ‖fr y‖ ≤ C * ‖y‖ := by
    intro y
    obtain ⟨t, ht⟩ := y.property
    have he : e.rangeRestrict t = y := Subtype.ext ht
    rw [← he, hfr]
    exact hf t
  let fc : e.range →L[ℂ] ℂ := fr.mkContinuous C hb
  obtain ⟨g, hg, hgnorm⟩ := exists_extension_norm_eq e.range fc
  refine ⟨g, ?_, ?_⟩
  · intro t
    exact (hg (e.rangeRestrict t)).trans (hfr t)
  · rw [hgnorm]
    exact LinearMap.mkContinuous_norm_le _ hC hb
open KPContLocalNorm

 def testL2 {n : ℕ} (B : LocalBall n) :
    TestFunction B.toOpens ℂ ⊤ →ₗ[ℂ] BallL2 B where
  toFun φ := (φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport).toLp φ
  map_add' φ ψ := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp
        ((φ + ψ).continuous.memLp_of_hasCompactSupport (p := 2) (φ + ψ).hasCompactSupport),
      Lp.coeFn_add
        ((φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport).toLp φ)
        ((ψ.continuous.memLp_of_hasCompactSupport (p := 2) ψ.hasCompactSupport).toLp ψ),
      MemLp.coeFn_toLp
        (φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport),
      MemLp.coeFn_toLp
        (ψ.continuous.memLp_of_hasCompactSupport (p := 2) ψ.hasCompactSupport)] with x h h' hφ hψ
    rw [h, h']
    change φ x + ψ x = _ + _
    rw [hφ, hψ]
  map_smul' c φ := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp
        ((c • φ).continuous.memLp_of_hasCompactSupport (p := 2) (c • φ).hasCompactSupport),
      Lp.coeFn_smul c
        ((φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport).toLp φ),
      MemLp.coeFn_toLp
        (φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport)] with x h h' hφ
    simp only [RingHom.id_apply]
    rw [h, h']
    change c • φ x = c • _
    rw [hφ]

 theorem testL2_ae {n : ℕ} (B : LocalBall n) (φ : TestFunction B.toOpens ℂ ⊤) :
    testL2 B φ =ᵐ[volume.restrict B.carrier] φ :=
    MemLp.coeFn_toLp (φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport)

 def derivativeTest {n : ℕ} (B : LocalBall n) : List (Fin n) →
    TestFunction B.toOpens ℂ ⊤ →L[ℂ] TestFunction B.toOpens ℂ ⊤
  | [] => ContinuousLinearMap.id ℂ _
  | i :: is => (TestFunction.lineDerivCLM ℂ (EuclideanSpace.single i 1)).comp
      (derivativeTest B is)

 theorem derivativeTest_eq {n : ℕ} (B : LocalBall n) (is : List (Fin n))
    (φ : TestFunction B.toOpens ℂ ⊤) (x : Space n) :
    derivativeTest B is φ x = coordinateDerivativeList is (fun y => φ y) x := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
    simp only [derivativeTest, ContinuousLinearMap.comp_apply]
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le _ (by simp)]
    change fderiv ℝ (fun y => derivativeTest B is φ y) x _ = _
    rw [show (fun y => derivativeTest B is φ y) = coordinateDerivativeList is (fun y => φ y)
      from funext ih]
    rfl

 theorem norm_star_L2 {n : ℕ} (B : LocalBall n) (u : BallL2 B) : ‖star u‖ = ‖u‖ := by
  simp only [Lp.norm_def]
  congr 1
  exact (eLpNorm_congr_ae (Lp.coeFn_star u)).trans (by simp)

 theorem integral_mul_eq_inner {n : ℕ} (B : LocalBall n) (u : BallL2 B)
    (φ : TestFunction B.toOpens ℂ ⊤) :
    (∫ x in B.carrier, u x * φ x) = inner ℂ (star u) (testL2 B φ) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star u, testL2_ae B φ] with x hu hφ
  simp [hu, hφ, RCLike.inner_apply, mul_comm]

 theorem weak_derivative_of_test_bound {n k : ℕ} (B : LocalBall n)
    (α : MultiIndex n k) (u : BallL2 B) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ φ : TestFunction B.toOpens ℂ ⊤,
      ‖∫ x in B.carrier, u x * coordinateDerivative α (fun y => φ y) x‖ ≤
        C * ‖testL2 B φ‖) :
    ∃ v : BallL2 B, IsWeakDerivative B α u v ∧ ‖v‖ ≤ C := by
  let f : TestFunction B.toOpens ℂ ⊤ →ₗ[ℂ] ℂ :=
    ((innerSL ℂ (star u)).toLinearMap.comp (testL2 B)).comp
      (derivativeTest B α.directions).toLinearMap
  have hf : ∀ φ, f φ =
      ∫ x in B.carrier, u x * coordinateDerivative α (fun y => φ y) x := by
    intro φ
    change inner ℂ (star u) (testL2 B (derivativeTest B α.directions φ)) = _
    rw [← integral_mul_eq_inner]
    simp only [derivativeTest_eq, coordinateDerivative]
  obtain ⟨g, hg, hgnorm⟩ := bounded_range_extension (testL2 B) f hC
    (by intro φ; rw [hf]; exact hb φ)
  let w : BallL2 B := (InnerProductSpace.toDual ℂ (BallL2 B)).symm g
  let v : BallL2 B := ((-1 : ℂ) ^ α.degree) • star w
  refine ⟨v, ?_, ?_⟩
  · intro φ
    rw [← hf φ, ← hg φ]
    have hw : g (testL2 B φ) = ∫ x in B.carrier, star w x * φ x := by
      rw [integral_mul_eq_inner, star_star]
      exact (InnerProductSpace.toDual_symm_apply).symm
    rw [hw]
    change _ = (-1 : ℂ) ^ α.degree *
      (∫ x in B.carrier, (((-1 : ℂ) ^ α.degree) • star w : BallL2 B) x * φ x)
    have heq : (∫ x in B.carrier, (((-1 : ℂ) ^ α.degree) • star w : BallL2 B) x * φ x) =
        (-1 : ℂ) ^ α.degree * (∫ x in B.carrier, star w x * φ x) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul ((-1 : ℂ) ^ α.degree) (star w)] with x hx
      simp only [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [heq, ← mul_assoc, ← mul_pow]
    simp
  · calc
      ‖v‖ = ‖w‖ := by
        rw [norm_smul, norm_star_L2, norm_pow]
        simp
      _ = ‖g‖ := (InnerProductSpace.toDual ℂ (BallL2 B)).symm.norm_map g
      _ ≤ C := hgnorm

end DedekindZetaZeroFree.KPContLocalDifference.WeakRecovery

noncomputable section
namespace DedekindZetaZeroFree.KPContLocalDifference.WeakRecovery
open MeasureTheory KPContLocalNorm Filter Topology
 theorem weak_derivative_of_bounded_pairing_limit {n k : ℕ} (B : LocalBall n)
    (α : MultiIndex n k) (u : BallL2 B) {C : ℝ} (hC : 0 ≤ C)
    {ι : Type*} (l : Filter ι) [l.NeBot] (w : ι → BallL2 B)
    (hw : ∀ᶠ t in l, ‖w t‖ ≤ C)
    (hlim : ∀ φ : TestFunction B.toOpens ℂ ⊤,
      Tendsto (fun t => ∫ x in B.carrier, w t x * φ x) l
        (𝓝 (∫ x in B.carrier, u x * coordinateDerivative α (fun y => φ y) x))) :
    ∃ v : BallL2 B, IsWeakDerivative B α u v ∧ ‖v‖ ≤ C := by
  apply weak_derivative_of_test_bound B α u hC
  intro φ
  apply le_of_tendsto (hlim φ).norm
  filter_upwards [hw] with t ht
  rw [integral_mul_eq_inner]
  calc
    ‖inner ℂ (star (w t)) (testL2 B φ)‖ ≤ ‖star (w t)‖ * ‖testL2 B φ‖ :=
      norm_inner_le_norm _ _
    _ = ‖w t‖ * ‖testL2 B φ‖ := by rw [norm_star_L2]
    _ ≤ C * ‖testL2 B φ‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
end DedekindZetaZeroFree.KPContLocalDifference.WeakRecovery

end
end
end

end

-- Begin source: DedekindZetaZeroFree.Analysis.EllipticEquations.Regularity.MultiIndexCommutatorPairing
section






noncomputable section
namespace DedekindZetaZeroFree.WeakJets.Raw
open MeasureTheory KPContLocalNorm
open scoped Topology

def commutatorSource {n r : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : KPContLocalEnergy.SobolevEnergyEstimates.Raw.Coefficients B cρ Cρ κ Λ)
    (z : ℂ) (u : IntegerSobolev B (r + 1)) (h : IntegerSobolev B r)
    (α : MultiIndex n r) : Space n → ℂ := by
  classical
  let below := Finset.univ.filter (fun β : MultiIndex n r => ∀ i, counts β i ≤ counts α i)
  let positive := below.filter (fun β => 0 < β.degree)
  let ρ : Space n → ℂ := fun x => (D.density x : ℂ)
  let b (i j : Fin n) : Space n → ℂ := fun x => ((D.density x * D.matrix x i j : ℝ) : ℂ)
  exact fun x => (ρ x)⁻¹ *
    ((∑ β ∈ below, (multiChoose α β : ℂ) * coefficientJet (counts β) ρ x *
        jet h (counts α - counts β) x) +
     z * (∑ β ∈ positive, (multiChoose α β : ℂ) * coefficientJet (counts β) ρ x *
        jet u (counts α - counts β) x) +
     ∑ i, ∑ j, ∑ β ∈ positive, (multiChoose α β : ℂ) *
       (coefficientJet (counts β + unitCount i) (b i j) x *
          jet u (counts α - counts β + unitCount j) x +
        coefficientJet (counts β) (b i j) x *
          jet u (counts α - counts β + unitCount i + unitCount j) x))

 theorem commutatorSource_zero {n r : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : KPContLocalEnergy.SobolevEnergyEstimates.Raw.Coefficients B cρ Cρ κ Λ)
    (hcρ : 0 < cρ) (z : ℂ) (u : IntegerSobolev B (r + 1)) (h : IntegerSobolev B r)
    (x : Space n) (hx : x ∈ B.carrier) :
    commutatorSource D z u h (KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex n r) x =
      KPContLocalEnergy.SobolevEnergyEstimates.Raw.value h x := by
  classical
  have hρ : (D.density x : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (hcρ.trans_le (D.density_bounds x hx).1)
  have hp : (Finset.univ.filter (fun β : MultiIndex n r => ∀ i, counts β i ≤ 0)).filter
      (fun β => 0 < β.degree) = ∅ := by
    rw [below_zero]
    simp [zero_degree]
  have hb : Finset.univ.filter (fun β : MultiIndex n r => ∀ i,
      counts β i ≤ counts (KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex n r) i) =
      {KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex n r} := below_zero
  have hp' : (Finset.univ.filter (fun β : MultiIndex n r => ∀ i,
      counts β i ≤ counts (KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex n r) i)).filter
      (fun β => 0 < β.degree) = ∅ := hp
  simp only [commutatorSource, hp', hb, Finset.sum_empty, mul_zero,
    Finset.sum_const_zero, add_zero, Finset.sum_singleton]
  have hs : ({KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex n r} : Finset (MultiIndex n r)).filter
      (fun β => 0 < β.degree) = ∅ := by
    simp [zero_degree]
  rw [hs]
  simp only [Finset.sum_empty, mul_zero, Finset.sum_const_zero, add_zero,
    multiChoose, counts_zero, Pi.zero_apply, Nat.choose_zero_right,
    Finset.prod_const_one, Nat.cast_one, one_mul, coefficientJet_zero,
    sub_self, jet_zero]
  have hzero : (0 - 0 : Counts n) = 0 := by funext i; rfl
  rw [hzero, jet_zero]
  exact inv_mul_cancel_left₀ hρ _

private theorem counts_first {n : ℕ} (i : Fin n) :
    counts (KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex i) = unitCount i := by
  classical
  funext j
  by_cases hji : j = i <;> simp [counts, KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex, unitCount, hji]

theorem coordinateDerivativeList_star {n : ℕ} (l : List (Fin n)) (f : Space n → ℂ) :
    coordinateDerivativeList l (fun x => star (f x)) =
      fun x => star (coordinateDerivativeList l f x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
      funext x
      simp only [coordinateDerivativeList, ih, fderiv_star,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, starL'_apply]

private theorem density_smooth {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : KPContLocalEnergy.SobolevEnergyEstimates.Raw.Coefficients B cρ Cρ κ Λ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (D.density x : ℂ)) B.carrier :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn D.density_smooth

private theorem flux_smooth {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : KPContLocalEnergy.SobolevEnergyEstimates.Raw.Coefficients B cρ Cρ κ Λ) (i j : Fin n) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => ((D.density x * D.matrix x i j : ℝ) : ℂ)) B.carrier :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn (D.density_smooth.mul (D.matrix_smooth i j))

theorem differentiated_pairing_shifted {n r : ℕ} {B : LocalBall n}
    {cρ Cρ κ Λ : ℝ}
    (D : KPContLocalEnergy.SobolevEnergyEstimates.Raw.Coefficients B cρ Cρ κ Λ) (z : ℂ)
    (u₁ : IntegerSobolev B 1) (u : IntegerSobolev B (r + 1))
    (h : IntegerSobolev B r)
    (hu : KPContLocalEnergy.SobolevEnergyEstimates.Raw.Represents u
      (fun x => KPContLocalEnergy.SobolevEnergyEstimates.Raw.value u₁ x))
    (heq : KPContLocalEnergy.SobolevEnergyEstimates.Raw.WeakEquation D z u₁
      (KPContLocalEnergy.SobolevEnergyEstimates.Raw.value h))
    (α : MultiIndex n r) (φ : TestFunction B.toOpens ℂ ⊤) :
    (∑ i, ∑ j, ∫ x in B.carrier,
      ((D.density x * D.matrix x i j : ℝ) : ℂ) * jet u (unitCount j) x *
        coordinateDerivative α (coordinateDerivativeList [i] (fun y => star (φ y))) x) -
      z * (∫ x in B.carrier, (D.density x : ℂ) * jet u 0 x *
        coordinateDerivative α (fun y => star (φ y)) x) =
      ∫ x in B.carrier, (D.density x : ℂ) * jet h 0 x *
        coordinateDerivative α (fun y => star (φ y)) x := by
  classical
  have hj (j : Fin n) : jet u (unitCount j) = KPContLocalEnergy.SobolevEnergyEstimates.Raw.gradient u₁ j := by
    rw [← counts_first]
    exact (jet_unique_of_represents u u₁ hu _ (by
      exact (KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex j).property.trans (by omega))
      (KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex j).property).trans (jet_index u₁ _)
  let ψ := coordinateDerivativeTest α φ
  have htest (i : Fin n) :
      (fun x => star (coordinateDerivativeList [i] (fun y => ψ y) x)) =
        coordinateDerivative α (coordinateDerivativeList [i] (fun y => star (φ y))) := by
    change (fun x => star (coordinateDerivativeList [i] (coordinateDerivative α (fun y => φ y)) x)) = _
    rw [← coordinateDerivative_comm_first α i φ.contDiff]
    rw [coordinateDerivative, ← coordinateDerivativeList_star α.directions,
      ← coordinateDerivativeList_star [i]]
    rfl
  have htest0 : (fun x => star (ψ x)) = coordinateDerivative α (fun y => star (φ y)) := by
    exact (coordinateDerivativeList_star α.directions (fun y => φ y)).symm
  have hw := heq ψ
  have hv : (∫ x in B.carrier, (D.density x : ℂ) * KPContLocalEnergy.SobolevEnergyEstimates.Raw.value u₁ x * star (ψ x)) =
      ∫ x in B.carrier, (D.density x : ℂ) * jet u 0 x * star (ψ x) := by
    rw [jet_zero]
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [hx]
  rw [hv] at hw
  have hi (i j : Fin n) : Integrable (fun x =>
      ((D.density x * D.matrix x i j : ℝ) : ℂ) * jet u (unitCount j) x *
        star (coordinateDerivativeList [i] (fun y => ψ y) x)) (volume.restrict B.carrier) := by
    let χ : TestFunction B.toOpens ℂ ⊤ := conjugateTest
      (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) ψ)
    have hχ : (fun x => χ x) = fun x => star (coordinateDerivativeList [i] (fun y => ψ y) x) := by
      funext x
      simp only [χ, conjugateTest_apply]
      rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le _ (by simp)]
      rfl
    simpa only [hχ] using smooth_jet_test_integrable u (unitCount j) (flux_smooth D i j) χ
  have hf : (∫ x in B.carrier, (D.density x : ℂ) *
      ∑ i, ∑ j, (D.matrix x i j : ℂ) * KPContLocalEnergy.SobolevEnergyEstimates.Raw.gradient u₁ j x *
        star (coordinateDerivativeList [i] (fun y => ψ y) x)) =
      ∑ i, ∑ j, ∫ x in B.carrier,
        ((D.density x * D.matrix x i j : ℝ) : ℂ) * jet u (unitCount j) x *
          star (coordinateDerivativeList [i] (fun y => ψ y) x) := by
    simp only [← hj, Finset.mul_sum, ← mul_assoc, ← Complex.ofReal_mul]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    apply Finset.sum_congr rfl
    intro i _
    exact integral_finsetSum _ (fun j _ => hi i j)
  rw [hf] at hw
  have ht (i : Fin n) (x : Space n) := congrFun (htest i) x
  have ht0 (x : Space n) := congrFun htest0 x
  simpa only [ht, ht0, jet_zero] using hw

theorem differentiated_pairing_collected {n r : ℕ} {B : LocalBall n}
    {cρ Cρ κ Λ : ℝ}
    (hproduct : WeakProductRule B (r + 1)) (hproductSource : WeakProductRule B r)
    (D : KPContLocalEnergy.SobolevEnergyEstimates.Raw.Coefficients B cρ Cρ κ Λ) (z : ℂ)
    (u₁ : IntegerSobolev B 1) (u : IntegerSobolev B (r + 1)) (h : IntegerSobolev B r)
    (hu : KPContLocalEnergy.SobolevEnergyEstimates.Raw.Represents u
      (fun x => KPContLocalEnergy.SobolevEnergyEstimates.Raw.value u₁ x))
    (heq : KPContLocalEnergy.SobolevEnergyEstimates.Raw.WeakEquation D z u₁
      (KPContLocalEnergy.SobolevEnergyEstimates.Raw.value h))
    (α : MultiIndex n r) (φ : TestFunction B.toOpens ℂ ⊤) :
    (∑ i, ∑ j, ∫ x in B.carrier,
      (∑ β ∈ Finset.univ.filter (fun β : MultiIndex n r => ∀ q, counts β q ≤ counts α q),
        (multiChoose α β : ℂ) *
          coefficientJet (counts β) (fun y => ((D.density y * D.matrix y i j : ℝ) : ℂ)) x *
          jet u (unitCount j + counts α - counts β) x) *
            star (coordinateDerivativeList [i] (fun y => φ y) x)) -
      z * (∫ x in B.carrier,
        (∑ β ∈ Finset.univ.filter (fun β : MultiIndex n r => ∀ q, counts β q ≤ counts α q),
          (multiChoose α β : ℂ) * coefficientJet (counts β) (fun y => (D.density y : ℂ)) x *
            jet u (counts α - counts β) x) * star (φ x)) =
      ∫ x in B.carrier,
        (∑ β ∈ Finset.univ.filter (fun β : MultiIndex n r => ∀ q, counts β q ≤ counts α q),
          (multiChoose α β : ℂ) * coefficientJet (counts β) (fun y => (D.density y : ℂ)) x *
            jet h (counts α - counts β) x) * star (φ x) := by
  classical
  have hw := differentiated_pairing_shifted D z u₁ u h hu heq α φ
  have hb (j : Fin n) : (∑ i, (unitCount j + counts α) i) ≤ r + 1 := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    have hs : (∑ i, unitCount j i) = 1 := by simp [unitCount]
    rw [hs]
    have hd : (∑ i, counts α i) ≤ r := α.property
    omega
  have hf (i j : Fin n) :
      (∫ x in B.carrier, ((D.density x * D.matrix x i j : ℝ) : ℂ) * jet u (unitCount j) x *
        coordinateDerivative α (coordinateDerivativeList [i] (fun y => star (φ y))) x) =
      (-1 : ℂ) ^ α.degree * (∫ x in B.carrier,
        (∑ β ∈ Finset.univ.filter (fun β : MultiIndex n r => ∀ q, counts β q ≤ counts α q),
          (multiChoose α β : ℂ) *
            coefficientJet (counts β) (fun y => ((D.density y * D.matrix y i j : ℝ) : ℂ)) x *
              jet u (unitCount j + counts α - counts β) x) *
                star (coordinateDerivativeList [i] (fun y => φ y) x)) := by
    let ψ : TestFunction B.toOpens ℂ ⊤ := conjugateTest
      (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ)
    have hψ : (fun x => ψ x) = coordinateDerivativeList [i] (fun y => star (φ y)) := by
      rw [coordinateDerivativeList_star]
      funext x
      simp only [ψ, conjugateTest_apply]
      rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le _ (by simp)]
      rfl
    have ht := hproduct u (unitCount j) r α (hb j) _ (flux_smooth D i j) ψ
    simpa only [hψ, coordinateDerivativeList_star] using ht
  have hd := hproduct u (0 : Counts n) r α
    (by simpa only [zero_add, counts, Nat.succ_eq_add_one] using α.property.trans (Nat.le_succ r))
    _ (density_smooth D) (conjugateTest φ)
  have hh := hproductSource h (0 : Counts n) r α
    (by simpa only [zero_add, counts] using α.property) _ (density_smooth D) (conjugateTest φ)
  simp only [conjugateTest_apply, zero_add] at hd hh
  simp_rw [hf, hd, hh] at hw
  simp only [← Finset.mul_sum] at hw
  apply mul_left_cancel₀ (pow_ne_zero α.degree (by norm_num : (-1 : ℂ) ≠ 0))
  linear_combination hw

theorem positive_flux_pairing {n r : ℕ} {B : LocalBall n}
    {cρ Cρ κ Λ : ℝ}
    (D : KPContLocalEnergy.SobolevEnergyEstimates.Raw.Coefficients B cρ Cρ κ Λ)
    (u : IntegerSobolev B (r + 1)) (α β : MultiIndex n r)
    (hβα : ∀ q, counts β q ≤ counts α q) (hβ : 0 < β.degree)
    (i j : Fin n) (φ : TestFunction B.toOpens ℂ ⊤) :
    (∫ x in B.carrier,
      coefficientJet (counts β) (fun y => ((D.density y * D.matrix y i j : ℝ) : ℂ)) x *
        jet u (counts α - counts β + unitCount j) x *
          star (coordinateDerivativeList [i] (fun y => φ y) x)) =
      -(∫ x in B.carrier,
        (coefficientJet (counts β + unitCount i)
            (fun y => ((D.density y * D.matrix y i j : ℝ) : ℂ)) x *
            jet u (counts α - counts β + unitCount j) x +
          coefficientJet (counts β) (fun y => ((D.density y * D.matrix y i j : ℝ) : ℂ)) x *
            jet u (counts α - counts β + unitCount i + unitCount j) x) * star (φ x)) := by
  classical
  have hb : (∑ q, (counts α - counts β + unitCount j + unitCount i) q) ≤ r + 1 := by
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib]
    have hi : (∑ q, unitCount i q) = 1 := by simp [unitCount]
    have hj : (∑ q, unitCount j q) = 1 := by simp [unitCount]
    rw [hi, hj, Finset.sum_tsub_distrib _ (fun q _ => hβα q)]
    have ha : (∑ q, counts α q) ≤ r := α.property
    change 0 < ∑ q, counts β q at hβ
    have hle : (∑ q, counts β q) ≤ ∑ q, counts α q := Finset.sum_le_sum (fun q _ => hβα q)
    omega
  have hs := coefficientJet_smooth_on (counts β) (flux_smooth D i j)
  have hw := weak_product_rule_first u (counts α - counts β + unitCount j) i hb hs (conjugateTest φ)
  simp only [conjugateTest_apply, coordinateDerivativeList_star] at hw
  rw [hw]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  rw [← coefficientJet_add_unit_on (counts β) i (flux_smooth D i j) hx]
  have hc : counts α - counts β + unitCount j + unitCount i =
      counts α - counts β + unitCount i + unitCount j := by ac_rfl
  rw [hc]

theorem sum_below_split_zero {n r : ℕ} (α : MultiIndex n r)
    (f : MultiIndex n r → ℂ) :
    (∑ β ∈ Finset.univ.filter (fun β : MultiIndex n r => ∀ i, counts β i ≤ counts α i), f β) =
      f (KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex n r) +
        ∑ β ∈ (Finset.univ.filter (fun β : MultiIndex n r => ∀ i, counts β i ≤ counts α i)).filter
          (fun β => 0 < β.degree), f β := by
  classical
  let S := Finset.univ.filter (fun β : MultiIndex n r => ∀ i, counts β i ≤ counts α i)
  let Z := KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex n r
  have hz : Z ∈ S := by simp [S, Z, counts_zero]
  have hpos : S.filter (fun β => 0 < β.degree) = S.erase Z := by
    ext β
    simp only [Finset.mem_filter, Finset.mem_erase]
    have he : β.degree = 0 ↔ β = Z := by
      constructor
      · intro h
        apply counts_injective
        rw [counts_zero]
        funext i
        have hi : counts β i ≤ ∑ j, counts β j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        change (∑ j, counts β j) = 0 at h
        change counts β i = 0
        omega
      · rintro rfl; exact zero_degree
    have hp : 0 < β.degree ↔ β ≠ Z := by
      exact Nat.pos_iff_ne_zero.trans (not_congr he)
    rw [hp]
    exact and_comm
  rw [hpos]
  exact (Finset.add_sum_erase S f hz).symm

theorem collected_jet_integrable {n k r : ℕ} {B : LocalBall n}
    (u : IntegerSobolev B k) (α : MultiIndex n r) (γ : Counts n)
    (S : Finset (MultiIndex n r)) {a : Space n → ℂ}
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a B.carrier) (φ : TestFunction B.toOpens ℂ ⊤) :
    Integrable (fun x => (∑ β ∈ S, (multiChoose α β : ℂ) *
      coefficientJet (counts β) a x * jet u (γ + counts α - counts β) x) * φ x)
      (volume.restrict B.carrier) := by
  classical
  simp only [Finset.sum_mul]
  apply integrable_finsetSum
  intro β hβ
  simpa only [mul_assoc] using
    (smooth_jet_test_integrable u _ (coefficientJet_smooth_on (counts β) ha) φ).const_mul (multiChoose α β : ℂ)

theorem collected_jet_split_zero {n k r : ℕ} {B : LocalBall n}
    (u : IntegerSobolev B k) (α : MultiIndex n r) (γ : Counts n)
    {a : Space n → ℂ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a B.carrier)
    (φ : TestFunction B.toOpens ℂ ⊤) :
    (∫ x in B.carrier,
      (∑ β ∈ Finset.univ.filter (fun β : MultiIndex n r => ∀ q, counts β q ≤ counts α q),
        (multiChoose α β : ℂ) * coefficientJet (counts β) a x * jet u (γ + counts α - counts β) x) * φ x) =
      (∫ x in B.carrier, a x * jet u (γ + counts α) x * φ x) +
      (∫ x in B.carrier,
        (∑ β ∈ (Finset.univ.filter (fun β : MultiIndex n r => ∀ q, counts β q ≤ counts α q)).filter
          (fun β => 0 < β.degree),
          (multiChoose α β : ℂ) * coefficientJet (counts β) a x * jet u (γ + counts α - counts β) x) * φ x) := by
  classical
  simp_rw [sum_below_split_zero α]
  simp only [multiChoose, counts_zero, Pi.zero_apply,
    Nat.choose_zero_right, Finset.prod_const_one, Nat.cast_one, one_mul,
    coefficientJet_zero, sub_zero]
  simp only [add_mul]
  exact integral_add (smooth_jet_test_integrable u _ ha φ)
    (collected_jet_integrable u α γ _ ha φ)

theorem differentiated_pairing {n r : ℕ} {B : LocalBall n}
    {cρ Cρ κ Λ : ℝ}
    (hproduct : WeakProductRule B (r + 1))
    (hproductSource : WeakProductRule B r)
    (D : KPContLocalEnergy.SobolevEnergyEstimates.Raw.Coefficients B cρ Cρ κ Λ)
    (hcρ : 0 < cρ) (z : ℂ)
    (u₁ : IntegerSobolev B 1) (u : IntegerSobolev B (r + 1))
    (h : IntegerSobolev B r)
    (hu : KPContLocalEnergy.SobolevEnergyEstimates.Raw.Represents u
      (fun x => KPContLocalEnergy.SobolevEnergyEstimates.Raw.value u₁ x))
    (heq : KPContLocalEnergy.SobolevEnergyEstimates.Raw.WeakEquation D z u₁
      (KPContLocalEnergy.SobolevEnergyEstimates.Raw.value h))
    (α : MultiIndex n r)
    (φ : TestFunction B.toOpens ℂ ⊤) :
    (∫ x in B.carrier, (D.density x : ℂ) *
      ∑ i, ∑ j, (D.matrix x i j : ℂ) * jet u (counts α + unitCount j) x *
        star (coordinateDerivativeList [i] (fun y => φ y) x)) -
      z * (∫ x in B.carrier, (D.density x : ℂ) * jet u (counts α) x * star (φ x)) =
    ∫ x in B.carrier, (D.density x : ℂ) * commutatorSource D z u h α x * star (φ x) := by
  classical
  let S := (Finset.univ.filter (fun β : MultiIndex n r => ∀ q, counts β q ≤ counts α q)).filter (fun β => 0 < β.degree)
  let ρ : Space n → ℂ := fun x => (D.density x : ℂ)
  let b (i j : Fin n) : Space n → ℂ := fun x => ((D.density x * D.matrix x i j : ℝ) : ℂ)
  let F (i j : Fin n) : Space n → ℂ := fun x => ∑ β ∈ S, (multiChoose α β : ℂ) *
    (coefficientJet (counts β + unitCount i) (b i j) x * jet u (counts α - counts β + unitCount j) x +
      coefficientJet (counts β) (b i j) x * jet u (counts α - counts β + unitCount i + unitCount j) x)
  have hw := differentiated_pairing_collected hproduct hproductSource D z u₁ u h hu heq α φ
  have hs (i j : Fin n) := collected_jet_split_zero u α (unitCount j) (flux_smooth D i j)
    (conjugateTest (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ))
  have hds := collected_jet_split_zero u α 0 (density_smooth D) (conjugateTest φ)
  simp only [zero_add, conjugateTest_apply] at hds
  have htest (i : Fin n) :
      (fun x => conjugateTest (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ) x) =
        fun x => star (coordinateDerivativeList [i] (fun y => φ y) x) := by
    funext x
    simp only [conjugateTest_apply]
    rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le _ (by simp)]
    rfl
  simp_rw [htest] at hs
  simp_rw [hs, hds] at hw
  have hfint (i j : Fin n) : Integrable (fun x => F i j x * star (φ x)) (volume.restrict B.carrier) := by
    simp only [F, Finset.sum_mul]
    apply integrable_finsetSum
    intro β hβ
    have h₁ := smooth_jet_test_integrable u (counts α - counts β + unitCount j)
      (coefficientJet_smooth_on (counts β + unitCount i) (flux_smooth D i j)) (conjugateTest φ)
    have h₂ := smooth_jet_test_integrable u (counts α - counts β + unitCount i + unitCount j)
      (coefficientJet_smooth_on (counts β) (flux_smooth D i j)) (conjugateTest φ)
    simpa only [Pi.add_apply, mul_add, add_mul, mul_assoc, conjugateTest_apply] using
      (h₁.add h₂).const_mul (multiChoose α β : ℂ)
  have hshift (β : MultiIndex n r) (hβ : β ∈ S) (j : Fin n) :
      unitCount j + counts α - counts β = counts α - counts β + unitCount j := by
    have hbβ : ∀ q, counts β q ≤ counts α q := (Finset.mem_filter.mp (Finset.mem_filter.mp hβ).1).2
    funext q
    simp only [Pi.add_apply, Pi.sub_apply]
    have := hbβ q
    omega
  have hfp (i j : Fin n) :
      (∫ x in B.carrier, (∑ β ∈ S, (multiChoose α β : ℂ) * coefficientJet (counts β) (b i j) x *
        jet u (unitCount j + counts α - counts β) x) * star (coordinateDerivativeList [i] (fun y => φ y) x)) =
      -(∫ x in B.carrier, F i j x * star (φ x)) := by
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ (fun β _ => by
      simpa only [mul_assoc, htest] using
        (smooth_jet_test_integrable u _ (coefficientJet_smooth_on (counts β) (flux_smooth D i j))
          (conjugateTest (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ))).const_mul (multiChoose α β : ℂ))]
    rw [show (fun x => F i j x * star (φ x)) =
      fun x => ∑ β ∈ S, (multiChoose α β : ℂ) *
        ((coefficientJet (counts β + unitCount i) (b i j) x * jet u (counts α - counts β + unitCount j) x +
          coefficientJet (counts β) (b i j) x * jet u (counts α - counts β + unitCount i + unitCount j) x) * star (φ x)) by
        funext x; simp only [F, Finset.sum_mul, mul_assoc]]
    rw [integral_finsetSum _ (fun β _ => by
      simpa only [Pi.add_apply, add_mul, conjugateTest_apply] using
        ((smooth_jet_test_integrable u (counts α - counts β + unitCount j)
        (coefficientJet_smooth_on (counts β + unitCount i) (flux_smooth D i j)) (conjugateTest φ)).add
        (smooth_jet_test_integrable u (counts α - counts β + unitCount i + unitCount j) (coefficientJet_smooth_on (counts β) (flux_smooth D i j)) (conjugateTest φ))).const_mul (multiChoose α β : ℂ))]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro β hβ
    simp only [mul_assoc, integral_const_mul]
    rw [hshift β hβ j]
    have hbβ := (Finset.mem_filter.mp (Finset.mem_filter.mp hβ).1).2
    have hpos := (Finset.mem_filter.mp hβ).2
    have hp := positive_flux_pairing D u α β hbβ hpos i j φ
    simp only [mul_assoc] at hp
    rw [hp]
    ring
  change (∑ i, ∑ j, ((∫ x in B.carrier, b i j x * jet u (unitCount j + counts α) x * star (coordinateDerivativeList [i] (fun y => φ y) x)) +
    (∫ x in B.carrier, (∑ β ∈ S, (multiChoose α β : ℂ) * coefficientJet (counts β) (b i j) x * jet u (unitCount j + counts α - counts β) x) * star (coordinateDerivativeList [i] (fun y => φ y) x)))) -
    z * ((∫ x in B.carrier, ρ x * jet u (counts α) x * star (φ x)) +
      (∫ x in B.carrier, (∑ β ∈ S, (multiChoose α β : ℂ) * coefficientJet (counts β) ρ x * jet u (counts α - counts β) x) * star (φ x))) = _ at hw
  simp_rw [hfp] at hw
  have hleft : (∫ x in B.carrier, (D.density x : ℂ) *
      ∑ i, ∑ j, (D.matrix x i j : ℂ) * jet u (counts α + unitCount j) x *
        star (coordinateDerivativeList [i] (fun y => φ y) x)) =
      ∑ i, ∑ j, ∫ x in B.carrier, b i j x * jet u (unitCount j + counts α) x *
        star (coordinateDerivativeList [i] (fun y => φ y) x) := by
    rw [show (fun x => (D.density x : ℂ) *
      ∑ i, ∑ j, (D.matrix x i j : ℂ) * jet u (counts α + unitCount j) x *
        star (coordinateDerivativeList [i] (fun y => φ y) x)) =
      (fun x => ∑ i, ∑ j, b i j x * jet u (unitCount j + counts α) x *
        star (coordinateDerivativeList [i] (fun y => φ y) x)) by
          funext x
          simp only [Finset.mul_sum, b, Complex.ofReal_mul, add_comm (counts α), mul_assoc]]
    have hi (i j : Fin n) : Integrable (fun x => b i j x * jet u (unitCount j + counts α) x *
        star (coordinateDerivativeList [i] (fun y => φ y) x)) (volume.restrict B.carrier) := by
      simpa only [htest] using smooth_jet_test_integrable u _ (flux_smooth D i j)
        (conjugateTest (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ))
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    apply Finset.sum_congr rfl
    intro i hi'
    exact integral_finsetSum _ (fun j _ => hi i j)
  let H : Space n → ℂ := fun x => ∑ β ∈ Finset.univ.filter (fun β : MultiIndex n r => ∀ q, counts β q ≤ counts α q),
    (multiChoose α β : ℂ) * coefficientJet (counts β) ρ x * jet h (counts α - counts β) x
  let U : Space n → ℂ := fun x => ∑ β ∈ S,
    (multiChoose α β : ℂ) * coefficientJet (counts β) ρ x * jet u (counts α - counts β) x
  have hHint : Integrable (fun x => H x * star (φ x)) (volume.restrict B.carrier) := by
    simpa only [zero_add, conjugateTest_apply] using collected_jet_integrable h α 0 _ (density_smooth D) (conjugateTest φ)
  have hUint : Integrable (fun x => U x * star (φ x)) (volume.restrict B.carrier) := by
    simpa only [zero_add, conjugateTest_apply] using collected_jet_integrable u α 0 S (density_smooth D) (conjugateTest φ)
  have hright : (∫ x in B.carrier, (D.density x : ℂ) * commutatorSource D z u h α x * star (φ x)) =
      (∫ x in B.carrier, H x * star (φ x)) +
      z * (∫ x in B.carrier, U x * star (φ x)) +
      ∑ i, ∑ j, ∫ x in B.carrier, F i j x * star (φ x) := by
    have hc : (∫ x in B.carrier, (D.density x : ℂ) * commutatorSource D z u h α x * star (φ x)) =
        ∫ x in B.carrier, (H x + z * U x + ∑ i, ∑ j, F i j x) * star (φ x) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      have hρ : (D.density x : ℂ) ≠ 0 := by
        exact_mod_cast ne_of_gt (hcρ.trans_le (D.density_bounds x hx).1)
      change (D.density x : ℂ) * ((D.density x : ℂ)⁻¹ * _) * star (φ x) = _
      rw [mul_inv_cancel_left₀ hρ]
    rw [hc]
    simp only [add_mul, Finset.sum_mul, mul_assoc]
    have hsum : Integrable (fun x => ∑ i, ∑ j, F i j x * star (φ x)) (volume.restrict B.carrier) :=
      integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hfint i j))
    have hhu := hHint.add (hUint.const_mul z)
    change Integrable (fun x => H x * star (φ x) + z * (U x * star (φ x))) (volume.restrict B.carrier) at hhu
    rw [integral_add hhu hsum,
      integral_add hHint (hUint.const_mul z), integral_const_mul,
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hfint i j))]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    exact integral_finsetSum _ (fun j _ => hfint i j)
  rw [hleft, hright]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hw
  change _ - z * ((_ : ℂ) + (∫ x in B.carrier, U x * star (φ x))) =
    ∫ x in B.carrier, H x * star (φ x) at hw
  linear_combination hw

end DedekindZetaZeroFree.WeakJets.Raw

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Sobolev.WeakDerivatives.CompactInteriorZeroExtension
section







noncomputable section

namespace DedekindZetaZeroFree.KPCompactInteriorH1

open MeasureTheory TopologicalSpace Filter
open scoped ContDiff Topology

theorem weakFirst_zero_on_open {n r : ℕ} {Ω W : Opens (E n)}
    {f : E n → V r} {g : Fin n → E n → V r}
    (hfg : WeakFirst Ω f g) (hWΩ : (W : Set (E n)) ⊆ (Ω : Set (E n)))
    (hf : ∀ᵐ x ∂volume.restrict (Ω : Set (E n)),
      x ∈ (W : Set (E n)) → f x = 0) :
    ∀ j, ∀ᵐ x ∂volume.restrict (Ω : Set (E n)),
      x ∈ (W : Set (E n)) → g j x = 0 := by
  intro j
  have hcomp : ∀ a : Fin r, ∀ᵐ x ∂volume.restrict (Ω : Set (E n)),
      x ∈ (W : Set (E n)) → (g j x) a = 0 := by
    intro a
    refine W.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (f := fun x => (g j x) a) ?_ ?_
    · rw [locallyIntegrableOn_iff W.isOpen.isLocallyClosed]
      intro k hkW hkc
      have hkΩ : k ⊆ (Ω : Set (E n)) := hkW.trans hWΩ
      have hmlp : MemLp (g j) 2 (volume.restrict k) :=
        (hfg.derivative_locallyL2 j).2 k hkc hkΩ
      haveI : IsFiniteMeasure (volume.restrict k) :=
        isFiniteMeasure_restrict.2 hkc.measure_ne_top
      have hint : Integrable (g j) (volume.restrict k) := hmlp.integrable (by norm_num)
      have hproj := (EuclideanSpace.proj a : V r →L[ℂ] ℂ).integrable_comp hint
      show Integrable (fun x => (g j x) a)
        ((volume.restrict (Ω : Set (E n))).restrict k)
      rw [Measure.restrict_restrict hkc.measurableSet, Set.inter_eq_left.mpr hkΩ]
      simpa only [Function.comp_apply, EuclideanSpace.coe_proj] using hproj
    · intro g0 hg0 hg0c hg0s
      have hcast : ContDiff ℝ ∞ (fun x => (g0 x : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp hg0
      have hsupp : tsupport (fun x => (g0 x : ℂ)) = tsupport g0 := by
        unfold tsupport
        congr 1
        ext x
        simp
      let ψ : TestFunction Ω ℂ ⊤ :=
        ⟨fun x => (g0 x : ℂ), hcast, by change IsCompact _; rw [hsupp]; exact hg0c,
          fun x hx => hWΩ (hg0s (hsupp ▸ hx))⟩
      have hw := hfg.weak_identity j ψ a
      have hleft : (∫ x in (Ω : Set (E n)),
          (f x) a * coordinatePartial j (fun y => ψ y) x) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hf] with x hx
        by_cases hxW : x ∈ (W : Set (E n))
        · rw [hx hxW]
          simp
        · have hxnot : x ∉ tsupport (fun y => (g0 y : ℂ)) :=
            fun hh => hxW (hg0s (hsupp ▸ hh))
          have hxnot' : x ∉ tsupport (fun y => ψ y) := hxnot
          have hfd : fderiv ℝ (fun y => ψ y) x = 0 :=
            fderiv_of_notMem_tsupport (𝕜 := ℝ) hxnot'
          rw [coordinatePartial, hfd]
          simp
      rw [hleft, zero_eq_neg] at hw
      have hgoal : (∫ x, g0 x • (g j x) a ∂(volume.restrict (Ω : Set (E n)))) =
          ∫ x in (Ω : Set (E n)), (g j x) a * ψ x := by
        apply integral_congr_ae
        filter_upwards with x
        rw [show ψ x = (g0 x : ℂ) from rfl, Complex.real_smul, mul_comm]
      rw [hgoal]
      exact hw
  filter_upwards [Filter.eventually_all.mpr hcomp] with x hx
  intro hxW
  ext a
  exact hx a hxW

theorem weakFirst_zero_off_compact {n r : ℕ} {Ω : Opens (E n)}
    {K : Set (E n)} {f : E n → V r} {g : Fin n → E n → V r}
    (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E n)))
    (hfg : WeakFirst Ω f g)
    (hf : ∀ᵐ x ∂volume.restrict (Ω : Set (E n)),
      x ∈ (Ω : Set (E n)) \ K → f x = 0) :
    ∀ j, ∀ᵐ x ∂volume.restrict (Ω : Set (E n)),
      x ∈ (Ω : Set (E n)) \ K → g j x = 0 := by
  let W : Opens (E n) := ⟨(Ω : Set (E n)) \ K, Ω.isOpen.sdiff hK.isClosed⟩
  have hWΩ : (W : Set (E n)) ⊆ (Ω : Set (E n)) := fun _ hx => hx.1
  exact weakFirst_zero_on_open hfg hWΩ hf

def compactZeroExtension {n r : ℕ} (K : Set (E n)) (f : E n → V r) :
    E n → V r :=
  K.indicator f

private theorem compactZeroExtension_memLp {n r : ℕ} {Ω : Opens (E n)}
    {K : Set (E n)} {f : E n → V r} (hK : IsCompact K)
    (hKΩ : K ⊆ (Ω : Set (E n))) (hf : LocallyL2 Ω f) :
    MemLp (compactZeroExtension K f) 2 volume :=
  (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2 (hf.2 K hK hKΩ)

private theorem compactZeroExtension_ae_eq {n r : ℕ} {Ω : Opens (E n)}
    {K : Set (E n)} {f : E n → V r}
    (hf : ∀ᵐ x ∂volume.restrict (Ω : Set (E n)),
      x ∈ (Ω : Set (E n)) \ K → f x = 0) :
    compactZeroExtension K f =ᵐ[volume.restrict (Ω : Set (E n))] f := by
  filter_upwards [hf, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  by_cases hxK : x ∈ K
  · simp [compactZeroExtension, hxK]
  · simp [compactZeroExtension, hxK, hx ⟨hxΩ, hxK⟩]

theorem compactZeroExtension_properties {n r : ℕ} {Ω : Opens (E n)}
    {K : Set (E n)} {f : E n → V r} {g : Fin n → E n → V r}
    (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E n)))
    (hfg : WeakFirst Ω f g)
    (hf : ∀ᵐ x ∂volume.restrict (Ω : Set (E n)),
      x ∈ (Ω : Set (E n)) \ K → f x = 0) :
    let F := compactZeroExtension K f
    let G := fun j => compactZeroExtension K (g j)
    MemLp F 2 volume ∧
    (∀ j, MemLp (G j) 2 volume) ∧
    Integrable F volume ∧
    (∀ j, Integrable (G j) volume) ∧
    (∀ x, x ∉ K → F x = 0) ∧
    (∀ j x, x ∉ K → G j x = 0) ∧
    tsupport F ⊆ K ∧
    (∀ j, tsupport (G j) ⊆ K) ∧
    F =ᵐ[volume.restrict (Ω : Set (E n))] f ∧
    (∀ j, G j =ᵐ[volume.restrict (Ω : Set (E n))] g j) := by
  haveI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_ne_top
  have hFmem : MemLp (compactZeroExtension K f) 2 volume :=
    compactZeroExtension_memLp hK hKΩ hfg.section_locallyL2
  have hGmem : ∀ j, MemLp (compactZeroExtension K (g j)) 2 volume := fun j =>
    compactZeroExtension_memLp hK hKΩ (hfg.derivative_locallyL2 j)
  have hFint : Integrable (compactZeroExtension K f) volume :=
    (integrableOn_iff_integrable_of_support_subset
      (Set.support_indicator_subset : Function.support (compactZeroExtension K f) ⊆ K)).mp
      ((hFmem.mono_measure Measure.restrict_le_self).integrable (by norm_num))
  have hGint : ∀ j, Integrable (compactZeroExtension K (g j)) volume := fun j =>
    (integrableOn_iff_integrable_of_support_subset
      (Set.support_indicator_subset : Function.support (compactZeroExtension K (g j)) ⊆ K)).mp
      (((hGmem j).mono_measure Measure.restrict_le_self).integrable (by norm_num))
  have hFzero : ∀ x, x ∉ K → compactZeroExtension K f x = 0 := fun x hx =>
    Set.indicator_of_notMem hx f
  have hGzero : ∀ j x, x ∉ K → compactZeroExtension K (g j) x = 0 := fun j x hx =>
    Set.indicator_of_notMem hx (g j)
  have hFtsupp : tsupport (compactZeroExtension K f) ⊆ K :=
    closure_minimal Set.support_indicator_subset hK.isClosed
  have hGtsupp : ∀ j, tsupport (compactZeroExtension K (g j)) ⊆ K := fun j =>
    closure_minimal Set.support_indicator_subset hK.isClosed
  have hFae : compactZeroExtension K f =ᵐ[volume.restrict (Ω : Set (E n))] f :=
    compactZeroExtension_ae_eq hf
  have hGae : ∀ j, compactZeroExtension K (g j) =ᵐ[volume.restrict (Ω : Set (E n))] g j :=
    fun j => compactZeroExtension_ae_eq (weakFirst_zero_off_compact hK hKΩ hfg hf j)
  exact ⟨hFmem, hGmem, hFint, hGint, hFzero, hGzero, hFtsupp, hGtsupp, hFae, hGae⟩

theorem compactZeroExtension_weak_identity {n r : ℕ} {Ω : Opens (E n)}
    {K : Set (E n)} {f : E n → V r} {g : Fin n → E n → V r}
    (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E n)))
    (hfg : WeakFirst Ω f g)
    (hf : ∀ᵐ x ∂volume.restrict (Ω : Set (E n)),
      x ∈ (Ω : Set (E n)) \ K → f x = 0)
    (ψ : E n → ℂ) (hψ : ContDiff ℝ ∞ ψ) (j : Fin n) (a : Fin r) :
    Integrable (fun x => (compactZeroExtension K f x) a * coordinatePartial j ψ x)
      volume ∧
    Integrable (fun x => (compactZeroExtension K (g j) x) a * ψ x) volume ∧
    (∫ x, (compactZeroExtension K f x) a * coordinatePartial j ψ x) =
      -(∫ x, (compactZeroExtension K (g j) x) a * ψ x) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  obtain ⟨η, N, hNopen, hKN, hNΩ, hηsm, hηc, hηts, _hη01, hηN, _hηder, _⟩ :=
    exists_smooth_cutoff hn (Ω : Set (E n)) K Ω.isOpen hK hKΩ
  let ηc : E n → ℂ := fun x => (η x : ℂ)
  have hηc_sm : ContDiff ℝ ∞ ηc := Complex.ofRealCLM.contDiff.comp hηsm
  have hηc_ts : tsupport ηc = tsupport η := by
    unfold tsupport ηc
    congr 1
    ext x
    simp
  have hΨ_sm : ContDiff ℝ ∞ (fun x => ηc x * ψ x) := hηc_sm.mul hψ
  have hηc_c : HasCompactSupport ηc := hηc.comp_left (g := Complex.ofRealCLM) (by simp)
  have hΨ_c : HasCompactSupport (fun x => ηc x * ψ x) :=
    hηc_c.of_isClosed_subset isClosed_closure (closure_mono fun x hx => by
      simp only [Function.mem_support] at hx ⊢
      exact fun h => hx (by rw [h, zero_mul]))
  have hΨ_ts : tsupport (fun x => ηc x * ψ x) ⊆ (Ω : Set (E n)) := by
    refine (tsupport_mul_subset_left (f := ηc) (g := ψ)).trans ?_
    rw [hηc_ts]
    exact hηts
  let Ψ : TestFunction Ω ℂ ⊤ :=
    ⟨fun x => ηc x * ψ x, hΨ_sm, hΨ_c, hΨ_ts⟩
  have hΨeq : ∀ y, Ψ y = (η y : ℂ) * ψ y := fun y => rfl
  have hw := hfg.weak_identity j Ψ a

  have hNmem : ∀ x ∈ K, N ∈ 𝓝 x := fun x hx => hNopen.mem_nhds (hKN hx)
  have hcont : Continuous (coordinatePartial j ψ) := by
    have h1 := hψ.continuous_fderiv_apply (𝕜 := ℝ) (n := ∞) (by simp)
    have h2 : Continuous fun x : E n => (fderiv ℝ ψ x) (coordinateDirection j) :=
      h1.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : E n => coordinateDirection j))
    exact h2

  haveI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_ne_top
  have hFmem : MemLp (compactZeroExtension K f) 2 volume :=
    compactZeroExtension_memLp hK hKΩ hfg.section_locallyL2
  have hGmem : MemLp (compactZeroExtension K (g j)) 2 volume :=
    compactZeroExtension_memLp hK hKΩ (hfg.derivative_locallyL2 j)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  have hbdd : ∀ᵐ x ∂(volume.restrict K), ‖coordinatePartial j ψ x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hC x hx
  obtain ⟨Cψ, hCψ⟩ := hK.exists_bound_of_continuousOn hψ.continuous.continuousOn
  have hbddψ : ∀ᵐ x ∂(volume.restrict K), ‖ψ x‖ ≤ Cψ := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hCψ x hx
  have hsuppF : Function.support
      (fun x => (compactZeroExtension K f x) a * coordinatePartial j ψ x) ⊆ K := by
    intro x hx
    by_contra hxK
    refine hx ?_
    have h0 : (compactZeroExtension K f x) a = 0 := by
      rw [compactZeroExtension, Set.indicator_of_notMem hxK]
      simp
    show (compactZeroExtension K f x) a * coordinatePartial j ψ x = 0
    rw [h0, zero_mul]
  have hsuppG : Function.support
      (fun x => (compactZeroExtension K (g j) x) a * ψ x) ⊆ K := by
    intro x hx
    by_contra hxK
    refine hx ?_
    have h0 : (compactZeroExtension K (g j) x) a = 0 := by
      rw [compactZeroExtension, Set.indicator_of_notMem hxK]
      simp
    show (compactZeroExtension K (g j) x) a * ψ x = 0
    rw [h0, zero_mul]
  have hintF : Integrable (fun x => (compactZeroExtension K f x) a * coordinatePartial j ψ x)
      volume := by
    refine (integrableOn_iff_integrable_of_support_subset hsuppF).mp ?_
    exact (((EuclideanSpace.proj a : V r →L[ℂ] ℂ).integrable_comp
      ((hFmem.mono_measure Measure.restrict_le_self).integrable (by norm_num))).mul_bdd
        hcont.aestronglyMeasurable hbdd)
  have hintG : Integrable (fun x => (compactZeroExtension K (g j) x) a * ψ x) volume := by
    refine (integrableOn_iff_integrable_of_support_subset hsuppG).mp ?_
    exact (((EuclideanSpace.proj a : V r →L[ℂ] ℂ).integrable_comp
      ((hGmem.mono_measure Measure.restrict_le_self).integrable (by norm_num))).mul_bdd
        hψ.continuous.aestronglyMeasurable hbddψ)

  have hFae : compactZeroExtension K f =ᵐ[volume.restrict (Ω : Set (E n))] f :=
    compactZeroExtension_ae_eq hf
  have hGae : compactZeroExtension K (g j) =ᵐ[volume.restrict (Ω : Set (E n))] g j :=
    compactZeroExtension_ae_eq (weakFirst_zero_off_compact hK hKΩ hfg hf j)
  have hstep1 : (∫ x in (Ω : Set (E n)), (f x) a * coordinatePartial j (fun y => Ψ y) x)
      = ∫ x in (Ω : Set (E n)),
        (compactZeroExtension K f x) a * coordinatePartial j (fun y => Ψ y) x := by
    apply integral_congr_ae
    filter_upwards [hFae] with x hx
    rw [hx]
  have hstep2 : (∫ x in (Ω : Set (E n)),
        (compactZeroExtension K f x) a * coordinatePartial j (fun y => Ψ y) x)
      = ∫ x, (compactZeroExtension K f x) a * coordinatePartial j (fun y => Ψ y) x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [compactZeroExtension, Set.indicator_of_notMem (fun h => hx (hKΩ h))]
    simp
  have hR1 : (∫ x in (Ω : Set (E n)), (g j x) a * Ψ x)
      = ∫ x in (Ω : Set (E n)), (compactZeroExtension K (g j) x) a * Ψ x := by
    apply integral_congr_ae
    filter_upwards [hGae] with x hx
    rw [hx]
  have hR2 : (∫ x in (Ω : Set (E n)), (compactZeroExtension K (g j) x) a * Ψ x)
      = ∫ x, (compactZeroExtension K (g j) x) a * Ψ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [compactZeroExtension, Set.indicator_of_notMem (fun h => hx (hKΩ h))]
    simp
  have hmain : (∫ x, (compactZeroExtension K f x) a * coordinatePartial j (fun y => Ψ y) x)
      = -(∫ x, (compactZeroExtension K (g j) x) a * Ψ x) := by
    rw [← hstep2, ← hstep1, ← hR2, ← hR1]
    exact hw

  have hfinalF : (∫ x, (compactZeroExtension K f x) a * coordinatePartial j (fun y => Ψ y) x)
      = ∫ x, (compactZeroExtension K f x) a * coordinatePartial j ψ x := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hxK : x ∈ K
    · have hev : (fun y => Ψ y) =ᶠ[𝓝 x] ψ := by
        filter_upwards [hNmem x hxK] with y hy
        rw [hΨeq y, hηN y hy]
        simp
      have hfd : coordinatePartial j (fun y => Ψ y) x = coordinatePartial j ψ x := by
        simp only [coordinatePartial]
        rw [hev.fderiv_eq]
      rw [hfd]
    · rw [compactZeroExtension, Set.indicator_of_notMem hxK]
      simp
  have hfinalG : (∫ x, (compactZeroExtension K (g j) x) a * Ψ x)
      = ∫ x, (compactZeroExtension K (g j) x) a * ψ x := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hxK : x ∈ K
    · rw [hΨeq x, hηN x (hKN hxK)]
      simp
    · rw [compactZeroExtension, Set.indicator_of_notMem hxK]
      simp
  refine ⟨hintF, hintG, ?_⟩
  rw [← hfinalF, ← hfinalG]
  exact hmain

theorem compactZeroExtension_weakFirst {n r : ℕ} {Ω : Opens (E n)}
    {K : Set (E n)} {f : E n → V r} {g : Fin n → E n → V r}
    (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E n)))
    (hfg : WeakFirst Ω f g)
    (hf : ∀ᵐ x ∂volume.restrict (Ω : Set (E n)),
      x ∈ (Ω : Set (E n)) \ K → f x = 0) :
    WeakFirst (⊤ : Opens (E n)) (compactZeroExtension K f)
      (fun j => compactZeroExtension K (g j)) := by
  obtain ⟨hFmem, hGmem, -, -, -, -, -, -, -, -⟩ :=
    compactZeroExtension_properties hK hKΩ hfg hf
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by simpa only [Opens.coe_top, Measure.restrict_univ] using hFmem.aestronglyMeasurable,
      fun L _ _ => hFmem.mono_measure Measure.restrict_le_self⟩
  · intro j
    exact ⟨by simpa only [Opens.coe_top, Measure.restrict_univ] using (hGmem j).aestronglyMeasurable,
      fun L _ _ => (hGmem j).mono_measure Measure.restrict_le_self⟩
  · intro j ψ a
    have h := compactZeroExtension_weak_identity hK hKΩ hfg hf (fun y => ψ y) ψ.contDiff' j a
    simpa using h.2.2

end DedekindZetaZeroFree.KPCompactInteriorH1

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.GenuineSector.FriedrichsLaplacian
section









noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualSectorFriedrichsSynthesis

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContActualSectorSmoothTestModules KPContActualSectorTestEmbeddings
open KPContActualSectorTestDifferentialDescent
open KPContActualCotangentMeasurableFamilies KPContCotangentOverlapRationalBranches
open KPContCotangentActualOverlap

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

theorem placePair_descends (W Z : T_U F ζ hζ U R P H) (i : Fin (d F)) :
    ∃! p : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℂ,
      Measurable p ∧ ∀ (a : ActualChart (U := U) (H := H)) (x : omega a),
        p (q a x.val) = ∑ k : Fin 3,
          inner ℂ (coefficient W.val a x (i, k)) (coefficient Z.val a x (i, k)) := by
  let v := KPContActualCotangentPlaceProjection.project i W.val
  let w := KPContActualCotangentPlaceProjection.project i Z.val
  have heq : ∀ (a : ActualChart (U := U) (H := H)) (x : omega a),
      inner ℂ (coefficient v a x) (coefficient w a x) = ∑ k : Fin 3,
        inner ℂ (coefficient W.val a x (i, k)) (coefficient Z.val a x (i, k)) := by
    intro a x
    simp only [v, w, PiLp.inner_apply, Fintype.sum_prod_type,
      KPContActualCotangentPlaceProjection.coefficient_project]
    simp
  obtain ⟨p, hp, huniq⟩ := pairing_descends v w
  refine ⟨p, ⟨hp.1, fun a x => (hp.2 a x).trans (heq a x)⟩, ?_⟩
  intro p' hp'
  apply huniq p'
  exact ⟨hp'.1, fun a x => (hp'.2 a x).trans (heq a x).symm⟩

def placePair (W Z : T_U F ζ hζ U R P H) (i : Fin (d F)) :
    KPFiniteCuspAtlas.rawXU F ζ hζ U → ℂ :=
  Classical.choose (placePair_descends W Z i)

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

private theorem project_squareFinite (W : T_U F ζ hζ U R P H) (i : Fin (d F)) :
    squareFinite (KPContActualCotangentPlaceProjection.project i W.val) := by
  have hbound : ∀ x, normSquare (KPContActualCotangentPlaceProjection.project i W.val) x ≤
      normSquare W.val x := by
    intro x
    obtain ⟨a, y, rfl⟩ := exists_actual_lift (R := R) (P := P) (H := H) x
    rw [normSquare_chart, normSquare_chart]
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_pow, coe_nnnorm, PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_le_sum
    intro jk hjk
    obtain ⟨j, k⟩ := jk
    rw [KPContActualCotangentPlaceProjection.coefficient_project]
    split_ifs <;> simp
  exact lt_of_le_of_lt (lintegral_mono fun x =>
    ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.mpr (hbound x))) (cotangent_squareFinite W)

private theorem placePair_eq_pair (W Z : T_U F ζ hζ U R P H) (i : Fin (d F)) :
    placePair W Z i = pair (KPContActualCotangentPlaceProjection.project i W.val)
      (KPContActualCotangentPlaceProjection.project i Z.val) := by
  symm
  apply (Classical.choose_spec (placePair_descends W Z i)).2
  refine ⟨measurable_pair _ _, ?_⟩
  intro a x
  rw [pair_chart]
  simp only [PiLp.inner_apply, Fintype.sum_prod_type,
    KPContActualCotangentPlaceProjection.coefficient_project]
  simp

variable (F ζ hζ)
variable (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
variable (U R) (hR : R.adelicHaar = μG) (P H)
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)

def scalarInjective : Function.Injective
    (iota (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)) :=
  (kp_cont_actual_sector_test_embeddings F ζ hζ μG hμG U R hR P H realization).iota_injective

def cotangentInjective : Function.Injective
    (j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)) :=
  (kp_cont_actual_sector_test_embeddings F ζ hζ μG hμG U R hR P H realization).j_injective

def A_U : KPContSectorClosedLpSubspace.H F ζ hζ R U →ₗ.[ℂ]
    KPContActualSectorCotangentL2.V F ζ hζ U R P H :=
  KPTestOperator.descend (S := S_U F ζ hζ U R P H) (T := T_U F ζ hζ U R P H)
    (iota (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H))
    (scalarInjective F ζ hζ U R P H μG hμG hR realization)
    (j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H))
    (D_U (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H))

def scalarDense : DenseRange
    (iota (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)) :=
  (kp_cont_actual_sector_test_density F ζ hζ μG hμG U R hR P H realization).2.2.1

def cotangentDense : DenseRange
    (j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)) :=
  (kp_cont_actual_sector_test_density F ζ hζ μG hμG U R hR P H realization).2.2.2

def green : ∀ (f : S_U F ζ hζ U R P H) (W : T_U F ζ hζ U R P H),
    inner ℂ (j (D_U f)) (j W) = inner ℂ (iota f) (iota (δ_U W)) :=
  (kp_cont_actual_sector_global_green F ζ hζ μG hμG U R hR P H realization).green

def B_U : KPContSectorClosedLpSubspace.H F ζ hζ R U →L[ℂ]
    KPContSectorClosedLpSubspace.H F ζ hζ R U :=
  KPTestFriedrichs.resolvent (S := S_U F ζ hζ U R P H) (T := T_U F ζ hζ U R P H)
    (iota (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H))
    (scalarInjective F ζ hζ U R P H μG hμG hR realization)
    (j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H))
    (cotangentInjective F ζ hζ U R P H μG hμG hR realization)
    D_U δ_U (cotangentDense F ζ hζ U R P H μG hμG hR realization)
    (green F ζ hζ U R P H μG hμG hR realization)

def Δ_U : KPContSectorClosedLpSubspace.H F ζ hζ R U →ₗ.[ℂ]
    KPContSectorClosedLpSubspace.H F ζ hζ R U :=
  KPTestFriedrichs.laplacian (S := S_U F ζ hζ U R P H) (T := T_U F ζ hζ U R P H)
    (iota (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H))
    (scalarInjective F ζ hζ U R P H μG hμG hR realization)
    (j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H))
    (cotangentInjective F ζ hζ U R P H μG hμG hR realization)
    D_U δ_U (scalarDense F ζ hζ U R P H μG hμG hR realization)
    (cotangentDense F ζ hζ U R P H μG hμG hR realization)
    (green F ζ hζ U R P H μG hμG hR realization)

run_cmd Lean.Elab.Command.liftCoreM do
  Lean.executeReservedNameAction
    ``DedekindZetaZeroFree.KPContActualSectorFriedrichsSynthesis.Δ_U.congr_simp
  unless (← Lean.getEnv).contains
      ``DedekindZetaZeroFree.KPContActualSectorFriedrichsSynthesis.Δ_U.congr_simp do
    throwError "The original Δ_U simplifier congruence theorem was not generated"

local notation "A" => A_U F ζ hζ U R P H μG hμG hR realization
local notation "B" => B_U F ζ hζ U R P H μG hμG hR realization
local notation "Δ" => Δ_U F ζ hζ U R P H μG hμG hR realization

abbrev formDomain := (A).closure.domain

abbrev energy (u : formDomain F ζ hζ U R P H μG hμG hR realization) : ℝ :=
  closedGradientEnergy A u

theorem test_mem_formDomain (f : S_U F ζ hζ U R P H) : iota f ∈ (A).closure.domain := by
  apply (A).le_closure.1
  exact LinearMap.mem_range_self iota f

def formTest (f : S_U F ζ hζ U R P H) : formDomain F ζ hζ U R P H μG hμG hR realization :=
  ⟨iota f, test_mem_formDomain F ζ hζ U R P H μG hμG hR realization f⟩

theorem placePair_chart (W Z : T_U F ζ hζ U R P H) (i : Fin (d F))
    (a : ActualChart (U := U) (H := H)) (x : omega a) :
    placePair W Z i (q a x.val) = ∑ k : Fin 3,
      inner ℂ (coefficient W.val a x (i, k)) (coefficient Z.val a x (i, k)) := by
  exact (Classical.choose_spec (placePair_descends W Z i)).1.2 a x

theorem gradient_placePair_integrable (f g : S_U F ζ hζ U R P H) (i : Fin (d F)) :
    Integrable (placePair (D_U f) (D_U g) i)
      (KPContActualSectorCotangentL2.muU F ζ hζ U R P) := by
  rw [placePair_eq_pair]
  exact KPContActualCotangentIntrinsicHilbertIntegral.integrable_pair
    ⟨_, project_squareFinite (D_U f) i⟩ ⟨_, project_squareFinite (D_U g) i⟩

theorem closedForm_tests (f g : S_U F ζ hζ U R P H) :
    closedGradientForm A
      (formTest F ζ hζ U R P H μG hμG hR realization f)
      (formTest F ζ hζ U R P H μG hμG hR realization g) =
      ∑ i : Fin (d F), ∫ x, placePair (D_U f) (D_U g) i x
        ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P := by
  have hform : closedGradientForm A
      (formTest F ζ hζ U R P H μG hμG hR realization f)
      (formTest F ζ hζ U R P H μG hμG hR realization g) =
      inner ℂ (j (D_U f)) (j (D_U g)) := by
    have hh := closedGradientForm_extends A
      ⟨iota f, LinearMap.mem_range_self iota f⟩
      ⟨iota g, LinearMap.mem_range_self iota g⟩
    change closedGradientForm A ⟨iota f, _⟩ ⟨iota g, _⟩ = _
    change closedGradientForm A ⟨iota f, _⟩ ⟨iota g, _⟩ = _ at hh
    rw [hh]
    apply congrArg₂ (inner ℂ)
    · exact KPTestOperator.descend_image (S := S_U F ζ hζ U R P H)
        (T := T_U F ζ hζ U R P H) iota
        (scalarInjective F ζ hζ U R P H μG hμG hR realization) j D_U f
    · exact KPTestOperator.descend_image (S := S_U F ζ hζ U R P H)
        (T := T_U F ζ hζ U R P H) iota
        (scalarInjective F ζ hζ U R P H μG hμG hR realization) j D_U g
  rw [hform]
  have hinner := (kp_cont_actual_sector_cotangent_l2
    F ζ hζ μG hμG U R hR P H realization).inner_integral
    (j (D_U f)) (j (D_U g)) (cotangentSquareFamily (D_U f))
    (cotangentSquareFamily (D_U g)) rfl rfl
  rw [hinner]
  rw [← integral_finsetSum Finset.univ
    (fun i _ => gradient_placePair_integrable F ζ hζ U R P H f g i)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  obtain ⟨a, y, rfl⟩ := exists_actual_lift (R := R) (P := P) (H := H) x
  rw [pair_chart]
  simp only [cotangentSquareFamily, PiLp.inner_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  exact (placePair_chart F ζ hζ U R P H (D_U f) (D_U g) i a y).symm

structure Properties : Prop where
  gradient_dense : Dense ((A).domain : Set (KPContSectorClosedLpSubspace.H F ζ hζ R U))
  gradient_closable : (A).IsClosable
  form_domain_dense : Dense ((A).closure.domain : Set (KPContSectorClosedLpSubspace.H F ζ hζ R U))
  form_hilbert : CompleteSpace (ClosedGradientSpace A)
  form_closed : ∀ (u : ℕ → (A).closure.domain),
    CauchySeq (fun n => WithLp.toLp 2
      ((u n : KPContSectorClosedLpSubspace.H F ζ hζ R U), (A).closure (u n))) →
      ∃ v : (A).closure.domain,
        Filter.Tendsto (fun n => closedGradientEnergyNorm A (u n - v))
          Filter.atTop (nhds 0)
  form_nonnegative : ∀ u : (A).closure.domain,
    0 ≤ closedGradientEnergy A u ∧
      closedGradientForm A u u = (closedGradientEnergy A u : ℂ)

  form_core : ∀ u : (A).closure.domain, ∃ s : ℕ → S_U F ζ hζ U R P H,
    Filter.Tendsto (fun n => iota (s n)) Filter.atTop
      (nhds (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)) ∧
    Filter.Tendsto (fun n => j (D_U (s n))) Filter.atTop (nhds ((A).closure u)) ∧
    Filter.Tendsto (fun n => ‖j (D_U (s n))‖ ^ 2) Filter.atTop
      (nhds (closedGradientEnergy A u))
  laplacian_dense : Dense ((Δ).domain : Set (KPContSectorClosedLpSubspace.H F ζ hζ R U))
  laplacian_closed : (Δ).IsClosed
  laplacian_selfadjoint : IsSelfAdjoint Δ
  laplacian_nonnegative : ∀ u : (Δ).domain,
    0 ≤ (inner ℂ (u : KPContSectorClosedLpSubspace.H F ζ hζ R U) ((Δ) u)).re
  genuine_inverse : KPResolventPencil.GenuineInverse Δ (-1) B
  resolvent_selfadjoint : IsSelfAdjoint B
  resolvent_contraction : ‖B‖ ≤ 1
  resolvent_injective : Function.Injective B
  resolvent_dense : DenseRange B
  laplacian_domain : Set.range B = ((Δ).domain : Set (KPContSectorClosedLpSubspace.H F ζ hζ R U))
  variational : ClosedGradientVariationalAssociation A Δ
  operator_domain_subset_form : (Δ).domain ≤ (A).closure.domain
  test_mem_laplacian : ∀ f : S_U F ζ hζ U R P H, iota f ∈ (Δ).domain
  test_laplacian : ∀ f : S_U F ζ hζ U R P H,
    (Δ) ⟨iota f, test_mem_laplacian f⟩ = iota (δ_U (D_U f))

  test_laplacian_chart : ∀ (f : S_U F ζ hζ U R P H)
      (a : ActualChart (U := U) (H := H)) (x : omega a),
    (δ_U (D_U f)).val a x =
      HyperbolicChart.laplacian (d F) (liftExtension a (f.val a)) x.val
  test_form : ∀ f g : S_U F ζ hζ U R P H,
    closedGradientForm A
      (formTest F ζ hζ U R P H μG hμG hR realization f)
      (formTest F ζ hζ U R P H μG hμG hR realization g) =
      ∑ i : Fin (d F), ∫ x, placePair (D_U f) (D_U g) i x
        ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P

end DedekindZetaZeroFree.KPContActualSectorFriedrichsSynthesis

namespace DedekindZetaZeroFree

private theorem genuineInverse_of_sum
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : E →ₗ.[ℂ] E) (B : E →L[ℂ] E)
    (hl : ∀ f : E, ∃ hf : B f ∈ L.domain, B f + L ⟨B f, hf⟩ = f)
    (hr : ∀ u : L.domain, B ((u : E) + L u) = (u : E)) :
    KPResolventPencil.GenuineInverse L (-1) B := by
  refine ⟨fun f => (hl f).choose, ?_, ?_⟩
  · intro f
    simpa only [neg_smul, one_smul, sub_neg_eq_add] using
      (add_comm (L ⟨B f, _⟩) (B f)).trans (hl f).choose_spec
  · intro u
    simpa only [neg_smul, one_smul, sub_neg_eq_add] using
      (congrArg B (add_comm (L u) (u : E))).trans (hr u)

set_option maxHeartbeats 2000000

theorem kp_cont_actual_sector_friedrichs_synthesis
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H) :
    KPContActualSectorFriedrichsSynthesis.Properties F ζ hζ U R P H μG hμG hR realization := by
  let ι := KPContActualSectorTestEmbeddings.iota (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (H := H)
  let j := KPContActualSectorTestEmbeddings.j (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (H := H)
  let D := KPContActualSectorTestDifferentialDescent.D_U (F := F) (ζ := ζ)
    (hζ := hζ) (U := U) (H := H)
  let δ := KPContActualSectorTestDifferentialDescent.δ_U (F := F) (ζ := ζ)
    (hζ := hζ) (U := U) (H := H)
  let hι := KPContActualSectorFriedrichsSynthesis.scalarInjective
    F ζ hζ U R P H μG hμG hR realization
  let hj := KPContActualSectorFriedrichsSynthesis.cotangentInjective
    F ζ hζ U R P H μG hμG hR realization
  let hs := KPContActualSectorFriedrichsSynthesis.scalarDense
    F ζ hζ U R P H μG hμG hR realization
  let ht := KPContActualSectorFriedrichsSynthesis.cotangentDense
    F ζ hζ U R P H μG hμG hR realization
  let hg := KPContActualSectorFriedrichsSynthesis.green
    F ζ hζ U R P H μG hμG hR realization
  let A := KPTestOperator.descend (S := KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H)
    (T := KPContActualSectorSmoothTestModules.T_U F ζ hζ U R P H) ι hι j D
  let B := KPTestFriedrichs.resolvent (S := KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H)
    (T := KPContActualSectorSmoothTestModules.T_U F ζ hζ U R P H) ι hι j hj D δ ht hg
  let Δ := KPTestFriedrichs.laplacian (S := KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H)
    (T := KPContActualSectorSmoothTestModules.T_U F ζ hζ U R P H) ι hι j hj D δ hs ht hg
  obtain ⟨ha, hc, _, _, hcomplete, hfd, hpos, hcore, _, _, hself, hclosed,
    hnonneg, hvar, htest, hbself, hbnorm, hbinj, hbdense, hleft, hright⟩ :=
    KPTestFriedrichs.hilbert_laplacian (S := KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H)
    (T := KPContActualSectorSmoothTestModules.T_U F ζ hζ U R P H) ι hι j hj D δ hs ht hg
  have hrange : Set.range B = (Δ.domain : Set _) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨f, rfl⟩
      exact (hleft f).choose
    · intro u hu
      exact ⟨u + Δ ⟨u, hu⟩, hright ⟨u, hu⟩⟩
  have htestmem : ∀ f, ι f ∈ Δ.domain := fun f =>
    (htest ⟨ι f, LinearMap.mem_range_self ι f⟩).choose
  refine {
    gradient_dense := ha
    gradient_closable := hc
    form_domain_dense := hfd
    form_hilbert := hcomplete
    form_closed := closedGradientForm_closed A hc
    form_nonnegative := hpos
    form_core := ?_
    laplacian_dense := hrange ▸ hbdense
    laplacian_closed := hclosed
    laplacian_selfadjoint := hself
    laplacian_nonnegative := hnonneg
    genuine_inverse := genuineInverse_of_sum Δ B hleft hright
    resolvent_selfadjoint := hbself
    resolvent_contraction := hbnorm
    resolvent_injective := hbinj
    resolvent_dense := hbdense
    laplacian_domain := hrange
    variational := hvar
    operator_domain_subset_form := ?_
    test_mem_laplacian := htestmem
    test_laplacian := ?_
    test_laplacian_chart :=
      (kp_cont_actual_sector_test_differential_descent
        F ζ hζ μG hμG U R hR P H realization).laplacian_chart
    test_form := KPContActualSectorFriedrichsSynthesis.closedForm_tests
      F ζ hζ U R P H μG hμG hR realization }
  · intro u
    obtain ⟨s, h1, h2, h3⟩ := hcore u
    refine ⟨fun n => KPTestOperator.representative ι hι (s n), ?_, ?_, ?_⟩
    · change Filter.Tendsto (fun n => ι (KPTestOperator.representative ι hι (s n))) _ _
      convert h1 using 1
      funext n
      exact KPTestOperator.image_representative ι hι (s n)
    · change Filter.Tendsto (fun n => A (s n)) _ _
      exact h2
    · change Filter.Tendsto (fun n => ‖A (s n)‖ ^ 2) _ _
      exact h3
  · exact closedGradientFriedrichsOperator_domain_subset A ha hc
  · intro f
    have heq := (htest ⟨ι f, LinearMap.mem_range_self ι f⟩).choose_spec
    change Δ ⟨ι f, htestmem f⟩ = ι (δ (D f))
    change Δ ⟨ι f, _⟩ = ι (δ (D (KPTestOperator.representative ι hι ⟨ι f, _⟩))) at heq
    rw [KPTestOperator.representative_image] at heq
    exact heq

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspEnds.CoframeNormNaturality
section






noncomputable section
open scoped Classical NumberField BigOperators ContDiff
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContCuspCoframeNaturality

private theorem sum_real_basis {I : Type*} [Fintype I] [DecidableEq I]
    (b : OrthonormalBasis I ℝ (EuclideanSpace ℝ I)) (L : EuclideanSpace ℝ I →L[ℝ] ℝ) :
    ∑ i, (L (b i)) ^ 2 = ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ I)).symm L‖ ^ 2 := by
  simpa only [InnerProductSpace.toDual_symm_apply] using
    b.sum_sq_inner_left ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ I)).symm L)

private theorem sum_complex_basis {I : Type*} [Fintype I] [DecidableEq I]
    (b c : OrthonormalBasis I ℝ (EuclideanSpace ℝ I)) (L : EuclideanSpace ℝ I →L[ℝ] ℂ) :
    ∑ i, ‖L (b i)‖ ^ 2 = ∑ i, ‖L (c i)‖ ^ 2 := by
  have hRe := (sum_real_basis b (Complex.reCLM.comp L)).trans
    (sum_real_basis c (Complex.reCLM.comp L)).symm
  have hIm := (sum_real_basis b (Complex.imCLM.comp L)).trans
    (sum_real_basis c (Complex.imCLM.comp L)).symm
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply] at hRe hIm
  simp only [Complex.sq_norm, Complex.normSq_apply, Finset.sum_add_distrib]
  simpa only [pow_two] using congrArg₂ (· + ·) hRe hIm

private theorem differential_frame (d : ℕ) (f : HyperbolicChart.Space d → ℂ) (x : HyperbolicChart.Space d) (k : Fin d × Fin 3) :
    (CotangentLogCoframe.j d (HyperbolicChart.differential d f x)) k =
      fderiv ℝ f x (CotangentLogCoframe.H d x
        (EuclideanSpace.basisFun _ ℝ k)) := by
  rcases k with ⟨i, k⟩
  fin_cases k
  · have hh : CotangentLogCoframe.H d x (EuclideanSpace.basisFun _ ℝ (i, (0 : Fin 3))) =
        HyperbolicChart.coordinateVector d i 2 := by
      ext ⟨j, k⟩
      fin_cases k <;> simp [CotangentLogCoframe.H, CotangentLogCoframe.C,
        HyperbolicChart.coordinateVector, EuclideanSpace.basisFun_apply, eq_comm]
    change (CotangentLogCoframe.j d (HyperbolicChart.differential d f x)) (i, (0 : Fin 3)) =
      fderiv ℝ f x (CotangentLogCoframe.H d x
        (EuclideanSpace.basisFun _ ℝ (i, (0 : Fin 3))))
    rw [hh]
    simp [CotangentLogCoframe.j, HyperbolicChart.differential,
      HyperbolicChart.coordinateDerivative]
  · have hh : CotangentLogCoframe.H d x (EuclideanSpace.basisFun _ ℝ (i, (1 : Fin 3))) =
        Real.exp (x (i, 2)) • HyperbolicChart.coordinateVector d i 0 := by
      ext ⟨j, k⟩
      fin_cases k <;> simp [CotangentLogCoframe.H, CotangentLogCoframe.C,
        HyperbolicChart.coordinateVector, EuclideanSpace.basisFun_apply, eq_comm]
      split_ifs with h <;> simp_all
    change (CotangentLogCoframe.j d (HyperbolicChart.differential d f x)) (i, (1 : Fin 3)) =
      fderiv ℝ f x (CotangentLogCoframe.H d x
        (EuclideanSpace.basisFun _ ℝ (i, (1 : Fin 3))))
    rw [hh]
    simp [CotangentLogCoframe.j, HyperbolicChart.differential,
      HyperbolicChart.coordinateDerivative, RCLike.real_smul_eq_coe_mul]
  · have hh : CotangentLogCoframe.H d x (EuclideanSpace.basisFun _ ℝ (i, (2 : Fin 3))) =
        Real.exp (x (i, 2)) • HyperbolicChart.coordinateVector d i 1 := by
      ext ⟨j, k⟩
      fin_cases k <;> simp [CotangentLogCoframe.H, CotangentLogCoframe.C,
        HyperbolicChart.coordinateVector, EuclideanSpace.basisFun_apply, eq_comm]
      split_ifs with h <;> simp_all
    change (CotangentLogCoframe.j d (HyperbolicChart.differential d f x)) (i, (2 : Fin 3)) =
      fderiv ℝ f x (CotangentLogCoframe.H d x
        (EuclideanSpace.basisFun _ ℝ (i, (2 : Fin 3))))
    rw [hh]
    simp [CotangentLogCoframe.j, HyperbolicChart.differential,
      HyperbolicChart.coordinateDerivative, RCLike.real_smul_eq_coe_mul]

private theorem differential_norm_isometry (d : ℕ)
    (ψ : HyperbolicChart.Space d → HyperbolicChart.Space d)
    (x : HyperbolicChart.Space d)
    (hψ : DifferentiableAt ℝ ψ x)
    (hm : ∀ v w, HyperbolicChart.metric d (ψ x)
      (fderiv ℝ ψ x v) (fderiv ℝ ψ x w) = HyperbolicChart.metric d x v w)
    (f : HyperbolicChart.Space d → ℂ) (hf : DifferentiableAt ℝ f (ψ x)) :
    (∑ i, ∑ k, ‖HyperbolicChart.differential d (f ∘ ψ) x i k‖ ^ 2) =
    ∑ i, ∑ k, ‖HyperbolicChart.differential d f (ψ x) i k‖ ^ 2 := by
  let Q : EuclideanSpace ℝ (Fin d × Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin d × Fin 3) :=
    (CotangentLogCoframe.C d (ψ x)).toContinuousLinearMap.comp
      ((fderiv ℝ ψ x).comp (CotangentLogCoframe.H d x).toContinuousLinearMap)
  have hQ : ∀ v w, inner ℝ (Q v) (Q w) = inner ℝ v w := by
    intro v w
    change inner ℝ (CotangentLogCoframe.C d (ψ x)
      (fderiv ℝ ψ x (CotangentLogCoframe.H d x v)))
      (CotangentLogCoframe.C d (ψ x) (fderiv ℝ ψ x (CotangentLogCoframe.H d x w))) = _
    rw [CotangentLogCoframe.inner_C, hm, ← CotangentLogCoframe.inner_C]
    simp [CotangentLogCoframe.H]
  let q : EuclideanSpace ℝ (Fin d × Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d × Fin 3) :=
    LinearIsometryEquiv.ofSurjective
      {toLinearMap := Q.toLinearMap,
       norm_map' := (LinearMap.norm_map_iff_inner_map_map Q).2 hQ}
      (by
        apply LinearMap.surjective_of_injective
        exact (show EuclideanSpace ℝ (Fin d × Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d × Fin 3) from
          {toLinearMap := Q.toLinearMap,
           norm_map' := (LinearMap.norm_map_iff_inner_map_map Q).2 hQ}).injective)
  let L := (fderiv ℝ f (ψ x)).comp (CotangentLogCoframe.H d (ψ x)).toContinuousLinearMap
  have hh : ∀ v, fderiv ℝ ψ x (CotangentLogCoframe.H d x v) =
      CotangentLogCoframe.H d (ψ x) (q v) := by
    intro v
    apply (CotangentLogCoframe.C d (ψ x)).injective
    simp only [CotangentLogCoframe.H, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hsum := sum_complex_basis ((EuclideanSpace.basisFun (Fin d × Fin 3) ℝ).map q)
    (EuclideanSpace.basisFun (Fin d × Fin 3) ℝ) L
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hsum
  convert hsum using 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    rw [← CotangentLogCoframe.j_apply d (HyperbolicChart.differential d (f ∘ ψ) x) i k,
      differential_frame, fderiv_comp x hf hψ]
    simp only [ContinuousLinearMap.comp_apply, hh, OrthonormalBasis.map_apply, L]
    rfl
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    rw [← CotangentLogCoframe.j_apply d (HyperbolicChart.differential d f (ψ x)) i k,
      differential_frame]
    rfl

 def rationalCoordinates (F : Type) [Field F] [NumberField F]
    (places : Fin (KPContCotangentActualOverlap.d F) ≃ Fin (KPCuspLogShape.dimension F))
    (σ : KPCuspArithmetic.PGL2 F) (x : HyperbolicChart.Space (KPContCotangentActualOverlap.d F)) :=
  KPContCotangentActualOverlap.labeledAInv places
    (σ • KPContCotangentActualOverlap.labeledA places x)

private theorem rational_smooth_metric (F : Type) [Field F] [NumberField F]
    (places : Fin (KPContCotangentActualOverlap.d F) ≃ Fin (KPCuspLogShape.dimension F))
    (σ : KPCuspArithmetic.PGL2 F) :
    ContDiff ℝ (⊤ : ℕ∞) (rationalCoordinates F places σ) ∧
      ∀ x v w, HyperbolicChart.metric (KPContCotangentActualOverlap.d F)
        (rationalCoordinates F places σ x) (fderiv ℝ (rationalCoordinates F places σ) x v)
        (fderiv ℝ (rationalCoordinates F places σ) x w) =
        HyperbolicChart.metric (KPContCotangentActualOverlap.d F) x v w := by
  obtain ⟨B, hB⟩ := Matrix.ProjGenLinGroup.mk_surjective σ
  let n := KPContCotangentActualOverlap.d F
  let A := CotangentLogCoframe.A n
  let g := fun k => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F (places k)).embedding B
  have he : rationalCoordinates F places σ = fun x => A.symm (KPArch.productAction n g (A x)) := by
    funext x
    rw [← hB]
    unfold rationalCoordinates KPContCotangentActualOverlap.labeledAInv
    rw [show Matrix.ProjGenLinGroup.mk B • KPContCotangentActualOverlap.labeledA places x =
      KPCuspSiegel.action F (Matrix.ProjGenLinGroup.mk B)
        (KPContCotangentActualOverlap.labeledA places x) from rfl, KPCuspSiegel.action_mk]
    congr 1
    funext k
    simp [KPCuspSiegel.glAction, KPArch.productAction, KPContCotangentActualOverlap.labeledA, g, A]
    rfl
  rw [he]
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x => A.symm (KPArch.productAction n g (A x))) :=
    A.symm.contDiff.comp (((KPArch.productAction_contDiff n g).of_le
      (show (⊤ : ℕ∞) ≤ (⊤ : ℕ∞ω) from le_top)).comp A.contDiff)
  refine ⟨hs, ?_⟩
  have hquad : ∀ x v, HyperbolicChart.metric n (A.symm (KPArch.productAction n g (A x)))
      (fderiv ℝ (fun x => A.symm (KPArch.productAction n g (A x))) x v)
      (fderiv ℝ (fun x => A.symm (KPArch.productAction n g (A x))) x v) =
      HyperbolicChart.metric n x v v := by
    intro x v
    have hder := A.symm.hasFDerivAt.comp x
      (((KPArch.productAction_contDiff n g).differentiable (by simp) (A x)).hasFDerivAt.comp x
        A.hasFDerivAt)
    change HasFDerivAt (fun x => A.symm (KPArch.productAction n g (A x))) _ x at hder
    rw [← CotangentLogCoframe.metric_A, hder.fderiv]
    change KPArch.metric n (A (A.symm (KPArch.productAction n g (A x))))
      (A ((A.symm.toContinuousLinearMap.comp
        ((fderiv ℝ (KPArch.productAction n g) (A x)).comp A.toContinuousLinearMap)) v)) = _
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    exact (KPArch.metric_invariant n g (A x) (A v)).trans (CotangentLogCoframe.metric_A n x v)
  have hpolar : ∀ x u w, HyperbolicChart.metric n x (u+w) (u+w) =
      HyperbolicChart.metric n x u u + 2 * HyperbolicChart.metric n x u w +
        HyperbolicChart.metric n x w w := by
    intro x u w
    simp only [← CotangentLogCoframe.inner_C, map_add, inner_add_left, inner_add_right,
      real_inner_comm (CotangentLogCoframe.C n x w) (CotangentLogCoframe.C n x u)]
    ring
  intro x v w
  have hp := hquad x (v+w)
  rw [map_add, hpolar, hpolar, hquad x v, hquad x w] at hp
  linarith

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

private theorem shrink_at (i : Fin (H.atlas U).componentCount) (p : KPCuspGenuineMonodromy.SymmetricSpace F) :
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

private theorem pairing_at_arch (f : S_U F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (y : KPCuspGenuineMonodromy.SymmetricSpace F) :
    (∑ j : Fin (d F), ∑ k : Fin 3,
      ‖HyperbolicChart.differential (d F)
        (fun x => (scalarSections f i).val (labeledA (placeEquiv F ζ hζ) x))
        (labeledAInv (placeEquiv F ζ hζ) y) j k‖ ^ 2) =
    (∑ j : Fin (d F), KPContActualSectorFriedrichsSynthesis.placePair (D_U f) (D_U f) j
      ((H.atlas U).components ⟨i, Quotient.mk _ y⟩)).re := by
  obtain ⟨a, hi, hcenter, hy⟩ := shrink_at (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H) i y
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

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

set_option linter.unusedVariables false in

theorem actual_cusp_coframe_placePair
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (f : KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H)
    (c : KPMsFixedHaarDisintegration.CuspIndex (H.atlas U))
    (p : KPCuspCharts.Cross F) (t : ℝ) :
    (∑ i : Fin (KPContCotangentActualOverlap.d F), ∑ k : Fin 3,
      ‖HyperbolicChart.differential (KPContCotangentActualOverlap.d F)
        (fun x => ((KPContActualSectorSmoothTestModules.scalarSections f) c.1).val
          (((H.atlas U).cuspAtlas c.1).representative c.2 •
            KPContCotangentActualOverlap.labeledA
              (KPContCotangentActualOverlap.placeEquiv F ζ hζ) x))
        (KPContCotangentActualOverlap.labeledAInv
          (KPContCotangentActualOverlap.placeEquiv F ζ hζ)
          (KPCuspCharts.toArch F (p, t))) i k‖ ^ 2) =
    (∑ i : Fin (KPContCotangentActualOverlap.d F),
      KPContActualSectorFriedrichsSynthesis.placePair
        (KPContActualSectorTestDifferentialDescent.D_U f)
        (KPContActualSectorTestDifferentialDescent.D_U f) i
        ((H.atlas U).components ⟨c.1, Quotient.mk _
          (KPContSectorSmoothFramesSupport.cuspPoint F ζ hζ U R P H c.1 c.2 (p, t))⟩)).re := by
  let places := placeEquiv F ζ hζ
  let σ := ((H.atlas U).cuspAtlas c.1).representative c.2
  let z := KPCuspCharts.toArch F (p,t)
  let x := labeledAInv places z
  let ψ := rationalCoordinates F places σ
  let g : KPContCotangentActualOverlap.M F → ℂ := fun x => (scalarSections f c.1).val (labeledA places x)
  have hA : ∀ y : KPCuspGenuineMonodromy.SymmetricSpace F,
      labeledA places (labeledAInv places y) = y := by
    intro y
    funext k
    simp [labeledA, labeledAInv]
  have he : (fun x => (scalarSections f c.1).val (σ • labeledA places x)) = g ∘ ψ := by
    funext y
    change (scalarSections f c.1).val (σ • labeledA places y) =
      (scalarSections f c.1).val (labeledA places (labeledAInv places (σ • labeledA places y)))
    rw [hA]
  have hsm := rational_smooth_metric F places σ
  have hg : DifferentiableAt ℝ g (ψ x) := by
    have hsg : ContDiff ℝ (⊤ : ℕ∞) (scalarSections f c.1).val :=
      (Classical.choose_spec (scalar_gluing f)).1.1 c.1
    have hla : ContDiff ℝ (⊤ : ℕ∞) (labeledA places) := by
      apply contDiff_pi.mpr
      intro k
      exact (ContinuousLinearMap.proj (places.symm k) : KPArch.Space (d F) →L[ℝ] KPArch.H3).contDiff.comp
        (CotangentLogCoframe.A (d F)).contDiff
    exact (hsg.comp hla).differentiable (by simp) |>.differentiableAt
  have hn := differential_norm_isometry (d F) ψ x
    (hsm.1.differentiable (by simp) |>.differentiableAt) (hsm.2 x) g hg
  change (∑ i, ∑ k, ‖HyperbolicChart.differential (d F)
    (fun x => (scalarSections f c.1).val (σ • labeledA places x)) x i k‖ ^ 2) = _
  rw [he, hn]
  have hx : ψ x = labeledAInv places (σ • z) := by
    change labeledAInv places (σ • labeledA places (labeledAInv places z)) = _
    rw [hA]
  rw [hx]
  exact pairing_at_arch f c.1 (σ • z)

end DedekindZetaZeroFree.KPContCuspCoframeNaturality

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.FunctionalAnalysis.DenseLinearExtension
section






set_option maxHeartbeats 1000000

noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCotangentBoundedScalarMultiplier

open KPContActualSectorSmoothTestModules KPContActualSectorTestEmbeddings
open KPContActualSectorTestDifferentialDescent
open KPContActualCotangentMeasurableFamilies
open KPContActualCotangentIntrinsicHilbertIntegral

private theorem dense_linear_extension {S V : Type*} [AddCommGroup S] [Module ℂ S]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (e f : S →ₗ[ℂ] V) (hd : DenseRange e) (B : ℝ) (hB : 0 ≤ B)
    (hn : ∀ x, ‖f x‖ ≤ B * ‖e x‖) :
    ∃ N : V →L[ℂ] V, ‖N‖ ≤ B ∧ ∀ x, N (e x) = f x := by
  refine ⟨f.extendOfNorm e, ?_, ?_⟩
  · exact LinearMap.opNorm_extendOfNorm_le hd hB hn
  · exact LinearMap.extendOfNorm_eq hd ⟨B, hn⟩

theorem exists_multiplier
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (η : RealSmoothCutoff F ζ hζ U R P H)
    (B : ℝ) (hB : 0 ≤ B) (hη : ∀ x, |η.val x| ≤ B) :
    ∃ N : KPContActualSectorCotangentL2.V F ζ hζ U R P H →L[ℂ]
        KPContActualSectorCotangentL2.V F ζ hζ U R P H,
      ‖N‖ ≤ B ∧ ∀ W : T_U F ζ hζ U R P H,
        N (j W) = j (cotangentMultiply η W) := by
  classical
  have hdense : DenseRange (j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)) :=
    KPContActualSectorFriedrichsSynthesis.cotangentDense F ζ hζ U R P H μG hμG hR realization
  let f : T_U F ζ hζ U R P H →ₗ[ℂ] KPContActualSectorCotangentL2.V F ζ hζ U R P H :=
    (j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)).comp (cotangentMultiply η)
  have hnorm : ∀ W : T_U F ζ hζ U R P H,
      ‖f W‖ ≤ B * ‖j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H) W‖ := by
    intro W
    have hns : ∀ x : KPFiniteCuspAtlas.rawXU F ζ hζ U,
        (normSquare (cotangentMultiply η W).val x : ℝ)
          = (η.val x)^2 * (normSquare W.val x : ℝ) := by
      intro x
      obtain ⟨a, y, hy⟩ := KPContActualGlobalGreen.base_covered (F := F) (ζ := ζ)
        (hζ := hζ) (U := U) (R := R) (P := P) (H := H) x
      rw [← hy, normSquare_chart, normSquare_chart]
      simp only [NNReal.coe_pow, coe_nnnorm]
      rw [show (coefficient (cotangentMultiply η W) a y)
          = (η.val (KPContCotangentOverlapRationalBranches.q a y.val) : ℂ)
              • coefficient W.val a y from rfl]
      rw [norm_smul, mul_pow,
        show ‖((η.val (KPContCotangentOverlapRationalBranches.q a y.val) : ℝ) : ℂ)‖
            = |η.val (KPContCotangentOverlapRationalBranches.q a y.val)| from by simp,
        sq_abs]
    have hr1 : toAeQuotient (cotangentSquareFamily (cotangentMultiply η W))
        = intrinsicClass (KPContActualSectorCotangentL2.chosenCover F ζ hζ U R P H)
            (j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)
              (cotangentMultiply η W)) := by
      rw [show j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)
            (cotangentMultiply η W)
          = KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H
              (cotangentSquareFamily (cotangentMultiply η W)) from rfl]
      rfl
    have hr2 : toAeQuotient (cotangentSquareFamily W)
        = intrinsicClass (KPContActualSectorCotangentL2.chosenCover F ζ hζ U R P H)
            (j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H) W) := by
      rw [show j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H) W
          = KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H
              (cotangentSquareFamily W) from rfl]
      rfl
    have h1 := norm_sq_eq_integral (KPContActualSectorCotangentL2.chosenCover F ζ hζ U R P H)
      (j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H) (cotangentMultiply η W))
      (cotangentSquareFamily (cotangentMultiply η W)) hr1
    have h2 := norm_sq_eq_integral (KPContActualSectorCotangentL2.chosenCover F ζ hζ U R P H)
      (j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H) W)
      (cotangentSquareFamily W) hr2
    have h1' : ‖j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)
          (cotangentMultiply η W)‖^2
        = ∫ x, (η.val x)^2 * (normSquare W.val x : ℝ)
            ∂(KPContActualSectorCotangentL2.muU F ζ hζ U R P) := by
      rw [h1]
      apply integral_congr_ae
      filter_upwards with x
      exact hns x
    have h2' : ‖j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H) W‖^2
        = ∫ x, (normSquare W.val x : ℝ)
            ∂(KPContActualSectorCotangentL2.muU F ζ hζ U R P) := by
      rw [h2]
      apply integral_congr_ae
      filter_upwards with x
      rfl
    have hle : (∫ x, (η.val x)^2 * (normSquare W.val x : ℝ)
          ∂(KPContActualSectorCotangentL2.muU F ζ hζ U R P))
        ≤ ∫ x, B^2 * (normSquare W.val x : ℝ)
            ∂(KPContActualSectorCotangentL2.muU F ζ hζ U R P) := by
      apply integral_mono_of_nonneg
      · filter_upwards with x
        positivity
      · exact (integrable_normSquare (cotangentSquareFamily W)).const_mul (B^2)
      · filter_upwards with x
        have habs := abs_le.mp (hη x)
        have hx : (η.val x)^2 ≤ B^2 := by nlinarith [habs.1, habs.2, hB]
        have hns0 : (0:ℝ) ≤ (normSquare W.val x : ℝ) := by positivity
        nlinarith [hx, hns0]
    have hkey : ‖j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)
          (cotangentMultiply η W)‖^2
        ≤ B^2 * ‖j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H) W‖^2 := by
      rw [h1', h2']
      calc (∫ x, (η.val x)^2 * (normSquare W.val x : ℝ)
            ∂(KPContActualSectorCotangentL2.muU F ζ hζ U R P))
          ≤ ∫ x, B^2 * (normSquare W.val x : ℝ)
              ∂(KPContActualSectorCotangentL2.muU F ζ hζ U R P) := hle
        _ = B^2 * ∫ x, (normSquare W.val x : ℝ)
              ∂(KPContActualSectorCotangentL2.muU F ζ hζ U R P) := integral_const_mul _ _
    have hbound : ‖j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)
          (cotangentMultiply η W)‖
        ≤ B * ‖j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H) W‖ := by
      calc ‖j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)
            (cotangentMultiply η W)‖
          = Real.sqrt (‖j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)
              (cotangentMultiply η W)‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((B * ‖j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H) W‖)^2) :=
            Real.sqrt_le_sqrt (by rw [mul_pow]; exact hkey)
        _ = B * ‖j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H) W‖ :=
            Real.sqrt_sq (by positivity)
    show ‖f W‖ ≤ B * ‖j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H) W‖
    rw [show f W = j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)
        (cotangentMultiply η W) from rfl]
    exact hbound
  let e : T_U F ζ hζ U R P H →ₗ[ℂ] KPContActualSectorCotangentL2.V F ζ hζ U R P H :=
    j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)
  let cover := KPContActualSectorCotangentL2.chosenCover F ζ hζ U R P H
  exact @dense_linear_extension (T_U F ζ hζ U R P H)
    (KPContActualSectorCotangentL2.V F ζ hζ U R P H)
    (inferInstance : AddCommGroup (T_U F ζ hζ U R P H))
    (inferInstance : Module ℂ (T_U F ζ hζ U R P H))
    (intrinsicNormedAddCommGroup cover) (intrinsicNormedSpace cover)
    (intrinsicCompleteSpace cover) e f hdense B hB hnorm

end DedekindZetaZeroFree.KPContActualCotangentBoundedScalarMultiplier

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.GenuineSectors.CutoffMultipliers
section







noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualSquareEndPartition

open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

abbrev Cutoff := RealSmoothCutoff F ζ hζ U R P H

structure SectorMultiplier (η : Cutoff F ζ hζ U R P H) where
  op : KPContSectorClosedLpSubspace.H F ζ hζ R U →L[ℂ]
    KPContSectorClosedLpSubspace.H F ζ hζ R U
  ae_apply : ∀ u : KPContSectorClosedLpSubspace.H F ζ hζ R U,
    ((op u).val : KPContSectorCoveredQuotientVocabulary.CoveredSpherical F ζ hζ U → ℂ)
      =ᵐ[KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U]
    fun x => (η.val (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x) : ℂ) *
      (u.val : KPContSectorCoveredQuotientVocabulary.CoveredSpherical F ζ hζ U → ℂ) x
  test_commutes : ∀ f : S_U F ζ hζ U R P H,
    op (KPContActualSectorTestEmbeddings.iota f) =
      KPContActualSectorTestEmbeddings.iota (scalarMultiply η f)
  ordinary_central_invariant : ∀ (ε : rootsOfUnity 3 F)
      (x : KPContSectorCoveredQuotientVocabulary.CoveredSpherical F ζ hζ U),
    η.val (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U
      (KPContSectorCoveredQuotientVocabulary.z F ζ hζ U ε x)) =
      η.val (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x)
  genuine_unchanged : ∀ (f : KPContSectorScalarLineAlgebra.GenuineCoveredScalars F ζ hζ U)
      (ε : rootsOfUnity 3 F)
      (x : KPContSectorCoveredQuotientVocabulary.CoveredSpherical F ζ hζ U),
    (η.val (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U
      (KPContSectorCoveredQuotientVocabulary.z F ζ hζ U ε x)) : ℂ) *
      f.val (KPContSectorCoveredQuotientVocabulary.z F ζ hζ U ε x) =
    (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
      ((η.val (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x) : ℂ) * f.val x)

end DedekindZetaZeroFree.KPContActualSquareEndPartition

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Friedrichs.ClosedGradientCutoffProduct
section








noncomputable section
set_option maxHeartbeats 1000000
open scoped Classical NumberField ENNReal NNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualFormCutoffClosedProduct

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContActualSectorSmoothTestModules KPContActualSectorTestEmbeddings
open KPContActualSectorTestDifferentialDescent KPContActualSquareEndPartition
open KPContActualCotangentMeasurableFamilies KPContCotangentOverlapRationalBranches
open KPContActualSectorCotangentL2 KPContActualCotangentIntrinsicHilbertIntegral
open KPContActualCotangentCountableShrinking

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
variable (hR : R.adelicHaar = μG)
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)

local notation "D" => KPContActualSectorFriedrichsSynthesis.A_U
  F ζ hζ U R P H μG hμG hR realization
local notation "𝓗" => KPContSectorClosedLpSubspace.H F ζ hζ R U
local notation "𝓥" => KPContActualSectorCotangentL2.V F ζ hζ U R P H

include μG hμG hR realization

 theorem graphTest_mem (f : S_U F ζ hζ U R P H) :
    WithLp.toLp 2 (iota f, j (D_U f)) ∈ closedGradientGraph D := by
  change (iota f, j (D_U f)) ∈ (D).closure.graph
  apply LinearPMap.le_graph_of_le (D).le_closure
  have hg := (D).mem_graph ⟨iota f, LinearMap.mem_range_self iota f⟩
  simpa only [KPContActualSectorFriedrichsSynthesis.A_U,
    KPTestOperator.descend_image] using hg

def graphTestLift (f : S_U F ζ hζ U R P H) : ClosedGradientSpace D :=
  ⟨WithLp.toLp 2 (iota f, j (D_U f)),
    graphTest_mem F ζ hζ U R P H μG hμG hR realization f⟩

def graphTestLinear : S_U F ζ hζ U R P H →ₗ[ℂ] ClosedGradientSpace D where
  toFun f := graphTestLift F ζ hζ U R P H μG hμG hR realization f
  map_add' f g := by
    apply Subtype.ext
    apply WithLp.ofLp_injective
    simp [graphTestLift, map_add, WithLp.toLp_add, WithLp.ofLp_add, WithLp.ofLp_toLp]
  map_smul' c f := by
    apply Subtype.ext
    apply WithLp.ofLp_injective
    simp [graphTestLift, map_smul, WithLp.toLp_smul, WithLp.ofLp_smul, WithLp.ofLp_toLp]

private theorem fst_embedding (w : ClosedGradientSpace D) :
    closedGradientEmbedding D w = (WithLp.ofLp (w : WithLp 2 (𝓗 × 𝓥))).1 := by
  simp [closedGradientEmbedding, WithLp.fstL]

private theorem closedGradientEmbedding_graphTestLift (f : S_U F ζ hζ U R P H) :
    closedGradientEmbedding D (graphTestLift F ζ hζ U R P H μG hμG hR realization f)
      = iota f := by
  rw [fst_embedding F ζ hζ U R P H μG hμG hR realization]
  simp [graphTestLift, WithLp.ofLp_toLp]

private theorem closedGradientEmbedding_graphTestLinear (f : S_U F ζ hζ U R P H) :
    closedGradientEmbedding D (graphTestLinear F ζ hζ U R P H μG hμG hR realization f)
      = iota f := by
  rw [show graphTestLinear F ζ hζ U R P H μG hμG hR realization f
    = graphTestLift F ζ hζ U R P H μG hμG hR realization f from rfl]
  exact closedGradientEmbedding_graphTestLift F ζ hζ U R P H μG hμG hR realization f

private theorem graphTestLinear_dense :
    DenseRange (graphTestLinear F ζ hζ U R P H μG hμG hR realization) := by
  intro w
  rw [mem_closure_iff_seq_limit]
  have hprops := kp_cont_actual_sector_friedrichs_synthesis F ζ hζ μG hμG U R hR P H realization
  have hemb := closedGradientEmbedding_properties D hprops.gradient_dense hprops.gradient_closable
  have hmem : (WithLp.linearEquiv 2 ℂ (𝓗 × 𝓥)) (w : WithLp 2 (𝓗 × 𝓥)) ∈ (D).closure.graph :=
    w.property
  obtain ⟨hv, hvv⟩ := (D).closure.mem_graph_iff.mp hmem
  rw [WithLp.coe_linearEquiv] at hvv
  have hfd : closedGradientEmbedding D w = (WithLp.ofLp (w : WithLp 2 (𝓗 × 𝓥))).1 :=
    fst_embedding F ζ hζ U R P H μG hμG hR realization w
  have hu : closedGradientEmbedding D w ∈ (D).closure.domain := by
    rw [hfd, ← hvv.1]
    exact hv.property
  obtain ⟨s, hs1, hs2, -⟩ := hprops.form_core ⟨closedGradientEmbedding D w, hu⟩
  refine ⟨fun n => graphTestLinear F ζ hζ U R P H μG hμG hR realization (s n),
    fun n => ⟨s n, rfl⟩, ?_⟩
  rw [tendsto_subtype_rng]
  have hw : (w : WithLp 2 (𝓗 × 𝓥)) =
      WithLp.toLp 2 (closedGradientEmbedding D w,
        (D).closure ⟨closedGradientEmbedding D w, hu⟩) := by
    apply WithLp.ofLp_injective
    rw [WithLp.ofLp_toLp]
    apply Prod.ext
    · exact hfd.symm
    · rw [← hvv.2]
      congr 1
      exact Subtype.ext (hvv.1.trans hfd.symm)
  rw [hw]
  have hpair : Filter.Tendsto (fun n => (iota (s n), j (D_U (s n)))) Filter.atTop
      (nhds ((closedGradientEmbedding D w),
        (D).closure ⟨closedGradientEmbedding D w, hu⟩)) := hs1.prodMk_nhds hs2
  refine ((WithLp.prod_continuous_toLp 2 𝓗 𝓥).tendsto _).comp hpair

private theorem j_norm_sq (η : RealSmoothCutoff F ζ hζ U R P H) (f : S_U F ζ hζ U R P H) :
    ‖j (cutoffGradientTimes η f)‖ ^ 2 =
      ∫ x, (normSquare (cutoffGradientTimes η f).val x : ℝ)
        ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P := by
  have hV := kp_cont_actual_sector_cotangent_l2 F ζ hζ μG hμG U R hR P H realization
  have h := hV.norm_integral (j (cutoffGradientTimes η f))
    (cotangentSquareFamily (cutoffGradientTimes η f)) rfl
  simpa [cotangentSquareFamily] using h

private theorem iota_norm_sq (f : S_U F ζ hζ U R P H) :
    ‖iota f‖ ^ 2 =
      ∫ x, (scalarPair f f x).re ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P := by
  have hE := kp_cont_actual_sector_test_embeddings F ζ hζ μG hμG U R hR P H realization
  have hint := hE.scalar_pair_integrable f f
  have hstep : (∫ x, (scalarPair f f x).re
        ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P) =
      ∫ x, Complex.reCLM (scalarPair f f x)
        ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P := by
    simp [Complex.reCLM_apply]
  rw [hstep, ContinuousLinearMap.integral_comp_comm Complex.reCLM hint,
    ← hE.scalar_inner f f, Complex.reCLM_apply]
  have hz : inner ℂ (iota f) (iota f) = ((‖iota f‖ : ℂ)) ^ 2 :=
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (iota f)
  rw [hz, ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem normSquare_cutoffGradientTimes_le
    (η : RealSmoothCutoff F ζ hζ U R P H) (D₀ : ℝ) (hD₀ : 0 ≤ D₀)
    (hdη : ∀ (a : ActualChart (U := U) (H := H))
      (y : KPContCotangentOverlapRationalBranches.omega a),
      ‖cutoffDifferential η a y‖ ≤ D₀)
    (f : S_U F ζ hζ U R P H) (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    ((normSquare (cutoffGradientTimes η f).val x : ℝ≥0) : ℝ) ≤
      D₀ ^ 2 * (scalarPair f f x).re := by
  have hE := kp_cont_actual_sector_test_embeddings F ζ hζ μG hμG U R hR P H realization
  obtain ⟨cov⟩ := (kp_cont_actual_cotangent_countable_shrinking F ζ hζ U R P H).2
  have hcov : ∀ x : KPFiniteCuspAtlas.rawXU F ζ hζ U,
      ∃ n, x ∈ (cov.chart n).baseDomain := by
    intro x
    have h := cov.covers
    rw [Set.eq_univ_iff_forall] at h
    simpa [Set.mem_iUnion] using h x
  obtain ⟨n, hn⟩ := hcov x
  obtain ⟨y, hy⟩ := hn
  let x' : KPContCotangentActualOverlap.M F :=
    KPContCotangentActualOverlap.labeledAInv
      (KPContCotangentActualOverlap.placeEquiv F ζ hζ) y.val
  have hx' : KPContCotangentActualOverlap.labeledA
      (KPContCotangentActualOverlap.placeEquiv F ζ hζ) x' = y.val := by
    funext k
    show (CotangentLogCoframe.A (KPContCotangentActualOverlap.d F))
        ((CotangentLogCoframe.A (KPContCotangentActualOverlap.d F)).symm
          (fun k' => y.val (KPContCotangentActualOverlap.placeEquiv F ζ hζ k')))
        ((KPContCotangentActualOverlap.placeEquiv F ζ hζ).symm k) = y.val k
    rw [ContinuousLinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hmem : x' ∈ omega (cov.chart n) := by
    show KPContCotangentActualOverlap.labeledA
      (KPContCotangentActualOverlap.placeEquiv F ζ hζ) x' ∈ (cov.chart n).domain
    rw [hx']; exact y.property
  let x'' : omega (cov.chart n) := ⟨x', hmem⟩
  have hqx : q (cov.chart n) x''.val = x := by
    rw [← hy]
    unfold KPContCotangentOverlapRationalBranches.q ShrunkChart.toBase
    rw [hx']
  rw [← hqx, normSquare_chart (cutoffGradientTimes η f).val (cov.chart n) x'']
  have hsp : (scalarPair f f (q (cov.chart n) x''.val)).re
      = ‖f.val (cov.chart n) x''‖ ^ 2 := by
    rw [hE.scalar_pair_chart f f (cov.chart n) x'']
    have hz : inner ℂ (f.val (cov.chart n) x'') (f.val (cov.chart n) x'')
        = ((‖f.val (cov.chart n) x''‖ : ℂ)) ^ 2 :=
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
    rw [hz, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hns : ((‖coefficient (cutoffGradientTimes η f).val (cov.chart n) x''‖₊ ^ 2
        : ℝ≥0) : ℝ)
      = ‖f.val (cov.chart n) x''‖ ^ 2
        * ‖cutoffDifferential η (cov.chart n) x''‖ ^ 2 := by
    have hc : coefficient (cutoffGradientTimes η f).val (cov.chart n) x''
        = f.val (cov.chart n) x'' • cutoffDifferential η (cov.chart n) x'' := rfl
    have hcoe : ((‖coefficient (cutoffGradientTimes η f).val (cov.chart n) x''‖₊ ^ 2
        : ℝ≥0) : ℝ) = ‖coefficient (cutoffGradientTimes η f).val (cov.chart n) x''‖ ^ 2 := by
      rw [NNReal.coe_pow]
      rfl
    rw [hcoe, hc, norm_smul]
    ring
  rw [hns, hsp]
  have h1 : ‖cutoffDifferential η (cov.chart n) x''‖ ^ 2 ≤ D₀ ^ 2 := by
    nlinarith [hdη (cov.chart n) x'',
      norm_nonneg (cutoffDifferential η (cov.chart n) x''), hD₀]
  nlinarith [h1, sq_nonneg ‖f.val (cov.chart n) x''‖]

private theorem cutoffGradientTimes_norm_bound
    (η : RealSmoothCutoff F ζ hζ U R P H) (D₀ : ℝ) (hD₀ : 0 ≤ D₀)
    (hdη : ∀ (a : ActualChart (U := U) (H := H))
      (y : KPContCotangentOverlapRationalBranches.omega a),
      ‖cutoffDifferential η a y‖ ≤ D₀)
    (f : S_U F ζ hζ U R P H) :
    ‖j (cutoffGradientTimes η f)‖ ≤ D₀ * ‖iota f‖ := by
  have hE := kp_cont_actual_sector_test_embeddings F ζ hζ μG hμG U R hR P H realization
  have hint := hE.scalar_pair_integrable f f
  have hW : Integrable
      (fun x => ((normSquare (cutoffGradientTimes η f).val x : ℝ≥0) : ℝ))
      (KPContActualSectorCotangentL2.muU F ζ hζ U R P) :=
    KPContActualCotangentIntrinsicHilbertIntegral.integrable_normSquare
      (cotangentSquareFamily (cutoffGradientTimes η f))
  have h2 : Integrable (fun x => D₀ ^ 2 * (scalarPair f f x).re)
      (KPContActualSectorCotangentL2.muU F ζ hζ U R P) :=
    hint.re.const_mul _
  have hmain : ‖j (cutoffGradientTimes η f)‖ ^ 2 ≤ D₀ ^ 2 * ‖iota f‖ ^ 2 := by
    rw [j_norm_sq F ζ hζ U R P H μG hμG hR realization η f,
      iota_norm_sq F ζ hζ U R P H μG hμG hR realization f]
    calc ∫ x, ((normSquare (cutoffGradientTimes η f).val x : ℝ≥0) : ℝ)
          ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P
        ≤ ∫ x, D₀ ^ 2 * (scalarPair f f x).re
          ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P :=
          integral_mono hW h2 (fun x => normSquare_cutoffGradientTimes_le F ζ hζ U R P H μG hμG
            hR realization η D₀ hD₀ hdη f x)
      _ = D₀ ^ 2 * ∫ x, (scalarPair f f x).re
          ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P :=
          integral_const_mul _ _
  have hsq : (D₀ * ‖iota f‖) ^ 2 = D₀ ^ 2 * ‖iota f‖ ^ 2 := by ring
  nlinarith [hmain, hsq, norm_nonneg (j (cutoffGradientTimes η f)),
    mul_nonneg hD₀ (norm_nonneg (iota f))]

private theorem exists_scalar_to_cotangent
    (η : RealSmoothCutoff F ζ hζ U R P H) (D₀ : ℝ) (hD₀ : 0 ≤ D₀)
    (hdη : ∀ (a : ActualChart (U := U) (H := H))
      (y : KPContCotangentOverlapRationalBranches.omega a),
      ‖cutoffDifferential η a y‖ ≤ D₀) :
    ∃ C : 𝓗 →L[ℂ] 𝓥, ‖C‖ ≤ D₀ ∧
      ∀ f : S_U F ζ hζ U R P H, C (iota f) = j (cutoffGradientTimes η f) := by
  have hdense := KPContActualSectorFriedrichsSynthesis.scalarDense
    F ζ hζ U R P H μG hμG hR realization
  have hbound : ∀ f : S_U F ζ hζ U R P H,
      ‖(j.comp (cutoffGradientTimes η)) f‖ ≤ D₀ * ‖iota f‖ :=
    fun f => cutoffGradientTimes_norm_bound F ζ hζ U R P H μG hμG hR realization
      η D₀ hD₀ hdη f
  refine ⟨LinearMap.extendOfNorm (σ₁₂ := RingHom.id ℂ)
    ((j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)).comp (cutoffGradientTimes η))
    (iota (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)), ?_, ?_⟩
  · exact LinearMap.opNorm_extendOfNorm_le hdense hD₀ hbound
  · intro f
    exact LinearMap.extendOfNorm_eq hdense ⟨D₀, hbound⟩ f

private theorem graphTestLinear_bound
    (η : RealSmoothCutoff F ζ hζ U R P H) (M : SectorMultiplier F ζ hζ U R P H η)
    (B D₀ : ℝ) (hB : 0 ≤ B) (hD₀ : 0 ≤ D₀)
    (hη : ∀ x, |η.val x| ≤ B)
    (hdη : ∀ (a : ActualChart (U := U) (H := H))
      (y : KPContCotangentOverlapRationalBranches.omega a),
      ‖cutoffDifferential η a y‖ ≤ D₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : S_U F ζ hζ U R P H,
      ‖graphTestLinear F ζ hζ U R P H μG hμG hR realization (scalarMultiply η f)‖
        ≤ K * ‖graphTestLinear F ζ hζ U R P H μG hμG hR realization f‖ := by
  obtain ⟨C, hCnorm, hCeq⟩ := exists_scalar_to_cotangent F ζ hζ U R P H μG hμG hR realization
    η D₀ hD₀ hdη
  obtain ⟨N, hNnorm, hNeq⟩ := KPContActualCotangentBoundedScalarMultiplier.exists_multiplier
    F ζ hζ U R P H μG hμG hR realization η B hB hη
  have hdp := fun f => (kp_cont_actual_sector_test_differential_descent F ζ hζ μG hμG U R hR P H
    realization).differential_product η f
  have hM0 : (0 : ℝ) ≤ ‖M.op‖ := ContinuousLinearMap.opNorm_nonneg M.op
  refine ⟨‖M.op‖ + B + D₀, add_nonneg (add_nonneg hM0 hB) hD₀, ?_⟩
  intro f
  have hnormsq : ∀ g : S_U F ζ hζ U R P H,
      ‖graphTestLinear F ζ hζ U R P H μG hμG hR realization g‖ ^ 2
        = ‖iota g‖ ^ 2 + ‖j (D_U g)‖ ^ 2 := by
    intro g
    have hv : (graphTestLinear F ζ hζ U R P H μG hμG hR realization g :
        WithLp 2 (𝓗 × 𝓥)) = WithLp.toLp 2 (iota g, j (D_U g)) := rfl
    rw [show ‖graphTestLinear F ζ hζ U R P H μG hμG hR realization g‖
        = ‖(graphTestLinear F ζ hζ U R P H μG hμG hR realization g : WithLp 2 (𝓗 × 𝓥))‖
        from rfl, hv, WithLp.prod_norm_sq_eq_of_L2]
    simp
  set a : ℝ := ‖iota f‖ with ha
  set b : ℝ := ‖j (D_U f)‖ with hb
  have ha0 : 0 ≤ a := by rw [ha]; exact norm_nonneg _
  have hb0 : 0 ≤ b := by rw [hb]; exact norm_nonneg _
  set G : ℝ := ‖graphTestLinear F ζ hζ U R P H μG hμG hR realization f‖ with hG
  have hG0 : 0 ≤ G := by rw [hG]; exact norm_nonneg _
  have hG2 : G ^ 2 = a ^ 2 + b ^ 2 := by rw [hG, hnormsq f, ha, hb]
  have haG : a ≤ G := by nlinarith [ha0, hb0, hG2]
  have hbG : b ≤ G := by nlinarith [ha0, hb0, hG2]
  have hgrad : j (D_U (scalarMultiply η f)) = N (j (D_U f)) + C (iota f) := by
    rw [hdp f, map_add, hNeq (D_U f), hCeq f]
  have hX : ‖iota (scalarMultiply η f)‖ ≤ ‖M.op‖ * G := by
    rw [← M.test_commutes f]
    exact le_trans (ContinuousLinearMap.le_opNorm _ _)
      (mul_le_mul_of_nonneg_left haG (norm_nonneg _))
  have hY : ‖j (D_U (scalarMultiply η f))‖ ≤ (B + D₀) * G := by
    rw [hgrad]
    calc ‖N (j (D_U f)) + C (iota f)‖ ≤ ‖N (j (D_U f))‖ + ‖C (iota f)‖ := norm_add_le _ _
      _ ≤ ‖N‖ * b + ‖C‖ * a := by
          rw [hb, ha]
          exact add_le_add (ContinuousLinearMap.le_opNorm _ _)
            (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ B * G + D₀ * G :=
          add_le_add (mul_le_mul hNnorm hbG hb0 hB) (mul_le_mul hCnorm haG ha0 hD₀)
      _ = (B + D₀) * G := by ring
  have hX2 : ‖iota (scalarMultiply η f)‖ ^ 2 ≤ (‖M.op‖ * G) ^ 2 := by
    nlinarith [hX, norm_nonneg (iota (scalarMultiply η f)), hG0, norm_nonneg M.op]
  have hY2 : ‖j (D_U (scalarMultiply η f))‖ ^ 2 ≤ ((B + D₀) * G) ^ 2 := by
    nlinarith [hY, norm_nonneg (j (D_U (scalarMultiply η f))), hG0, hB, hD₀]
  have hKG : (‖M.op‖ * G) ^ 2 + ((B + D₀) * G) ^ 2
      ≤ ((‖M.op‖ + B + D₀) * G) ^ 2 := by
    nlinarith [sq_nonneg G, norm_nonneg M.op, hB, hD₀,
      mul_nonneg (norm_nonneg M.op) (add_nonneg hB hD₀)]
  have hgoal : ‖graphTestLinear F ζ hζ U R P H μG hμG hR realization (scalarMultiply η f)‖
      ≤ (‖M.op‖ + B + D₀) * G := by
    have hsq : ‖graphTestLinear F ζ hζ U R P H μG hμG hR realization (scalarMultiply η f)‖ ^ 2
        ≤ ((‖M.op‖ + B + D₀) * G) ^ 2 := by
      rw [hnormsq (scalarMultiply η f)]
      linarith [hX2, hY2, hKG]
    have h2 : 0 ≤ (‖M.op‖ + B + D₀) * G :=
      mul_nonneg (add_nonneg (add_nonneg hM0 hB) hD₀) hG0
    have h3 := sq_le_sq.mp hsq
    rw [abs_of_nonneg h2] at h3
    simpa using h3
  exact hgoal

theorem exists_lift
    (η : RealSmoothCutoff F ζ hζ U R P H)
    (M : SectorMultiplier F ζ hζ U R P H η)
    (B D₀ : ℝ) (hB : 0 ≤ B) (hD₀ : 0 ≤ D₀)
    (hη : ∀ x, |η.val x| ≤ B)
    (hdη : ∀ (a : ActualChart (U := U) (H := H))
      (y : KPContCotangentOverlapRationalBranches.omega a),
      ‖cutoffDifferential η a y‖ ≤ D₀) :
    ∃ A : ClosedGradientSpace D →L[ℂ] ClosedGradientSpace D,
      (closedGradientEmbedding D).comp A =
        M.op.comp (closedGradientEmbedding D) ∧
      ∀ f : S_U F ζ hζ U R P H,
        A (graphTestLift F ζ hζ U R P H μG hμG hR realization f) =
          graphTestLift F ζ hζ U R P H μG hμG hR realization (scalarMultiply η f) := by
  obtain ⟨K, hK0, hbound⟩ := graphTestLinear_bound F ζ hζ U R P H μG hμG hR realization
    η M B D₀ hB hD₀ hη hdη
  have hclosable : (D).IsClosable :=
    (kp_cont_actual_sector_friedrichs_synthesis F ζ hζ μG hμG U R hR P H
      realization).gradient_closable
  haveI hNS : NormedSpace ℂ (ClosedGradientSpace D) :=
    Submodule.normedSpace (closedGradientGraph D)
  haveI hBS : IsBoundedSMul ℂ (ClosedGradientSpace D) :=
    IsBoundedSMul.of_norm_smul_le
      (fun c x => norm_smul_le c (x : WithLp 2 (𝓗 × 𝓥)))
  haveI hCS : CompleteSpace (ClosedGradientSpace D) :=
    (closedGradientGraph_isClosed D hclosable).completeSpace_coe
  have hdenseE : DenseRange (graphTestLinear F ζ hζ U R P H μG hμG hR realization) :=
    graphTestLinear_dense F ζ hζ U R P H μG hμG hR realization
  set L : ClosedGradientSpace D →L[ℂ] ClosedGradientSpace D :=
    LinearMap.extendOfNorm (σ₁₂ := RingHom.id ℂ)
      ((graphTestLinear F ζ hζ U R P H μG hμG hR realization).comp (scalarMultiply η))
      (graphTestLinear F ζ hζ U R P H μG hμG hR realization) with hLdef
  have hLeq : ∀ f : S_U F ζ hζ U R P H,
      L (graphTestLinear F ζ hζ U R P H μG hμG hR realization f)
        = graphTestLinear F ζ hζ U R P H μG hμG hR realization (scalarMultiply η f) := by
    intro f
    rw [hLdef]
    exact LinearMap.extendOfNorm_eq hdenseE ⟨K, hbound⟩ f
  have hLproj : (closedGradientEmbedding D).comp L
      = M.op.comp (closedGradientEmbedding D) := by
    apply DFunLike.coe_injective
    refine DenseRange.equalizer hdenseE ((closedGradientEmbedding D).comp L).continuous
      (M.op.comp (closedGradientEmbedding D)).continuous ?_
    funext f
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
    rw [hLeq f,
      closedGradientEmbedding_graphTestLinear F ζ hζ U R P H μG hμG hR realization
        (scalarMultiply η f),
      closedGradientEmbedding_graphTestLinear F ζ hζ U R P H μG hμG hR realization f]
    exact (M.test_commutes f).symm
  refine ⟨L, hLproj, fun f => ?_⟩
  show L (graphTestLinear F ζ hζ U R P H μG hμG hR realization f)
      = graphTestLinear F ζ hζ U R P H μG hμG hR realization (scalarMultiply η f)
  exact hLeq f

end DedekindZetaZeroFree.KPContActualFormCutoffClosedProduct

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.GenuineSectors.BoundedCutoffMultiplication
section






noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualSectorMultiplier

open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContActualCotangentCountableShrinking KPContCotangentOverlapRationalBranches
open KPContCotangentActualOverlap KPContActualCotangentPieceHilbertSum
open KPContCotangentActualGenuineTwistIsotropy
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

private lemma q_coordinates (a : ActualChart (U := U) (H := H)) (y : a.domain) :
    q a (coordinates a y).val = a.toBase y := by
  have hi : ∀ z : KPCuspGenuineMonodromy.SymmetricSpace F,
      labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) z) = z := by
    intro z; funext k; simp [labeledA, labeledAInv]
  simp only [ShrunkChart.toBase, KPContCotangentOverlapRationalBranches.q, coordinates]
  rw [hi]
private theorem continuous_iff_isQuotientMap {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {q : X → Y} (hq : IsQuotientMap q)
    (f : Y → Z) : Continuous f ↔ Continuous (f ∘ q) := by
  refine ⟨fun h => h.comp hq.continuous, fun h => ?_⟩
  exact Continuous.mk fun s hs => by
    rw [← hq.isOpen_preimage]
    exact h.isOpen_preimage s hs
private theorem continuous_of_all_lifts (f : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ)
    (hf : ∀ a : ActualChart (U := U) (H := H), Continuous (fun y : omega a => f (q a y.val))) :
    Continuous f := by
  obtain ⟨cover⟩ := (kp_cont_actual_cotangent_countable_shrinking F ζ hζ U R P H).2
  refine continuous_of_cover_nhds (s := fun n => (cover.chart n).baseDomain) ?_ ?_
  · intro x
    have hx : x ∈ ⋃ n, (cover.chart n).baseDomain := by rw [cover.covers]; trivial
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact ⟨n, (cover.properties n).base_open.mem_nhds hn⟩
  · intro n
    let a := cover.chart n
    have hloc : Continuous ((fun z : a.baseDomain => f z.val) ∘ a.quotientMap) := by
      convert (hf a).comp (coordinates_continuous a) using 1
      funext y
      exact congrArg f (q_coordinates a y).symm
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_iff_isQuotientMap (cover.properties n).quotient _).mpr hloc
private theorem cutoff_continuous (η : RealSmoothCutoff F ζ hζ U R P H) : Continuous η.val := by
  apply continuous_of_all_lifts
  intro a
  obtain ⟨g,hg,he⟩ := η.smooth a
  convert hg.continuousOn.domRestrict using 1
  exact funext (fun y => (he y).symm)
private theorem exists_chart_point (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    ∃ (a : ActualChart (U := U) (H := H)) (y : omega a), q a y.val = x := by
  obtain ⟨cov⟩ := (kp_cont_actual_cotangent_countable_shrinking F ζ hζ U R P H).2
  have hx : x ∈ ⋃ n, (cov.chart n).baseDomain := by rw [cov.covers]; trivial
  obtain ⟨n,y,hy⟩ := Set.mem_iUnion.mp hx
  refine ⟨cov.chart n, coordinates (cov.chart n) y, ?_⟩
  change KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative (cov.chart n).component)
    (KPCuspSiegel.projection F _ (labeledA (placeEquiv F ζ hζ)
      (labeledAInv (placeEquiv F ζ hζ) y.val))) = x
  have hl : labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) y.val) = y.val := by
    funext k; simp [labeledA,labeledAInv]
  rw [hl]; exact hy

open KPContSectorCoveredQuotientVocabulary KPContSectorScalarLineAlgebra
open KPContSectorFixedPushforwardSupport KPContSectorClosedLpSubspace
open KPContActualSectorTestEmbeddings
attribute [local instance 2000] KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU
 def weight (η : RealSmoothCutoff F ζ hζ U R P H) (x : CoveredSpherical F ζ hζ U) : ℂ :=
  (η.val (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x) : ℂ)
private theorem weight_cont (η : RealSmoothCutoff F ζ hζ U R P H) : Continuous (weight η) :=
  Complex.continuous_ofReal.comp ((cutoff_continuous η).comp
    (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U))
 theorem mulMem (η : RealSmoothCutoff F ζ hζ U R P H) (B : ℝ) (hη : ∀ x, |η.val x| ≤ B)
    (f : CoveredL2 F ζ hζ R U) : MemLp (fun x => weight η x * f x) 2 (coveredMeasure F ζ hζ R U) := by
  have hm : AEStronglyMeasurable (weight η) (coveredMeasure F ζ hζ R U) := (weight_cont η).measurable.aestronglyMeasurable
  have htop := memLp_top_of_bound hm B (Filter.Eventually.of_forall (fun x => by simpa [weight] using hη (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x)))
  exact htop.mul (Lp.memLp f)
 def mulLinear (η : RealSmoothCutoff F ζ hζ U R P H) (B : ℝ) (hη : ∀ x, |η.val x| ≤ B) :
    CoveredL2 F ζ hζ R U →ₗ[ℂ] CoveredL2 F ζ hζ R U where
  toFun f := (mulMem η B hη f).toLp (fun x => weight η x * f x)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(mulMem η B hη (f+g)).coeFn_toLp,
      (mulMem η B hη f).coeFn_toLp, (mulMem η B hη g).coeFn_toLp,
      Lp.coeFn_add f g,
      Lp.coeFn_add ((mulMem η B hη f).toLp _) ((mulMem η B hη g).toLp _)] with x h1 h2 h3 h4 h5
    simp only [h1,h5,Pi.add_apply,h2,h3,h4,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(mulMem η B hη (c • f)).coeFn_toLp,
      (mulMem η B hη f).coeFn_toLp, Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((mulMem η B hη f).toLp _)] with x h1 h2 h3 h4
    simp only [RingHom.id_apply,h1,h4,Pi.smul_apply,h2,h3,smul_eq_mul,mul_left_comm]
 def mulCLM (η : RealSmoothCutoff F ζ hζ U R P H) (B : ℝ) (hB : 0 ≤ B)
    (hη : ∀ x, |η.val x| ≤ B) : CoveredL2 F ζ hζ R U →L[ℂ] CoveredL2 F ζ hζ R U := by
  refine (mulLinear η B hη).mkContinuous B ?_
  intro f
  change ‖(mulMem η B hη f).toLp _‖ ≤ B * ‖f‖
  rw [Lp.norm_toLp,Lp.norm_def]
  have hh : eLpNorm (fun x => weight η x * f x) 2 (coveredMeasure F ζ hζ R U) ≤
      ENNReal.ofReal B * eLpNorm f 2 (coveredMeasure F ζ hζ R U) := by
    calc _ ≤ eLpNorm (fun x => (B : ℂ) * f x) 2 (coveredMeasure F ζ hζ R U) := by
           apply eLpNorm_mono (mulMem η B hη f).aestronglyMeasurable
           intro x
           rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hB]
           apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
           simpa [weight] using hη (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x)
         _ = _ := by
           change eLpNorm ((B : ℂ) • (fun x => f x)) 2 (coveredMeasure F ζ hζ R U) = _
           rw [eLpNorm_const_smul, ← ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hB]
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := B)) (Lp.memLp f).eLpNorm_ne_top) hh
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] at hr
  exact hr
private theorem mulCLM_ae (η : RealSmoothCutoff F ζ hζ U R P H) (B : ℝ) (hB : 0 ≤ B)
    (hη : ∀ x, |η.val x| ≤ B) (f : CoveredL2 F ζ hζ R U) :
    mulCLM η B hB hη f =ᵐ[coveredMeasure F ζ hζ R U] (fun x => weight η x * f x) :=
  (mulMem η B hη f).coeFn_toLp
 theorem mulCLM_mem (η : RealSmoothCutoff F ζ hζ U R P H) (B : ℝ) (hB : 0 ≤ B)
    (hη : ∀ x, |η.val x| ≤ B) (u : KPContSectorClosedLpSubspace.H F ζ hζ R U) :
    mulCLM η B hB hη u.val ∈ KPContSectorClosedLpSubspace.H F ζ hζ R U := by
  rw [mem_H_iff]
  intro ε
  have ha := mulCLM_ae η B hB hη u.val
  have haz := (KPContSectorCentralHaarInvariance.z_measurePreserving F ζ hζ R U ε).quasiMeasurePreserving.ae ha
  have hu := (mem_H_iff F ζ hζ R U u.val).mp u.property ε
  filter_upwards [ha,haz,hu] with x h1 h2 h3
  change mulCLM η B hB hη u.val (z F ζ hζ U ε x) = (chi F ζ hζ ε : ℂ) * mulCLM η B hB hη u.val x
  rw [h2,h1]
  have hw : weight η (z F ζ hζ U ε x) = weight η x := by rw [weight,weight,q_z]
  change u.val (z F ζ hζ U ε x) = (chi F ζ hζ ε : ℂ) * u.val x at h3
  rw [hw,h3,mul_left_comm]
 def sectorCLM (η : RealSmoothCutoff F ζ hζ U R P H) (B : ℝ) (hB : 0 ≤ B)
    (hη : ∀ x, |η.val x| ≤ B) : KPContSectorClosedLpSubspace.H F ζ hζ R U →L[ℂ] KPContSectorClosedLpSubspace.H F ζ hζ R U :=
  (((mulCLM η B hB hη).comp (KPContSectorClosedLpSubspace.H F ζ hζ R U).subtypeL).codRestrict
    (KPContSectorClosedLpSubspace.H F ζ hζ R U) (mulCLM_mem η B hB hη))

 def chartCovered (a : ActualChart (U := U) (H := H)) (y : omega a) : CoveredSpherical F ζ hζ U :=
  Quotient.mk (coveredRelation F ζ hζ U) (labeledA (placeEquiv F ζ hζ) y.val, (H.atlas U).representative a.component)
private theorem chartCovered_q (a : ActualChart (U := U) (H := H)) (y : omega a) :
    KPContSectorCoveredQuotientVocabulary.q F ζ hζ U (chartCovered a y) = q a y.val := rfl
private theorem coveredFields (g : GenuineCoveredScalars F ζ hζ U)
    (a : ActualChart (U := U) (H := H)) (y : omega a) :
    sectionFields (S F ζ hζ U R P H g) a y = g.val (chartCovered a y) := by
  rw [sectionFields, LiftedChart.coefficient]
  simp only [isotropyChart, ChartKind.representative, one_smul, map_one, Complex.ofReal_one, Units.val_one, one_mul]
  exact S_apply F ζ hζ U R P H g a.component _
private theorem scalarCovered_chart (f : S_U F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) (y : omega a) :
    (scalarCovered f).val (chartCovered a y) = f.val a y := by
  rw [← coveredFields, S_scalarCovered]
  have hf := (Classical.choose_spec (scalar_gluing f)).1.2.2
  exact congrFun (congrFun hf a) y
private theorem genuine_eq_of_charts (g h : GenuineCoveredScalars F ζ hζ U)
    (he : ∀ (a : ActualChart (U := U) (H := H)) (y : omega a), g.val (chartCovered a y) = h.val (chartCovered a y)) : g = h := by
  apply Subtype.ext
  funext x
  obtain ⟨a,y,hy⟩ := exists_chart_point (R := R) (P := P) (H := H) (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x)
  obtain ⟨ε,hε⟩ := (KPContSectorQuotientRelationsComparison.q_eq_iff F ζ hζ U (chartCovered a y) x).mp
    ((chartCovered_q a y).trans hy)
  rw [hε,g.property,h.property,he a y]
 def productCovered (η : RealSmoothCutoff F ζ hζ U R P H) (g : GenuineCoveredScalars F ζ hζ U) :
    GenuineCoveredScalars F ζ hζ U :=
  ⟨fun x => weight η x * g.val x, by
    intro ε x
    have hw : weight η (z F ζ hζ U ε x) = weight η x := by rw [weight,weight,q_z]
    change weight η (z F ζ hζ U ε x) * g.val (z F ζ hζ U ε x) =
      (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) * (weight η x * g.val x)
    rw [hw,g.property,mul_left_comm]⟩
private theorem scalarCovered_mul (η : RealSmoothCutoff F ζ hζ U R P H) (f : S_U F ζ hζ U R P H) :
    scalarCovered (scalarMultiply η f) = productCovered η (scalarCovered f) := by
  apply genuine_eq_of_charts (R := R) (P := P) (H := H)
  intro a y
  rw [scalarCovered_chart]
  change cutoffLift η a y * f.val a y = weight η (chartCovered a y) * (scalarCovered f).val (chartCovered a y)
  rw [scalarCovered_chart]
  rfl
private theorem sectorCLM_test (η : RealSmoothCutoff F ζ hζ U R P H) (B : ℝ) (hB : 0 ≤ B)
    (hη : ∀ x, |η.val x| ≤ B) (f : S_U F ζ hζ U R P H) :
    sectorCLM η B hB hη (iota f) = iota (scalarMultiply η f) := by
  apply Subtype.ext
  apply Lp.ext
  have h1 := mulCLM_ae η B hB hη (iota f).val
  have h2 := (scalar_memLp f).coeFn_toLp
  have h3 := (scalar_memLp (scalarMultiply η f)).coeFn_toLp
  filter_upwards [h1,h2,h3] with x hx1 hx2 hx3
  change mulCLM η B hB hη (iota f).val x = (iota (scalarMultiply η f)).val x
  rw [hx1]
  change (iota f).val x = (scalarCovered f).val x at hx2
  change (iota (scalarMultiply η f)).val x = (scalarCovered (scalarMultiply η f)).val x at hx3
  rw [hx2,hx3,scalarCovered_mul]
  rfl

private theorem completedMultiplier (η : RealSmoothCutoff F ζ hζ U R P H) (B : ℝ) (hB : 0 ≤ B)
    (hη : ∀ x, |η.val x| ≤ B) : Nonempty (KPContActualSquareEndPartition.SectorMultiplier F ζ hζ U R P H η) := by
  refine ⟨{ op := sectorCLM η B hB hη
            ae_apply := ?_
            test_commutes := sectorCLM_test η B hB hη
            ordinary_central_invariant := ?_
            genuine_unchanged := ?_ }⟩
  · intro u
    exact mulCLM_ae η B hB hη u.val
  · intro ε x
    rw [q_z]
  · intro f ε x
    rw [q_z]
    simpa only [chi_coe, mul_left_comm] using congrArg
      (fun v : ℂ => (η.val (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x) : ℂ) * v) (f.property ε x)

theorem boundedSectorMultiplier
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (η : KPContActualSectorTestDifferentialDescent.RealSmoothCutoff F ζ hζ U R P H)
    (B : ℝ) (hB : 0 ≤ B) (hη : ∀ x, |η.val x| ≤ B) :
    Nonempty (KPContActualSquareEndPartition.SectorMultiplier F ζ hζ U R P H η) := by
  exact completedMultiplier η B hB hη

end DedekindZetaZeroFree.KPContActualSectorMultiplier

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Cusps.IncomingCasimirEquation
section






noncomputable section
open scoped Classical NumberField BigOperators

namespace DedekindZetaZeroFree.KPContFlatCuspCasimirSpecialization

def coordinateDirection (d : ℕ) (i : Fin d) (j : Fin 3) : KPArch.Space d :=
  Pi.single i (if j = 0 then (1, 0) else if j = 1 then (Complex.I, 0) else (0, 1))

def inverseMetricWeight (d : ℕ) (z : KPArch.Space d) (i : Fin d) (j : Fin 3) : ℝ :=
  if j = 2 then 1 else KPArch.height (z i) ^ 2

def Δloc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (d : ℕ) (f : KPArch.Space d → V) (z : KPArch.Space d) : V :=
  -((KPArch.volumeDensity d z : ℂ)⁻¹ •
    ∑ i : Fin d, ∑ j : Fin 3,
      fderiv ℝ (fun y =>
        ((KPArch.volumeDensity d y * inverseMetricWeight d y i j : ℝ) : ℂ) •
          fderiv ℝ f y (coordinateDirection d i j)) z (coordinateDirection d i j))

private theorem volumeDensity_eq (d : ℕ) (y : KPArch.Space d) :
    KPArch.volumeDensity d y = Real.exp (-2 * ∑ k, (y k).2) := by
  unfold KPArch.volumeDensity KPArch.height
  have hfac : ∀ k : Fin d, (Real.exp (y k).2)⁻¹ ^ 2 = Real.exp (-2 * (y k).2) := by
    intro k
    rw [← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1
    ring
  simp only [hfac]
  rw [← Real.exp_sum]
  congr 1
  rw [← Finset.mul_sum]

private theorem differentiableAt_volumeDensity (d : ℕ) (z : KPArch.Space d) :
    DifferentiableAt ℝ (KPArch.volumeDensity d) z := by
  rw [funext (volumeDensity_eq d)]
  fun_prop

private theorem differentiableAt_height_sq (d : ℕ) (i : Fin d) (z : KPArch.Space d) :
    DifferentiableAt ℝ (fun y : KPArch.Space d => KPArch.height (y i) ^ 2) z := by
  rw [show (fun y : KPArch.Space d => KPArch.height (y i) ^ 2) =
      fun y : KPArch.Space d => Real.exp (2 * (y i).2) from by
    funext y; simp only [KPArch.height]; rw [← Real.exp_nat_mul]; norm_num]
  fun_prop

private theorem fderiv_ofReal_apply {d : ℕ} {f : KPArch.Space d → ℝ} {z : KPArch.Space d}
    (hf : DifferentiableAt ℝ f z) (v : KPArch.Space d) :
    fderiv ℝ (fun y : KPArch.Space d => ((f y : ℝ) : ℂ)) z v = ((fderiv ℝ f z v : ℝ) : ℂ) := by
  rw [show (fun y : KPArch.Space d => ((f y : ℝ) : ℂ)) =
      (Complex.ofRealCLM : ℝ → ℂ) ∘ f from rfl]
  rw [fderiv_comp (f := f) (g := (Complex.ofRealCLM : ℝ → ℂ)) (x := z)
      (Complex.ofRealCLM.differentiableAt) hf]
  rw [ContinuousLinearMap.fderiv]
  simp [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]

private theorem fderiv_volumeDensity_real (d : ℕ) (z v : KPArch.Space d) :
    fderiv ℝ (KPArch.volumeDensity d) z v = -2 * KPArch.volumeDensity d z * (∑ k, (v k).2) := by
  have hV : KPArch.volumeDensity d = fun y : KPArch.Space d => Real.exp (-2 * ∑ k, (y k).2) :=
    funext (volumeDensity_eq d)
  rw [hV]
  have hB : HasFDerivAt (fun y : KPArch.Space d => -2 * ∑ k : Fin d, (y k).2)
      ((-2 : ℝ) • (∑ k : Fin d, (ContinuousLinearMap.snd ℝ ℂ ℝ).comp
        (ContinuousLinearMap.proj k))) z := by
    fun_prop
  rw [hB.exp.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, sum_apply]
  simp
  ring

private theorem fderiv_volumeDensity_apply (d : ℕ) (z v : KPArch.Space d) :
    fderiv ℝ (fun y : KPArch.Space d => ((KPArch.volumeDensity d y : ℝ) : ℂ)) z v =
      -2 * (KPArch.volumeDensity d z : ℂ) * (((∑ k, (v k).2) : ℝ) : ℂ) := by
  rw [fderiv_ofReal_apply (differentiableAt_volumeDensity d z) v, fderiv_volumeDensity_real]
  push_cast
  ring

private theorem fderiv_height_sq_real (d : ℕ) (i : Fin d) (z v : KPArch.Space d) :
    fderiv ℝ (fun y : KPArch.Space d => KPArch.height (y i) ^ 2) z v
      = Real.exp (2 * (z i).2) * (2 * (v i).2) := by
  have hK : (fun y : KPArch.Space d => KPArch.height (y i) ^ 2) =
      fun y : KPArch.Space d => Real.exp (2 * (y i).2) := by
    funext y; simp only [KPArch.height]; rw [← Real.exp_nat_mul]; norm_num
  rw [hK]
  have hB : HasFDerivAt (fun y : KPArch.Space d => 2 * (y i).2)
      ((2 : ℝ) • ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (ContinuousLinearMap.proj i))) z := by
    fun_prop
  rw [hB.exp.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply]
  simp

private theorem sum_coordinateDirection (d : ℕ) (i : Fin d) (j : Fin 3) :
    (∑ k : Fin d, (coordinateDirection d i j k).2) = if j = 2 then 1 else 0 := by
  rw [Finset.sum_eq_single i]
  · rw [coordinateDirection, Pi.single_eq_same]
    fin_cases j <;> norm_num
  · intro k _ hk
    rw [coordinateDirection, Pi.single_eq_of_ne hk]
    rfl
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem coordinateDirection_apply_self (d : ℕ) (i : Fin d) (j : Fin 3) :
    (coordinateDirection d i j i).2 = if j = 2 then 1 else 0 := by
  rw [coordinateDirection, Pi.single_eq_same]
  fin_cases j <;> norm_num

private theorem differentiableAt_VK_real (d : ℕ) (i : Fin d) (z : KPArch.Space d) :
    DifferentiableAt ℝ (fun y : KPArch.Space d =>
      KPArch.volumeDensity d y * KPArch.height (y i) ^ 2) z :=
  (differentiableAt_volumeDensity d z).mul (differentiableAt_height_sq d i z)

private theorem differentiableAt_VK (d : ℕ) (i : Fin d) (z : KPArch.Space d) :
    DifferentiableAt ℝ (fun y : KPArch.Space d =>
      ((KPArch.volumeDensity d y * KPArch.height (y i) ^ 2 : ℝ) : ℂ)) z :=
  Complex.ofRealCLM.differentiableAt.comp z
    ((differentiableAt_volumeDensity d z).mul (differentiableAt_height_sq d i z))

private theorem differentiableAt_V_one (d : ℕ) (z : KPArch.Space d) :
    DifferentiableAt ℝ (fun y : KPArch.Space d => ((KPArch.volumeDensity d y * 1 : ℝ) : ℂ)) z := by
  have h : (fun y : KPArch.Space d => ((KPArch.volumeDensity d y * 1 : ℝ) : ℂ)) =
      fun y : KPArch.Space d => ((KPArch.volumeDensity d y : ℝ) : ℂ) := by
    funext y; simp
  rw [h]
  exact Complex.ofRealCLM.differentiableAt.comp z (differentiableAt_volumeDensity d z)

private theorem fderiv_VK_coordinateDirection (d : ℕ) (i : Fin d) (j : Fin 3)
    (z : KPArch.Space d) :
    fderiv ℝ (fun y : KPArch.Space d =>
      ((KPArch.volumeDensity d y * KPArch.height (y i) ^ 2 : ℝ) : ℂ)) z
      (coordinateDirection d i j) = 0 := by
  rw [fderiv_ofReal_apply (differentiableAt_VK_real d i z) (coordinateDirection d i j)]
  rw [show (fun y : KPArch.Space d => KPArch.volumeDensity d y * KPArch.height (y i) ^ 2)
      = KPArch.volumeDensity d * fun y : KPArch.Space d => KPArch.height (y i) ^ 2 from rfl]
  rw [fderiv_mul (differentiableAt_volumeDensity d z) (differentiableAt_height_sq d i z)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
  rw [fderiv_volumeDensity_real, fderiv_height_sq_real, sum_coordinateDirection,
    coordinateDirection_apply_self]
  rw [show Real.exp (2 * (z i).2) = KPArch.height (z i) ^ 2 from by
    rw [KPArch.height, ← Real.exp_nat_mul]; norm_num]
  rw [Complex.ofReal_eq_zero]
  ring

private theorem fderiv_V_one_coordinateDirection (d : ℕ) (i : Fin d) (z : KPArch.Space d) :
    fderiv ℝ (fun y : KPArch.Space d => ((KPArch.volumeDensity d y * 1 : ℝ) : ℂ)) z
      (coordinateDirection d i 2) = -2 * (KPArch.volumeDensity d z : ℂ) := by
  have h : (fun y : KPArch.Space d => ((KPArch.volumeDensity d y * 1 : ℝ) : ℂ)) =
      fun y : KPArch.Space d => ((KPArch.volumeDensity d y : ℝ) : ℂ) := by
    funext y; simp
  rw [h, fderiv_volumeDensity_apply, sum_coordinateDirection]
  norm_num

private theorem fderiv_smul_apply' {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {d : ℕ} {c : KPArch.Space d → ℂ} {g : KPArch.Space d → V} {z : KPArch.Space d}
    (hc : DifferentiableAt ℝ c z) (hg : DifferentiableAt ℝ g z) (v : KPArch.Space d) :
    fderiv ℝ (fun y => c y • g y) z v = c z • (fderiv ℝ g z v) + (fderiv ℝ c z v) • g z := by
  rw [fderiv_fun_smul hc hg]
  simp

private theorem differentiableAt_fderiv_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {d : ℕ} {f : KPArch.Space d → V} (hf : ContDiff ℝ 2 f)
    (z v : KPArch.Space d) : DifferentiableAt ℝ (fun y => fderiv ℝ f y v) z := by
  fun_prop

theorem Δloc_coordinate_expression {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (d : ℕ) (f : KPArch.Space d → V)
    (hf : ContDiff ℝ 2 f) (z : KPArch.Space d) :
    Δloc d f z = ∑ i : Fin d,
      (-(fderiv ℝ (fun y => fderiv ℝ f y (coordinateDirection d i 2)) z
          (coordinateDirection d i 2)) +
        (2 : ℂ) • fderiv ℝ f z (coordinateDirection d i 2) -
        ((KPArch.height (z i) ^ 2 : ℝ) : ℂ) •
          (fderiv ℝ (fun y => fderiv ℝ f y (coordinateDirection d i 0)) z
            (coordinateDirection d i 0) +
           fderiv ℝ (fun y => fderiv ℝ f y (coordinateDirection d i 1)) z
            (coordinateDirection d i 1))) := by
  rw [Δloc]
  simp only [inverseMetricWeight]
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Fin.sum_univ_three]
  simp only [if_neg (show ¬((0 : Fin 3) = 2) from by decide),
    if_neg (show ¬((1 : Fin 3) = 2) from by decide), if_true]
  have hG0 : fderiv ℝ (fun y : KPArch.Space d =>
      ((KPArch.volumeDensity d y * KPArch.height (y i) ^ 2 : ℝ) : ℂ) •
        (fderiv ℝ f y) (coordinateDirection d i 0)) z (coordinateDirection d i 0)
      = ((KPArch.volumeDensity d z * KPArch.height (z i) ^ 2 : ℝ) : ℂ) •
        fderiv ℝ (fun y => (fderiv ℝ f y) (coordinateDirection d i 0)) z
          (coordinateDirection d i 0) := by
    rw [fderiv_smul_apply' (differentiableAt_VK d i z)
      (differentiableAt_fderiv_apply hf z (coordinateDirection d i 0))
      (coordinateDirection d i 0)]
    rw [fderiv_VK_coordinateDirection]
    simp
  have hG1 : fderiv ℝ (fun y : KPArch.Space d =>
      ((KPArch.volumeDensity d y * KPArch.height (y i) ^ 2 : ℝ) : ℂ) •
        (fderiv ℝ f y) (coordinateDirection d i 1)) z (coordinateDirection d i 1)
      = ((KPArch.volumeDensity d z * KPArch.height (z i) ^ 2 : ℝ) : ℂ) •
        fderiv ℝ (fun y => (fderiv ℝ f y) (coordinateDirection d i 1)) z
          (coordinateDirection d i 1) := by
    rw [fderiv_smul_apply' (differentiableAt_VK d i z)
      (differentiableAt_fderiv_apply hf z (coordinateDirection d i 1))
      (coordinateDirection d i 1)]
    rw [fderiv_VK_coordinateDirection]
    simp
  have hG2 : fderiv ℝ (fun y : KPArch.Space d =>
      ((KPArch.volumeDensity d y * 1 : ℝ) : ℂ) •
        (fderiv ℝ f y) (coordinateDirection d i 2)) z (coordinateDirection d i 2)
      = (KPArch.volumeDensity d z : ℂ) •
          fderiv ℝ (fun y => (fderiv ℝ f y) (coordinateDirection d i 2)) z
            (coordinateDirection d i 2) +
        (-2 * (KPArch.volumeDensity d z : ℂ)) • (fderiv ℝ f z) (coordinateDirection d i 2) := by
    rw [fderiv_smul_apply' (differentiableAt_V_one d z)
      (differentiableAt_fderiv_apply hf z (coordinateDirection d i 2))
      (coordinateDirection d i 2)]
    rw [fderiv_V_one_coordinateDirection]
    simp
  rw [hG0, hG1, hG2]
  have hVz : (KPArch.volumeDensity d z : ℂ) ≠ 0 := by
    rw [volumeDensity_eq]
    exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hc1 : (KPArch.volumeDensity d z : ℂ)⁻¹ *
      ((KPArch.volumeDensity d z * KPArch.height (z i) ^ 2 : ℝ) : ℂ)
      = ((KPArch.height (z i) ^ 2 : ℝ) : ℂ) := by
    rw [show ((KPArch.volumeDensity d z * KPArch.height (z i) ^ 2 : ℝ) : ℂ)
        = (KPArch.volumeDensity d z : ℂ) * ((KPArch.height (z i) ^ 2 : ℝ) : ℂ) from by
      push_cast; ring]
    rw [← mul_assoc, inv_mul_cancel₀ hVz, one_mul]
  have hc3 : (KPArch.volumeDensity d z : ℂ)⁻¹ * (-2 * (KPArch.volumeDensity d z : ℂ)) = -2 := by
    rw [show (KPArch.volumeDensity d z : ℂ)⁻¹ * (-2 * (KPArch.volumeDensity d z : ℂ))
        = -2 * ((KPArch.volumeDensity d z : ℂ)⁻¹ * (KPArch.volumeDensity d z : ℂ)) from by ring]
    rw [inv_mul_cancel₀ hVz, mul_one]
  simp only [smul_add, smul_smul]
  rw [hc1, hc3, inv_mul_cancel₀ hVz, one_smul, neg_smul]
  abel

 def meanCLM (d : ℕ) : KPArch.Space d →L[ℝ] ℝ :=
  (d : ℝ)⁻¹ • ∑ k : Fin d, (ContinuousLinearMap.snd ℝ ℂ ℝ).comp (ContinuousLinearMap.proj k)
private theorem meanCLM_apply (d : ℕ) (z : KPArch.Space d) :
    meanCLM d z = KPCuspLogShape.meanHeight d z := by
  simp [meanCLM, KPCuspLogShape.meanHeight, div_eq_inv_mul]
private theorem meanCLM_dir (d : ℕ) (i : Fin d) (j : Fin 3) :
    meanCLM d (coordinateDirection d i j) = if j = 2 then (d : ℝ)⁻¹ else 0 := by
  simp only [meanCLM, ContinuousLinearMap.smul_apply, sum_apply, ContinuousLinearMap.comp_apply]
  rw [Finset.sum_eq_single i]
  · simp [coordinateDirection, Pi.single_eq_same]
    fin_cases j <;> norm_num
  · intro k _ hk
    simp [coordinateDirection, Pi.single_eq_of_ne hk]
  · simp
private theorem exp_mean_fderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (d : ℕ) (c : ℂ) (b : V) (z w : KPArch.Space d) :
    fderiv ℝ (fun y => Complex.exp (c * (meanCLM d y : ℂ)) • b) z w =
      (c * (meanCLM d w : ℂ) * Complex.exp (c * (meanCLM d z : ℂ))) • b := by
  have hm := (Complex.ofRealCLM.comp (meanCLM d)).hasFDerivAt (x := z)
  have he := (hm.const_smul c).cexp.smul_const b
  have he' : HasFDerivAt (fun y => Complex.exp (c * (meanCLM d y : ℂ)) • b)
      ((Complex.exp (c * (meanCLM d z : ℂ)) • c • (Complex.ofRealCLM.comp (meanCLM d))).smulRight b) z := by
    simpa [ContinuousLinearMap.comp_apply, smul_eq_mul] using he
  rw [he'.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  congr 1
  ring
private theorem exp_mean_second {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (d : ℕ) (c : ℂ) (b : V) (z w : KPArch.Space d) :
    fderiv ℝ (fun y => fderiv ℝ (fun x => Complex.exp (c * (meanCLM d x : ℂ)) • b) y w) z w =
      ((c * (meanCLM d w : ℂ)) ^ 2 * Complex.exp (c * (meanCLM d z : ℂ))) • b := by
  have hfun : (fun y => fderiv ℝ (fun x => Complex.exp (c * (meanCLM d x : ℂ)) • b) y w) =
      fun y => Complex.exp (c * (meanCLM d y : ℂ)) • ((c * (meanCLM d w : ℂ)) • b) := by
    funext y
    rw [exp_mean_fderiv]
    simp only [smul_smul]
    congr 1
    ring
  rw [hfun, exp_mean_fderiv, smul_smul]
  congr 1
  ring
private theorem exp_mean_laplacian {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (d : ℕ) (hd : 0 < d) (s : ℂ) (b : V) (z : KPArch.Space d) :
    Δloc d (fun y => KPIncomingCasimir.heightFactor d s (KPCuspLogShape.meanHeight d y) • b) z =
      KPContinuation.spectralCoordinate (d : ℤ) s •
        (KPIncomingCasimir.heightFactor d s (KPCuspLogShape.meanHeight d z) • b) := by
  have hf : ContDiff ℝ 2 (fun y : KPArch.Space d =>
      KPIncomingCasimir.heightFactor d s (KPCuspLogShape.meanHeight d y) • b) := by
    simp only [KPIncomingCasimir.heightFactor, ← meanCLM_apply]
    apply ContDiff.smul_const
    have hm : ContDiff ℝ 2 (fun y => (meanCLM d y : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (meanCLM d).contDiff
    exact ((contDiff_const.mul hm).cexp)
  rw [Δloc_coordinate_expression d _ hf]
  simp only [KPIncomingCasimir.heightFactor, ← meanCLM_apply]
  simp only [exp_mean_second]
  simp only [exp_mean_fderiv, meanCLM_dir]
  simp only [ite_true, show ¬ ((0 : Fin 3) = 2) from by decide,
    show ¬ ((1 : Fin 3) = 2) from by decide, ite_false,
    Complex.ofReal_zero, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_smul,
    add_zero, sub_zero]
  simp only [smul_zero, sub_zero, ← neg_smul, smul_smul, ← add_smul]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  simp only [smul_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  congr 1
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  simp only [KPContinuation.spectralCoordinate, Int.cast_natCast]
  field_simp
  ring

open KPContFlatCuspIncomingEvaluation

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable {S : Type*} [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContFlatCommonLevelKernel.CommonSphericalStage F ζ hζ U)
variable (a : Cusps F ζ hζ C R P H U)

theorem dimension (F : Type) [Field F] [NumberField F] (ζ : F)
    (hζ : IsPrimitiveRoot ζ 12) :
    KPCuspLogShape.dimension F = Module.finrank ℚ F / 2 ∧
    0 < Module.finrank ℚ F / 2 := by
  have h := KPArch.complex_places_of_primitive_twelfth_root F ζ hζ
  exact ⟨h.2.1, by rw [← h.2.1]; exact h.2.2⟩

def wave (s : ℂ) (v : S) (p : KPCuspCharts.Coordinates F) :
    ZeroFiber F ζ hζ C R P H U a :=
  W F ζ hζ C R P H U a ι s v p.2 p.1.2

def incomingOnArch (s : ℂ) (v : S)
    (z : KPArch.Space (KPCuspLogShape.dimension F)) : ZeroFiber F ζ hζ C R P H U a :=
  wave F ζ hζ C R P H U ι a s v
    ((KPCuspCharts.toArchHomeomorph F
      (KPCuspLogShape.dimension_pos F H.totallyComplex)).symm z)

private theorem incoming_height_formula (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain) (v : S) :
    incomingOnArch F ζ hζ C R P H U ι a s v =
      fun z : KPArch.Space (KPCuspLogShape.dimension F) =>
        KPIncomingCasimir.heightFactor (Module.finrank ℚ F / 2) s
          (KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z) •
          (b F ζ hζ C R P H U a ι s hs v).val 0 := by
  funext z
  simp only [incomingOnArch, wave]
  rw [incoming_formula F ζ hζ C R P H U a ι s hs v]
  have h2 : ((KPCuspCharts.toArchHomeomorph F
      (KPCuspLogShape.dimension_pos F H.totallyComplex)).symm z).2 =
      KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z := rfl
  rw [h2]
  rw [b_formula F ζ hζ C R P H U a ι s hs v, b_formula F ζ hζ C R P H U a ι s hs v]

private theorem incoming_scalar_eigen (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain)
    (v : S) (q : KernelTorus F ζ hζ C R P H U a)
    (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    Δloc (KPCuspLogShape.dimension F)
      (fun y => (incomingOnArch F ζ hζ C R P H U ι a s v y).val q) z =
        KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) s *
          (incomingOnArch F ζ hζ C R P H U ι a s v z).val q := by
  rw [incoming_height_formula F ζ hζ C R P H U ι a s hs v]
  change Δloc (KPCuspLogShape.dimension F)
      (fun y => KPIncomingCasimir.heightFactor (Module.finrank ℚ F / 2) s
        (KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) y) •
        ((b F ζ hζ C R P H U a ι s hs v).val 0).val q) z = _
  rw [← (dimension F ζ hζ).1]
  exact exp_mean_laplacian _ (KPCuspLogShape.dimension_pos F H.totallyComplex) _ _ _

private theorem wave_scalar_formula (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain)
    (v : S) (shape : KPCuspCharts.Shape F) (q : KernelTorus F ζ hζ C R P H U a) :
    (fun t => (W F ζ hζ C R P H U a ι s v t shape).val q) =
      fun t => KPIncomingCasimir.heightFactor (Module.finrank ℚ F / 2) s t *
        ((b F ζ hζ C R P H U a ι s hs v).val 0).val q := by
  funext t
  rw [incoming_formula F ζ hζ C R P H U a ι s hs v]
  rw [b_formula F ζ hζ C R P H U a ι s hs v, b_formula F ζ hζ C R P H U a ι s hs v]
  rfl

theorem metric_radial_scalar (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain)
    (v : S) (p : KPCuspCharts.Coordinates F) (q : KernelTorus F ζ hζ C R P H U a) :
    Δloc (KPCuspLogShape.dimension F)
      (fun z => (incomingOnArch F ζ hζ C R P H U ι a s v z).val q)
      (KPCuspCharts.toArch F p) =
        KPIncomingCasimir.radialLaplacian (Module.finrank ℚ F / 2)
          (fun t => (W F ζ hζ C R P H U a ι s v t p.1.2).val q) p.2 := by
  rw [incoming_scalar_eigen F ζ hζ C R P H U ι a s hs v]
  rw [wave_scalar_formula F ζ hζ C R P H U ι a s hs v]
  rw [KPIncomingCasimir.heightFactor_eigenfunction _ (dimension F ζ hζ).2]
  rw [incoming_height_formula F ζ hζ C R P H U ι a s hs v]
  dsimp only
  rw [KPCuspCharts.toArch_meanHeight F (KPCuspLogShape.dimension_pos F H.totallyComplex)]
  rfl

theorem incoming_casimir_scalar (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain)
    (v : S) (q : KernelTorus F ζ hζ C R P H U a)
    (z : KPArch.Space (KPCuspLogShape.dimension F)) :
    Δloc (KPCuspLogShape.dimension F)
      (fun y => (incomingOnArch F ζ hζ C R P H U ι a s v y).val q) z =
        KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) s *
          (incomingOnArch F ζ hζ C R P H U ι a s v z).val q := by
  exact incoming_scalar_eigen F ζ hζ C R P H U ι a s hs v q z

end DedekindZetaZeroFree.KPContFlatCuspCasimirSpecialization

namespace DedekindZetaZeroFree

open KPContFlatCuspIncomingEvaluation KPContFlatCuspCasimirSpecialization

end DedekindZetaZeroFree

end

end
