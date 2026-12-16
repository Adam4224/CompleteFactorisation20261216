-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0456
public import DZ436.P0479

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Analysis.Sobolev.WeakDerivatives.FirstOrderSmoothProducts
section






noncomputable section
namespace DedekindZetaZeroFree.KPContLocalEnergy.SobolevEnergyEstimates
open MeasureTheory KPContLocalNorm Raw
open scoped Topology
private theorem zero_dirs (n k : ℕ) : (zeroIndex n k).directions = [] := by
  simp [MultiIndex.directions, zeroIndex]
private theorem first_dirs {n : ℕ} (i : Fin n) : (firstIndex i).directions = [i] := by
  classical
  simp only [MultiIndex.directions, firstIndex, apply_ite Fin.val, Fin.val_one,
    Fin.val_zero, List.replicate_one, List.replicate_zero]
  have h : ∀ l : List (Fin n), l.flatMap (fun j => if j = i then [j] else []) = l.filter (· = i) := by
    intro l; induction l with
    | nil => rfl
    | cons j l ih => by_cases hj : j = i <;> simp [hj, ih]
  have hrep : ∀ j : Fin n, List.replicate (if j = i then 1 else 0) j =
      if j = i then [j] else [] := by intro j; split_ifs <;> simp
  simp_rw [hrep]
  rw [h, List.filter_eq]
  simp
private theorem cases_idx {n : ℕ} (α : MultiIndex n 1) :
    α = zeroIndex n 1 ∨ ∃ i : Fin n, α = firstIndex i := by
  classical
  by_cases hz : ∀ i, (α.val i).val = 0
  · left; apply Subtype.ext; funext i; apply Fin.ext; exact hz i
  · obtain ⟨i, hi⟩ := not_forall.mp hz
    right; refine ⟨i, ?_⟩
    have hs := Finset.sum_le_one_iff.mp α.property
    have hone := (hs i i (Finset.mem_univ _) (Finset.mem_univ _) hi hi).2
    apply Subtype.ext; funext j; apply Fin.ext
    by_cases hji : j = i
    · subst j; simpa [firstIndex] using hone
    · have hj : (α.val j).val = 0 := by
        by_contra hj
        exact hji (hs j i (Finset.mem_univ _) (Finset.mem_univ _) hj hi).1
      simpa [firstIndex, hji] using hj
private theorem first_degree {n : ℕ} (i : Fin n) : (firstIndex i).degree = 1 := by
  simp only [firstIndex, MultiIndex.degree, apply_ite Fin.val, Fin.val_one, Fin.val_zero]
  simp
private theorem first_ne_zero {n : ℕ} (i : Fin n) : firstIndex i ≠ zeroIndex n 1 := by
  intro h
  have he := congrArg (fun α : MultiIndex n 1 => (α.val i).val) h
  simpa [firstIndex, zeroIndex] using he
private theorem first_inj {n : ℕ} : Function.Injective (@firstIndex n) := by
  intro i j h
  have he := congrArg (fun α : MultiIndex n 1 => (α.val i).val) h
  by_contra hij
  simpa [firstIndex, hij] using he

 def productTest {n : ℕ} {B : LocalBall n}
    (a φ : TestFunction B.toOpens ℂ ⊤) : TestFunction B.toOpens ℂ ⊤ :=
  ⟨fun x => a x * φ x, a.contDiff.mul φ.contDiff,
    a.hasCompactSupport.mul_right, tsupport_mul_subset_left.trans a.tsupport_subset⟩
 def partialTest {n : ℕ} {B : LocalBall n}
    (a : TestFunction B.toOpens ℂ ⊤) (i : Fin n) : TestFunction B.toOpens ℂ ⊤ :=
  TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) a
private theorem partialTest_eq {n : ℕ} {B : LocalBall n}
    (a : TestFunction B.toOpens ℂ ⊤) (i : Fin n) (x : Space n) :
    partialTest a i x = coordinateDerivativeList [i] (fun y => a y) x := by
  rw [partialTest, TestFunction.lineDerivCLM_eq_fderivCLM]
  rw [TestFunction.fderivCLM_apply_of_le _ (by simp)]
  rfl
private theorem product_deriv {n : ℕ} {B : LocalBall n}
    (a φ : TestFunction B.toOpens ℂ ⊤) (i : Fin n) (x : Space n) :
    coordinateDerivativeList [i] (fun y => productTest a φ y) x =
      partialTest a i x * φ x + a x * partialTest φ i x := by
  change (fderiv ℝ (fun y => a y * φ y) x) (EuclideanSpace.single i 1) = _
  rw [fderiv_fun_mul (a.contDiff.differentiable (by simp)).differentiableAt
    (φ.contDiff.differentiable (by simp)).differentiableAt]
  simp only [partialTest_eq, coordinateDerivativeList, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring
private theorem test_mul_mem {n : ℕ} {B : LocalBall n}
    (a : TestFunction B.toOpens ℂ ⊤) (u : BallL2 B) :
    MemLp (fun x => a x * u x) 2 (volume.restrict B.carrier) := by
  exact a.memLp_top.fun_mul (Lp.memLp u)
private theorem test_mul_integrable {n : ℕ} {B : LocalBall n}
    (a : TestFunction B.toOpens ℂ ⊤) (u : BallL2 B) :
    Integrable (fun x => u x * a x) (volume.restrict B.carrier) := by
  exact (Lp.memLp u).integrable_mul
    (a.continuous.memLp_of_hasCompactSupport (p := 2) a.hasCompactSupport)

private theorem weak_product {n : ℕ} {B : LocalBall n}
    (a : TestFunction B.toOpens ℂ ⊤) (u : IntegerSobolev B 1)
    (v : BallL2 B) (g : Fin n → BallL2 B)
    (hv : ∀ᵐ x ∂volume.restrict B.carrier, v x = a x * value u x)
    (hg : ∀ i, ∀ᵐ x ∂volume.restrict B.carrier,
      g i x = a x * gradient u i x + partialTest a i x * value u x) (i : Fin n) :
    IsWeakDerivative B (firstIndex i) v (g i) := by
  intro φ
  have hw := u.weak_derivatives (firstIndex i) (productTest a φ)
  change (∫ x in B.carrier, value u x * coordinateDerivative (firstIndex i)
      (fun y => productTest a φ y) x) =
    (-1 : ℂ) ^ (firstIndex i).degree *
      (∫ x in B.carrier, gradient u i x * productTest a φ x) at hw
  simp only [coordinateDerivative, first_dirs, first_degree, pow_one] at hw ⊢
  have hleft : (∫ x in B.carrier, v x * coordinateDerivativeList [i] (fun y => φ y) x) =
      ∫ x in B.carrier, value u x * (a x * partialTest φ i x) := by
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hx, ← partialTest_eq]
    ring
  have hright : (∫ x in B.carrier, g i x * φ x) =
      (∫ x in B.carrier, gradient u i x * (a x * φ x)) +
      (∫ x in B.carrier, value u x * (partialTest a i x * φ x)) := by
    have h1 := test_mul_integrable (productTest a φ) (gradient u i)
    have h2 := test_mul_integrable (productTest (partialTest a i) φ) (value u)
    change Integrable (fun x => gradient u i x * (a x * φ x)) _ at h1
    change Integrable (fun x => value u x * (partialTest a i x * φ x)) _ at h2
    rw [← integral_add h1 h2]
    apply integral_congr_ae
    filter_upwards [hg i] with x hx
    rw [hx]
    ring
  have hexpand : (∫ x in B.carrier, value u x *
      coordinateDerivativeList [i] (fun y => productTest a φ y) x) =
      (∫ x in B.carrier, value u x * (partialTest a i x * φ x)) +
      (∫ x in B.carrier, value u x * (a x * partialTest φ i x)) := by
    have h1 := test_mul_integrable (productTest (partialTest a i) φ) (value u)
    have h2 := test_mul_integrable (productTest a (partialTest φ i)) (value u)
    change Integrable (fun x => value u x * (partialTest a i x * φ x)) _ at h1
    change Integrable (fun x => value u x * (a x * partialTest φ i x)) _ at h2
    rw [← integral_add h1 h2]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [product_deriv]
    ring
  rw [hexpand] at hw
  change _ = -1 * (∫ x in B.carrier, gradient u i x * (a x * φ x)) at hw
  rw [hleft, hright]
  linear_combination hw

private theorem multiply_test {n : ℕ} {B : LocalBall n}
    (a : TestFunction B.toOpens ℂ ⊤) (u : IntegerSobolev B 1) :
    ∃ w : IntegerSobolev B 1,
      (∀ᵐ x ∂volume.restrict B.carrier, value w x = a x * value u x) ∧
      ∀ i : Fin n, ∀ᵐ x ∂volume.restrict B.carrier,
        gradient w i x = a x * gradient u i x + partialTest a i x * value u x := by
  classical
  let v : BallL2 B := (test_mul_mem a (value u)).toLp _
  let g : Fin n → BallL2 B := fun i =>
    ((test_mul_mem a (gradient u i)).add (test_mul_mem (partialTest a i) (value u))).toLp _
  have hv : ∀ᵐ x ∂volume.restrict B.carrier, v x = a x * value u x :=
    MemLp.coeFn_toLp _
  have hg : ∀ i, ∀ᵐ x ∂volume.restrict B.carrier,
      g i x = a x * gradient u i x + partialTest a i x * value u x :=
    fun i => MemLp.coeFn_toLp _
  let d : MultiIndex n 1 → BallL2 B := fun α =>
    if h : ∃ i, α = firstIndex i then g h.choose else v
  have dz : d (zeroIndex n 1) = v := by
    simp only [d]
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact (first_ne_zero i hi.symm).elim
    · rfl
  have di : ∀ i, d (firstIndex i) = g i := by
    intro i
    have h : ∃ j, firstIndex i = firstIndex j := ⟨i, rfl⟩
    simp only [d, dif_pos h]
    rw [← first_inj h.choose_spec]
  let w : IntegerSobolev B 1 := ⟨d, by
    intro α
    change IsWeakDerivative B α (d (zeroIndex n 1)) (d α)
    rw [dz]
    rcases cases_idx α with hz | ⟨i, hi⟩
    · rw [hz, dz]
      intro φ
      change (∫ x in B.carrier, v x *
        coordinateDerivative (zeroIndex n 1) (fun y => φ y) x) =
        (-1 : ℂ) ^ (zeroIndex n 1).degree *
        (∫ x in B.carrier, v x * φ x)
      rw [coordinateDerivative, zero_dirs]
      simp [coordinateDerivativeList, MultiIndex.degree, zeroIndex]
    · rw [hi, di]
      exact weak_product a u v g hv hg i⟩
  refine ⟨w, ?_, ?_⟩
  · change ∀ᵐ x ∂volume.restrict B.carrier, d (zeroIndex n 1) x = _
    rwa [dz]
  · intro i
    change ∀ᵐ x ∂volume.restrict B.carrier, d (firstIndex i) x = _
    rw [di]
    exact hg i

theorem multiply_smooth_compact {n : ℕ} (B : LocalBall n)
    (η : TestFunction B.toOpens ℝ ⊤) (u : IntegerSobolev B 1) :
    ∃ w : IntegerSobolev B 1,
      (∀ᵐ x ∂volume.restrict B.carrier,
        value w x = (η x : ℂ) ^ 2 * value u x) ∧
      ∀ i : Fin n, ∀ᵐ x ∂volume.restrict B.carrier,
        gradient w i x = (η x : ℂ) ^ 2 * gradient u i x +
          (2 * (η x : ℂ) *
            coordinateDerivativeList [i] (fun y => (η y : ℂ)) x) * value u x := by
  let a : TestFunction B.toOpens ℂ ⊤ := TestFunction.postcompCLM Complex.ofRealCLM η
  obtain ⟨w, hv, hg⟩ := multiply_test (productTest a a) u
  refine ⟨w, ?_, ?_⟩
  · simpa only [productTest, TestFunction.coe_mk, a,
      TestFunction.postcompCLM_apply, Function.comp_apply, Complex.ofRealCLM_apply,
      pow_two] using hv
  · intro i
    filter_upwards [hg i] with x hx
    rw [partialTest_eq, product_deriv] at hx
    simp only [productTest, TestFunction.coe_mk, a,
      TestFunction.postcompCLM_apply, Function.comp_apply, Complex.ofRealCLM_apply,
      partialTest_eq, pow_two] at hx
    rw [hx]
    ring
end DedekindZetaZeroFree.KPContLocalEnergy.SobolevEnergyEstimates

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.WeakH2.FluxIdentity
section








noncomputable section

namespace DedekindZetaZeroFree.WeakH2.FluxRaw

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

open KPContLocalEnergy.SobolevEnergyEstimates KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation

theorem weighted_coefficient_difference_bound {n : ℕ} (mid outer : LocalBall n)
    {cρ Cρ κ Λ L : ℝ} (D : Coefficients outer cρ Cρ κ Λ)
    (hD : WeightedFirstBound D L) (hcenter : mid.center = outer.center)
    (k : Fin n) (t : ℝ) (ht : t ≠ 0)
    (hsafe : |t| < outer.radius - mid.radius)
    (x : Space n) (hx : x ∈ mid.carrier) (i j : Fin n) :
    ‖differenceQuotient k t (fun y => (D.density y * D.matrix y i j : ℝ)) x‖ ≤ L := by
  let a : Space n → ℝ := fun y => D.density y * D.matrix y i j
  let e : Space n := EuclideanSpace.single k 1
  have hmem (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : x + (s * t) • e ∈ outer.carrier := by
    have hnorm : ‖(s * t) • e‖ ≤ |t| := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1]
      simp only [e, PiLp.norm_single, norm_one, mul_one]
      nlinarith [abs_nonneg t, hs.2]
    have hx' : dist x outer.center < mid.radius := by
      simpa only [LocalBall.carrier, Metric.mem_ball, hcenter] using hx
    change dist (x + (s * t) • e) outer.center < outer.radius
    have htri := dist_triangle (x + (s * t) • e) x outer.center
    have heq : dist (x + (s * t) • e) x = ‖(s * t) • e‖ := by simp [dist_eq_norm]
    rw [heq] at htri
    linarith
  have hda (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      DifferentiableAt ℝ a (x + (s * t) • e) := by
    have hsm : ContDiffOn ℝ (⊤ : ℕ∞) a outer.carrier := D.density_smooth.mul (D.matrix_smooth i j)
    exact (hsm.differentiableOn (by simp) _ (hmem s hs)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hmem s hs))
  have hd (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s : ℝ => a (x + (s * t) • e))
        (t * fderiv ℝ a (x + (s * t) • e) e) (Set.Icc 0 1) s := by
    have hline := (((hasDerivAt_id s).mul_const t).smul_const e).const_add x
    convert ((hda s hs).hasFDerivAt.comp_hasDerivAt s hline).hasDerivWithinAt using 1
    · rfl
    · simp only [one_mul, map_smul, smul_eq_mul]
  have hb (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) :
      ‖t * fderiv ℝ a (x + (s * t) • e) e‖ ≤ |t| * L := by
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hD _ (hmem s ⟨hs.1, hs.2.le⟩) i j k) (abs_nonneg t)
  have hm := norm_image_sub_le_of_norm_deriv_le_segment_01' hd hb
  simp only [one_mul, zero_mul, zero_smul, add_zero] at hm
  change ‖(t : ℂ)⁻¹ * ((a (x + t • e) : ℂ) - (a x : ℂ))‖ ≤ L
  rw [norm_mul, norm_inv, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have htpos : 0 < |t| := abs_pos.mpr ht
  exact (inv_mul_le_iff₀ htpos).2 (by simpa only [Real.norm_eq_abs] using hm)

theorem quotient_star {n : ℕ} (f : Space n → ℂ) (k : Fin n) (t : ℝ) :
    differenceQuotient k t (fun x => star (f x)) = fun x => star (differenceQuotient k t f x) := by
  funext x
  simp [differenceQuotient]

end DifferenceTestAtoms

private theorem flux_matrix_bound {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ} (D : Coefficients B cρ Cρ κ Λ)
    (hκ : 0 < κ) (x : Space n) (hx : x ∈ B.carrier) (i j : Fin n) :
    |D.matrix x i j| ≤ |Λ| := by
  classical
  have hd (k : Fin n) : 0 ≤ D.matrix x k k := by
    have h := D.ellipticity x hx (EuclideanSpace.single k 1)
    simp [PiLp.norm_single, PiLp.single_apply] at h
    linarith
  have hu (k : Fin n) : D.matrix x k k ≤ Λ := by
    have h := D.upper_bound x hx (EuclideanSpace.single k 1)
    simpa [PiLp.norm_single, PiLp.single_apply] using h
  by_cases hij : i = j
  · subst j
    rw [abs_of_nonneg (hd i)]
    exact (hu i).trans (le_abs_self Λ)
  have hnorm (t : ℝ) :
      ‖(EuclideanSpace.single i 1 + EuclideanSpace.single j t : Space n)‖ ^ 2 = 1 + t ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, PiLp.add_apply, PiLp.single_apply,
      add_sq, Finset.sum_add_distrib, hij, Ne.symm hij]
  have hquad (t : ℝ) := D.upper_bound x hx
    (EuclideanSpace.single i 1 + EuclideanSpace.single j t)
  simp only [hnorm] at hquad
  have hq (t : ℝ) :
      D.matrix x i i + 2 * D.matrix x i j * t + D.matrix x j j * t ^ 2 ≤ Λ * (1 + t ^ 2) := by
    have h := hquad t
    simp [PiLp.add_apply, mul_add, add_mul, Finset.sum_add_distrib,
      PiLp.single_apply, D.symmetric x hx j i] at h
    nlinarith [h]
  apply abs_le.mpr
  constructor <;> nlinarith [hq 1, hq (-1), hd i, hd j, le_abs_self Λ]

private theorem flux_density_memLp {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : Coefficients B cρ Cρ κ Λ) (hcρ : 0 < cρ) :
    MemLp (fun x => (D.density x : ℂ)) ⊤ (volume.restrict B.carrier) := by
  apply memLp_top_of_bound
    ((Complex.continuous_ofReal.comp_continuousOn D.density_smooth.continuousOn).aestronglyMeasurable
      Metric.isOpen_ball.measurableSet) Cρ
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  simp only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (le_trans hcρ.le (D.density_bounds x hx).1)]
  exact (D.density_bounds x hx).2

private theorem flux_matrix_memLp {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : Coefficients B cρ Cρ κ Λ) (hκ : 0 < κ) (i j : Fin n) :
    MemLp (fun x => (D.matrix x i j : ℂ)) ⊤ (volume.restrict B.carrier) := by
  apply memLp_top_of_bound
    ((Complex.continuous_ofReal.comp_continuousOn (D.matrix_smooth i j).continuousOn).aestronglyMeasurable
      Metric.isOpen_ball.measurableSet) |Λ|
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  simpa using flux_matrix_bound D hκ x hx i j

private theorem flux_cutoffGradient_memLp {n : ℕ} {B : LocalBall n}
    (η : TestFunction B.toOpens ℝ ⊤) (q : IntegerSobolev B 1) (i : Fin n) :
    MemLp (cutoffGradient η q i) 2 volume := by
  obtain ⟨v, hv, hg⟩ := KPContLocalEnergy.SobolevEnergyEstimates.multiply_smooth_compact B η q
  apply (memLp_indicator_iff_restrict (s := B.carrier) Metric.isOpen_ball.measurableSet.nullMeasurableSet).2
  exact (Lp.memLp (gradient v i)).ae_eq (hg i)

private theorem flux_pairing {n : ℕ} (mid outer : LocalBall n)
    (f g : Space n → ℂ) (hf : MemLp f 2 (volume.restrict outer.carrier))
    (hg : MemLp g 2 volume) (hgs : ∀ x, x ∉ mid.carrier → g x = 0)
    (k : Fin n) (t : ℝ) :
    (∫ x in outer.carrier, f x * (-differenceQuotient k (-t) g x)) =
      ∫ x in mid.carrier, differenceQuotient k t (outer.carrier.indicator f) x * g x := by
  have hF : MemLp (outer.carrier.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet).2 hf
  calc
    _ = ∫ x in outer.carrier, outer.carrier.indicator f x *
        (-differenceQuotient k (-t) g x) := by
      apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
      intro x hx
      simp only [Set.indicator_of_mem (show x ∈ outer.carrier from hx)]
    _ = ∫ x, outer.carrier.indicator f x * (-differenceQuotient k (-t) g x) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hx])
    _ = ∫ x, differenceQuotient k t (outer.carrier.indicator f) x * g x :=
      DifferenceTestAtoms.exactIBP _ _ hF hg k t
    _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hgs x hx, mul_zero])).symm

theorem difference_flux_identity_of_tested {n : ℕ} (mid outer : LocalBall n)
    (hcenter : mid.center = outer.center) (hgap : mid.radius < outer.radius)
    (η : TestFunction mid.toOpens ℝ ⊤) (k : Fin n) (t : ℝ) (ht : t ≠ 0)
    (hstep : |t| < outer.radius - mid.radius)
    (hsafe : Metric.cthickening |t| (tsupport (fun x => η x)) ⊆ mid.carrier)
    {cρ Cρ κ Λ : ℝ} (hcρ : 0 < cρ) (hκ : 0 < κ)
    (D : Coefficients outer cρ Cρ κ Λ) (z : ℂ)
    (u : IntegerSobolev outer 1) (h : BallL2 outer)
    (q : IntegerSobolev mid 1)
    (hqvalue : ∀ᵐ x ∂volume.restrict mid.carrier,
      value q x = differenceQuotient k t (zeroExtension (value u)) x)
    (hqgradient : ∀ j : Fin n, ∀ᵐ x ∂volume.restrict mid.carrier,
      gradient q j x = differenceQuotient k t (zeroExtension (gradient u j)) x)
    (w : IntegerSobolev outer 1)
    (hwvalue : ∀ᵐ x ∂volume.restrict outer.carrier,
      value w x = -differenceQuotient k (-t) (cutoffValue η q) x)
    (hwgradient : ∀ i : Fin n, ∀ᵐ x ∂volume.restrict outer.carrier,
      gradient w i x = -differenceQuotient k (-t) (cutoffGradient η q i) x)
    (hpde : (∫ x in outer.carrier, (D.density x : ℂ) *
      ∑ i, ∑ j, (D.matrix x i j : ℂ) * gradient u j x * star (gradient w i x)) -
      z * (∫ x in outer.carrier, (D.density x : ℂ) * value u x * star (value w x)) =
        ∫ x in outer.carrier, (D.density x : ℂ) * h x * star (value w x)) :
    (∫ x in mid.carrier, ∑ i : Fin n, ∑ j : Fin n,
      (((D.density (x + t • EuclideanSpace.single k 1) *
          D.matrix (x + t • EuclideanSpace.single k 1) i j : ℝ) : ℂ) *
          differenceQuotient k t (zeroExtension (gradient u j)) x +
        differenceQuotient k t (fun y => ((D.density y * D.matrix y i j : ℝ) : ℂ)) x *
          gradient u j x) * star (cutoffGradient η q i x)) =
      z * (∫ x in outer.carrier, (D.density x : ℂ) * value u x * star (value w x)) +
        (∫ x in outer.carrier, (D.density x : ℂ) * h x * star (value w x)) := by
  classical
  have hsub : mid.carrier ⊆ outer.carrier := by
    intro x hx
    change dist x outer.center < outer.radius
    have hx' : dist x outer.center < mid.radius := by
      simpa only [LocalBall.carrier, Metric.mem_ball, hcenter] using hx
    exact hx'.trans hgap
  let a : Fin n → Fin n → Space n → ℂ := fun i j x =>
    ((D.density x * D.matrix x i j : ℝ) : ℂ)
  let f : Fin n → Fin n → Space n → ℂ := fun i j x => a i j x * gradient u j x
  let F : Fin n → Fin n → Space n → ℂ := fun i j => outer.carrier.indicator (f i j)
  have hf (i j : Fin n) : MemLp (f i j) 2 (volume.restrict outer.carrier) := by
    have hm : MemLp (fun x => (D.matrix x i j : ℂ) * gradient u j x) 2
        (volume.restrict outer.carrier) :=
      (flux_matrix_memLp D hκ i j).fun_mul (Lp.memLp (gradient u j))
    have hd : MemLp (fun x => (D.density x : ℂ) *
        ((D.matrix x i j : ℂ) * gradient u j x)) 2 (volume.restrict outer.carrier) :=
      (flux_density_memLp D hcρ).fun_mul hm
    simpa only [f, a, Complex.ofReal_mul, mul_assoc] using hd
  have hF (i j : Fin n) : MemLp (F i j) 2 volume :=
    (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet).2 (hf i j)
  let E : Fin n → Fin n → Space n → ℂ := fun i j x =>
    (a i j (x + t • EuclideanSpace.single k 1) *
      differenceQuotient k t (zeroExtension (gradient u j)) x +
      differenceQuotient k t (a i j) x * gradient u j x) * star (cutoffGradient η q i x)
  have hexp (i j : Fin n) (x : Space n) (hx : x ∈ mid.carrier) :
      E i j x = differenceQuotient k t (F i j) x * star (cutoffGradient η q i x) := by
    have hxB := hsub hx
    have hxt := safe_segment_mem mid outer hcenter k t hstep hx (le_refl |t|)
    simp only [E, F, f, differenceQuotient, zeroExtension,
      Set.indicator_of_mem hxB, Set.indicator_of_mem hxt]
    ring
  have hE (i j : Fin n) : Integrable (E i j) (volume.restrict mid.carrier) := by
    apply (((DifferenceTestAtoms.quotient_memLp _ (hF i j) k t).mono_measure
      Measure.restrict_le_self).integrable_mul
      ((flux_cutoffGradient_memLp η q i).star.mono_measure Measure.restrict_le_self)).congr
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact (hexp i j x hx).symm
  have hp (i j : Fin n) :
      (∫ x in outer.carrier, f i j x * star (gradient w i x)) =
        ∫ x in mid.carrier, E i j x := by
    calc
      _ = ∫ x in outer.carrier, f i j x *
          (-differenceQuotient k (-t) (fun y => star (cutoffGradient η q i y)) x) := by
        apply integral_congr_ae
        filter_upwards [hwgradient i] with x hx
        simp only [hx, star_neg, DifferenceTestAtoms.quotient_star]
      _ = ∫ x in mid.carrier, differenceQuotient k t (F i j) x *
          star (cutoffGradient η q i x) :=
        flux_pairing mid outer _ _ (hf i j) (flux_cutoffGradient_memLp η q i).star
          (fun x hx => by simp [cutoffGradient, hx]) k t
      _ = _ := by
        apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
        intro x hx
        exact (hexp i j x hx).symm
  have henergy :
      (∫ x in outer.carrier, (D.density x : ℂ) * ∑ i, ∑ j,
        (D.matrix x i j : ℂ) * gradient u j x * star (gradient w i x)) =
      ∫ x in mid.carrier, ∑ i, ∑ j, E i j x := by
    have hi (i j : Fin n) : Integrable (fun x => f i j x * star (gradient w i x))
        (volume.restrict outer.carrier) :=
      (hf i j).integrable_mul (Lp.memLp (gradient w i)).star
    calc
      _ = ∫ x in outer.carrier, ∑ i, ∑ j, f i j x * star (gradient w i x) := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp only [Finset.mul_sum, f, a, Complex.ofReal_mul, mul_assoc]
      _ = ∑ i, ∑ j, ∫ x in outer.carrier, f i j x * star (gradient w i x) := by
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
        congr 1
        funext i
        exact integral_finsetSum _ (fun j _ => hi i j)
      _ = ∑ i, ∑ j, ∫ x in mid.carrier, E i j x := by
        simp_rw [hp]
      _ = _ := by
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hE i j))]
        congr 1
        funext i
        exact (integral_finsetSum _ (fun j _ => hE i j)).symm
  change (∫ x in mid.carrier, ∑ i, ∑ j, E i j x) = _
  rw [← henergy]
  exact sub_eq_iff_eq_add.mp hpde |>.trans (add_comm _ _)

end DedekindZetaZeroFree.WeakH2.FluxRaw

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.EllipticEquations.EnergyEstimates.CutoffQuadraticForms
section






noncomputable section

namespace DedekindZetaZeroFree.KPContLocalEnergy.SobolevEnergyEstimates

open MeasureTheory KPContLocalNorm Raw

private theorem re_ofReal_sq (a : ℝ) : RCLike.re ((a : ℂ) ^ 2) = a ^ 2 := by
  change ((a : ℂ) ^ 2).re = a ^ 2
  rw [sq, Complex.mul_re]
  simp
  ring

theorem lp_norm_sq_eq_integral {n : ℕ} {B : LocalBall n} (f : BallL2 B) :
    ‖f‖ ^ 2 = ∫ x in B.carrier, ‖f x‖ ^ 2 := by
  have h1 : RCLike.re (inner ℂ f f) = ‖f‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    exact re_ofReal_sq ‖f‖
  rw [← h1, MeasureTheory.L2.inner_def, ← integral_re (MeasureTheory.L2.integrable_inner f f)]
  apply integral_congr_ae
  filter_upwards with x
  rw [inner_self_eq_norm_sq_to_K]
  exact re_ofReal_sq ‖f x‖
private theorem raw_complex_quadratic_real {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℂ) :
    (∑ i, ∑ j, (a i j : ℂ) * g j * star (g i)).re =
      (∑ i, ∑ j, a i j * (g i).re * (g j).re) +
      (∑ i, ∑ j, a i j * (g i).im * (g j).im) := by
  change Complex.reAddGroupHom (∑ i, ∑ j, _) = _
  simp only [map_sum]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change ((a i j : ℂ) * g j * star (g i)).re = _
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, zero_add, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem Raw.Coefficients.complex_ellipticity {n : ℕ} {B : LocalBall n}
    {cρ Cρ κ Λ : ℝ} (D : Coefficients B cρ Cρ κ Λ)
    (x : Space n) (hx : x ∈ B.carrier) (g : Fin n → ℂ) :
    κ * (∑ i, ‖g i‖ ^ 2) ≤
      (∑ i, ∑ j, (D.matrix x i j : ℂ) * g j * star (g i)).re := by
  let reG : Space n := WithLp.toLp 2 (fun i => (g i).re)
  let imG : Space n := WithLp.toLp 2 (fun i => (g i).im)
  have hre := D.ellipticity x hx reG
  have him := D.ellipticity x hx imG
  rw [EuclideanSpace.real_norm_sq_eq] at hre him
  change κ * (∑ i, (g i).re ^ 2) ≤ _ at hre
  change κ * (∑ i, (g i).im ^ 2) ≤ _ at him
  rw [raw_complex_quadratic_real]
  have hn : (∑ i, ‖g i‖ ^ 2) = (∑ i, (g i).re ^ 2) + (∑ i, (g i).im ^ 2) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, pow_two]
  rw [hn, mul_add]
  exact add_le_add hre him

theorem Raw.Coefficients.matrix_entry_bound {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : Coefficients B cρ Cρ κ Λ) (hκ : 0 ≤ κ)
    (x : Space n) (hx : x ∈ B.carrier) (i j : Fin n) : |D.matrix x i j| ≤ Λ := by
  classical
  have hdi : κ ≤ D.matrix x i i := by
    have hh := D.ellipticity x hx (EuclideanSpace.single i (1 : ℝ))
    simpa [PiLp.norm_single, PiLp.single_apply, mul_ite, ite_mul] using hh
  have hdiu : D.matrix x i i ≤ Λ := by
    have hh := D.upper_bound x hx (EuclideanSpace.single i (1 : ℝ))
    simpa [PiLp.norm_single, PiLp.single_apply, mul_ite, ite_mul] using hh
  have hdju : D.matrix x j j ≤ Λ := by
    have hh := D.upper_bound x hx (EuclideanSpace.single j (1 : ℝ))
    simpa [PiLp.norm_single, PiLp.single_apply, mul_ite, ite_mul] using hh
  by_cases hij : i = j
  · subst j
    rw [abs_of_nonneg (hκ.trans hdi)]
    exact hdiu
  · have hplus := D.ellipticity x hx (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ))
    have hminus := D.ellipticity x hx (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ))
    have hp : 0 ≤ ∑ a, ∑ b, D.matrix x a b *
        (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ)) a *
        (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ)) b :=
      (mul_nonneg hκ (sq_nonneg _)).trans hplus
    have hm : 0 ≤ ∑ a, ∑ b, D.matrix x a b *
        (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)) a *
        (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)) b :=
      (mul_nonneg hκ (sq_nonneg _)).trans hminus
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.single_apply,
      mul_add, add_mul, mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_ite, ite_mul, mul_zero, zero_mul, mul_one, one_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at hp hm
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_add_distrib, Finset.sum_sub_distrib] at hp hm
    rw [D.symmetric x hx j i] at hp hm
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Raw.Coefficients.mixed_cutoff_form_bound {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : Coefficients B cρ Cρ κ Λ) (hκ : 0 ≤ κ)
    (x : Space n) (hx : x ∈ B.carrier) {K : ℝ} (hK : 0 ≤ K)
    (t : ℝ) (g d : Fin n → ℂ) (v : ℂ) (hd : ∀ i, ‖d i‖ ≤ K) :
    ‖∑ i, ∑ j, (D.matrix x i j : ℂ) * g j * star ((2 * (t : ℂ) * d i) * v)‖ ≤
      2 * |t| * K * Λ * (n : ℝ) * (∑ j, ‖g j‖) * ‖v‖ := by
  classical
  let i₀ : Fin n := ⟨0, B.dimension_pos⟩
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (D.matrix_entry_bound hκ x hx i₀ i₀)
  calc
    ‖∑ i, ∑ j, (D.matrix x i j : ℂ) * g j * star ((2 * (t : ℂ) * d i) * v)‖ ≤
        ∑ i, ∑ j, ‖(D.matrix x i j : ℂ) * g j * star ((2 * (t : ℂ) * d i) * v)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, Λ * ‖g j‖ * (2 * |t| * K * ‖v‖) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
      norm_num only [Complex.norm_ofNat]
      gcongr
      · exact D.matrix_entry_bound hκ x hx i j
      · exact hd i
    _ = 2 * |t| * K * Λ * (n : ℝ) * (∑ j, ‖g j‖) * ‖v‖ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

theorem uniform_cutoff_with_derivative_bound (n : ℕ) (r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    ∃ K : ℝ, 0 < K ∧ ∀ (inner outer : LocalBall n),
      inner.center = outer.center → inner.radius = r → outer.radius = R →
      ∃ η : TestFunction outer.toOpens ℝ ⊤,
        (∀ x ∈ inner.carrier, η x = 1) ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ (i : Fin n) x,
          ‖coordinateDerivativeList [i] (fun y => (η y : ℂ)) x‖ ≤ K) := by
  let b : ContDiffBump (0 : Space n) := ⟨r, (r + R) / 2, hr, by linarith⟩
  have hb : ContDiff ℝ (⊤ : ℕ∞) b := b.contDiff
  obtain ⟨K, hK⟩ := b.hasCompactSupport.fderiv ℝ |>.exists_bound_of_continuous
    (hb.continuous_fderiv (by simp))
  refine ⟨|K| + 1, by positivity, ?_⟩
  intro inner outer hcenter hir hor
  let g : Space n → ℝ := fun x => b (x - outer.center)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hb.comp (contDiff_id.sub contDiff_const)
  have hts : tsupport g ⊆ outer.carrier := by
    change tsupport (b ∘ (Homeomorph.subRight outer.center)) ⊆ outer.carrier
    rw [tsupport_comp_eq_preimage, b.tsupport_eq]
    intro x hx
    have hh : dist (x - outer.center) 0 ≤ (r + R) / 2 := hx
    have hnorm : dist x outer.center ≤ (r + R) / 2 := by
      simpa [dist_eq_norm] using hh
    change dist x outer.center < outer.radius
    rw [hor]
    linarith
  have hcompact : HasCompactSupport g := by
    exact b.hasCompactSupport.comp_homeomorph (Homeomorph.subRight outer.center)
  let η : TestFunction outer.toOpens ℝ ⊤ := ⟨g, hg, hcompact, hts⟩
  refine ⟨η, ?_, ?_, ?_⟩
  · intro x hx
    change b (x - outer.center) = 1
    apply b.one_of_mem_closedBall
    change dist (x - outer.center) 0 ≤ r
    have hh : dist x outer.center < r := by simpa [LocalBall.carrier, hcenter, hir] using hx
    simpa [dist_eq_norm] using hh.le
  · intro x
    exact ⟨b.nonneg, b.le_one⟩
  · intro i x
    have hdg : fderiv ℝ g x = fderiv ℝ b (x - outer.center) := by
      change fderiv ℝ (b ∘ (fun y => id y - outer.center)) x = _
      rw [fderiv_comp x (hb.differentiable (by simp)).differentiableAt
        ((differentiable_id.sub_const outer.center).differentiableAt)]
      rw [fderiv_sub_const, fderiv_id, ContinuousLinearMap.comp_id]
      rfl
    have hcast : fderiv ℝ (fun y => (η y : ℂ)) x =
        Complex.ofRealCLM.comp (fderiv ℝ g x) := by
      change fderiv ℝ (Complex.ofRealCLM ∘ g) x = _
      rw [fderiv_comp x Complex.ofRealCLM.differentiableAt
        (hg.differentiable (by simp)).differentiableAt, ContinuousLinearMap.fderiv]
    change ‖fderiv ℝ (fun y => (η y : ℂ)) x (EuclideanSpace.single i 1)‖ ≤ _
    rw [hcast, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      Complex.norm_real, hdg]
    have hbound := (fderiv ℝ b (x - outer.center)).le_opNorm (EuclideanSpace.single i 1)
    simp only [PiLp.norm_single, norm_one, mul_one] at hbound
    exact hbound.trans ((hK _).trans (by linarith [le_abs_self K]))

private theorem young_sum {n : ℕ} (a T : ℝ) (ha : 0 < a) (g : Fin n → ℂ)
    (t : ℝ) (v : ℂ) :
    T * |t| * (∑ j, ‖g j‖) * ‖v‖ ≤
      a / 2 * (t ^ 2 * ∑ j, ‖g j‖ ^ 2) +
        (n : ℝ) * T ^ 2 / (2 * a) * ‖v‖ ^ 2 := by
  have hp (j : Fin n) :
      T * |t| * ‖g j‖ * ‖v‖ ≤
        a / 2 * (t ^ 2 * ‖g j‖ ^ 2) + T ^ 2 / (2 * a) * ‖v‖ ^ 2 := by
    have hh := sq_nonneg (a * |t| * ‖g j‖ - T * ‖v‖)
    have ht : |t| ^ 2 = t ^ 2 := sq_abs t
    have hi : 0 < 2 * a := by positivity
    apply (mul_le_mul_iff_left₀ hi).mp
    have he : (a / 2 * (t ^ 2 * ‖g j‖ ^ 2) + T ^ 2 / (2 * a) * ‖v‖ ^ 2) * (2 * a) =
        a ^ 2 * (t ^ 2 * ‖g j‖ ^ 2) + T ^ 2 * ‖v‖ ^ 2 := by field_simp
    rw [he, ← ht]
    nlinarith [hh]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp j)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
    mul_assoc, mul_div_assoc, mul_left_comm, mul_comm] using hh

theorem pointwise_cutoff_coercivity {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : Coefficients B cρ Cρ κ Λ) (hcρ : 0 < cρ) (hκ : 0 < κ)
    (x : Space n) (hx : x ∈ B.carrier) {K : ℝ} (hK : 0 ≤ K)
    (t : ℝ) (g d : Fin n → ℂ) (v : ℂ) (hd : ∀ i, ‖d i‖ ≤ K) :
    (cρ * κ) / 2 * (t ^ 2 * ∑ i, ‖g i‖ ^ 2) ≤
      ((D.density x : ℂ) * ∑ i, ∑ j, (D.matrix x i j : ℂ) * g j *
        star ((t : ℂ) ^ 2 * g i + (2 * (t : ℂ) * d i) * v)).re +
      (n : ℝ) * (Cρ * (2 * K * Λ * (n : ℝ))) ^ 2 / (2 * (cρ * κ)) * ‖v‖ ^ 2 := by
  classical
  let Q := ∑ i, ∑ j, (D.matrix x i j : ℂ) * g j * star (g i)
  let J := ∑ i, ∑ j, (D.matrix x i j : ℂ) * g j * star ((2 * (t : ℂ) * d i) * v)
  have hρ := D.density_bounds x hx
  have hρ0 : 0 ≤ D.density x := hcρ.le.trans hρ.1
  have hΛ : 0 ≤ Λ := by
    let i : Fin n := ⟨0, B.dimension_pos⟩
    exact (abs_nonneg _).trans (D.matrix_entry_bound hκ.le x hx i i)
  have hsplit : (∑ i, ∑ j, (D.matrix x i j : ℂ) * g j *
        star ((t : ℂ) ^ 2 * g i + (2 * (t : ℂ) * d i) * v)) = (t : ℂ) ^ 2 * Q + J := by
    simp only [map_add, map_mul, map_pow, Complex.star_def, Complex.conj_ofReal,
      mul_add, Finset.sum_add_distrib, Q, J]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hmain : cρ * κ * (t ^ 2 * ∑ i, ‖g i‖ ^ 2) ≤ D.density x * t ^ 2 * Q.re := by
    have he := D.complex_ellipticity x hx g
    have he0 : 0 ≤ Q.re := (by positivity : 0 ≤ κ * ∑ i, ‖g i‖ ^ 2).trans he
    calc
      _ = cρ * (t ^ 2 * (κ * ∑ i, ‖g i‖ ^ 2)) := by ring
      _ ≤ D.density x * (t ^ 2 * (κ * ∑ i, ‖g i‖ ^ 2)) := by gcongr; exact hρ.1
      _ ≤ D.density x * (t ^ 2 * Q.re) := by gcongr
      _ = _ := by ring
  have hmix : D.density x * ‖J‖ ≤
      (Cρ * (2 * K * Λ * (n : ℝ))) * |t| * (∑ j, ‖g j‖) * ‖v‖ := by
    have hmix' := D.mixed_cutoff_form_bound hκ.le x hx hK t g d v hd
    have hnonneg : 0 ≤ 2 * |t| * K * Λ * (n : ℝ) * (∑ j, ‖g j‖) * ‖v‖ := by positivity
    have hbound := mul_le_mul_of_nonneg_left hmix' hρ0
    have hbound' := mul_le_mul_of_nonneg_right hρ.2 hnonneg
    calc
      _ ≤ D.density x * (2 * |t| * K * Λ * (n : ℝ) * (∑ j, ‖g j‖) * ‖v‖) := hbound
      _ ≤ Cρ * (2 * |t| * K * Λ * (n : ℝ) * (∑ j, ‖g j‖) * ‖v‖) := hbound'
      _ = _ := by ring
  have hy := young_sum (cρ * κ) (Cρ * (2 * K * Λ * (n : ℝ))) (mul_pos hcρ hκ) g t v
  have hlow : -‖J‖ ≤ J.re := by
    exact (neg_le_neg (Complex.abs_re_le_norm J)).trans (neg_abs_le _)
  have hmixlow := mul_le_mul_of_nonneg_left hlow hρ0
  rw [hsplit, mul_add]
  rw [← Complex.ofReal_pow]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, zero_mul, mul_zero, sub_zero, zero_add]
  nlinarith

theorem pointwise_cutoff_lower_order {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : Coefficients B cρ Cρ κ Λ) (hcρ : 0 < cρ)
    (x : Space n) (hx : x ∈ B.carrier) {M : ℝ} (hM : 0 ≤ M)
    (z v h : ℂ) (hz : ‖z‖ ≤ M) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (z * ((D.density x : ℂ) * v * star ((t : ℂ) ^ 2 * v)) +
      (D.density x : ℂ) * h * star ((t : ℂ) ^ 2 * v)).re ≤
      Cρ * (M + 1) * ‖v‖ ^ 2 + Cρ * ‖h‖ ^ 2 := by
  have hρ := D.density_bounds x hx
  have hρ0 : 0 ≤ D.density x := hcρ.le.trans hρ.1
  have hCρ : 0 ≤ Cρ := hρ0.trans hρ.2
  have ht : ‖(t : ℂ) ^ 2 * v‖ ≤ ‖v‖ := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    nlinarith [norm_nonneg v]
  have hbound :
      (z * ((D.density x : ℂ) * v * star ((t : ℂ) ^ 2 * v)) +
        (D.density x : ℂ) * h * star ((t : ℂ) ^ 2 * v)).re ≤
        M * (Cρ * ‖v‖ * ‖v‖) + Cρ * ‖h‖ * ‖v‖ := by
    calc
      _ ≤ ‖z * ((D.density x : ℂ) * v * star ((t : ℂ) ^ 2 * v)) +
        (D.density x : ℂ) * h * star ((t : ℂ) ^ 2 * v)‖ := Complex.re_le_norm _
      _ ≤ ‖z * ((D.density x : ℂ) * v * star ((t : ℂ) ^ 2 * v))‖ +
        ‖(D.density x : ℂ) * h * star ((t : ℂ) ^ 2 * v)‖ := norm_add_le _ _
      _ ≤ M * (Cρ * ‖v‖ * ‖v‖) + Cρ * ‖h‖ * ‖v‖ := by
        simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]
        gcongr
        · exact hρ.2
        · simpa only [norm_mul] using ht
        · exact hρ.2
        · simpa only [norm_mul] using ht
  have hs : ‖h‖ * ‖v‖ ≤ ‖v‖ ^ 2 + ‖h‖ ^ 2 := by nlinarith [sq_nonneg (‖h‖ - ‖v‖)]
  have hs' := mul_le_mul_of_nonneg_left hs hCρ
  nlinarith

 theorem raw_index_cases {n : ℕ} (α : MultiIndex n 1) :
    α = zeroIndex n 1 ∨ ∃ i : Fin n, α = firstIndex i := by
  classical
  by_cases hz : ∀ i, (α.val i).val = 0
  · left
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact hz i
  · obtain ⟨i, hi⟩ := not_forall.mp hz
    right
    refine ⟨i, ?_⟩
    have hs := Finset.sum_le_one_iff.mp α.property
    have hone := (hs i i (Finset.mem_univ _) (Finset.mem_univ _) hi hi).2
    apply Subtype.ext
    funext j
    apply Fin.ext
    by_cases hji : j = i
    · subst j
      simpa [firstIndex] using hone
    · have hj : (α.val j).val = 0 := by
        by_contra hj
        exact hji (hs j i (Finset.mem_univ _) (Finset.mem_univ _) hj hi).1
      simpa [firstIndex, hji] using hj

 theorem raw_first_ne_zero {n : ℕ} (i : Fin n) :
    firstIndex i ≠ zeroIndex n 1 := by
  intro h
  have hd := congrArg (fun α : MultiIndex n 1 => (α.val i).val) h
  simpa [firstIndex, zeroIndex] using hd
 theorem raw_first_injective {n : ℕ} :
    Function.Injective (@firstIndex n) := by
  intro i j h
  have he := congrArg (fun α : MultiIndex n 1 => (α.val i).val) h
  by_contra hij
  simpa [firstIndex, hij] using he
 def raw_index_equiv (n : ℕ) : Option (Fin n) ≃ MultiIndex n 1 :=
  Equiv.ofBijective (fun i => i.elim (zeroIndex n 1) firstIndex) (by
    constructor
    · intro i j hij
      cases i with
      | none =>
        cases j with
        | none => rfl
        | some j => exact False.elim (raw_first_ne_zero j hij.symm)
      | some i =>
        cases j with
        | none => exact False.elim (raw_first_ne_zero i hij)
        | some j => exact congrArg some (raw_first_injective hij)
    · intro α
      rcases raw_index_cases α with hz | ⟨i, hi⟩
      · exact ⟨none, hz.symm⟩
      · exact ⟨some i, hi.symm⟩)

theorem raw_first_order_sum {n : ℕ} (F : MultiIndex n 1 → ℝ) :
    (∑ α, F α) = F (zeroIndex n 1) + ∑ i : Fin n, F (firstIndex i) := by
  classical
  rw [← (raw_index_equiv n).sum_comp F]
  change (∑ i : Option (Fin n), F (i.elim (zeroIndex n 1) firstIndex)) = _
  simp [Fintype.sum_option]

private theorem energy_density_memLp {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : Coefficients B cρ Cρ κ Λ) (hcρ : 0 < cρ) :
    MemLp (fun x => (D.density x : ℂ)) ⊤ (volume.restrict B.carrier) := by
  apply memLp_top_of_bound
    ((Complex.continuous_ofReal.comp_continuousOn D.density_smooth.continuousOn).aestronglyMeasurable
      Metric.isOpen_ball.measurableSet) Cρ
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  simp only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (hcρ.le.trans (D.density_bounds x hx).1)]
  exact (D.density_bounds x hx).2

private theorem energy_matrix_memLp {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : Coefficients B cρ Cρ κ Λ) (hκ : 0 < κ) (i j : Fin n) :
    MemLp (fun x => (D.matrix x i j : ℂ)) ⊤ (volume.restrict B.carrier) := by
  apply memLp_top_of_bound
    ((Complex.continuous_ofReal.comp_continuousOn (D.matrix_smooth i j).continuousOn).aestronglyMeasurable
      Metric.isOpen_ball.measurableSet) Λ
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  simpa using D.matrix_entry_bound hκ.le x hx i j

private theorem energy_integrable {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : Coefficients B cρ Cρ κ Λ) (hcρ : 0 < cρ) (hκ : 0 < κ)
    (u w : IntegerSobolev B 1) :
    Integrable (fun x => (D.density x : ℂ) * ∑ i, ∑ j,
      (D.matrix x i j : ℂ) * gradient u j x * star (gradient w i x))
      (volume.restrict B.carrier) := by
  simp only [Finset.mul_sum, ← mul_assoc]
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  have hm : MemLp (fun x => (D.density x : ℂ) *
      ((D.matrix x i j : ℂ) * gradient u j x)) 2 (volume.restrict B.carrier) :=
    (energy_density_memLp D hcρ).mul
      (show MemLp (fun x => (D.matrix x i j : ℂ) * gradient u j x) 2
        (volume.restrict B.carrier) from
        (energy_matrix_memLp D hκ i j).mul (Lp.memLp (gradient u j)))
  convert hm.integrable_mul (Lp.memLp (gradient w i)).star using 1
  ext x
  simp [mul_assoc]

private theorem mass_integrable {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : Coefficients B cρ Cρ κ Λ) (hcρ : 0 < cρ) (f g : BallL2 B) :
    Integrable (fun x => (D.density x : ℂ) * f x * star (g x))
      (volume.restrict B.carrier) := by
  have hm : MemLp (fun x => (D.density x : ℂ) * f x) 2
      (volume.restrict B.carrier) := (energy_density_memLp D hcρ).mul (Lp.memLp f)
  exact hm.integrable_mul (Lp.memLp g).star

set_option maxHeartbeats 800000 in

theorem cutoff_quadratic_form_bound (n : ℕ) (hn : 0 < n)
    (r R cρ Cρ κ Λ M : ℝ) (hr : 0 < r) (hrR : r < R)
    (hcρ : 0 < cρ) (hκ : 0 < κ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (inner outer : LocalBall n),
      inner.center = outer.center → inner.radius = r → outer.radius = R →
      ∃ η : TestFunction outer.toOpens ℝ ⊤,
        (∀ x ∈ inner.carrier, η x = 1) ∧
        ∀ (D : Coefficients outer cρ Cρ κ Λ) (z : ℂ), ‖z‖ ≤ M →
        ∀ (u : IntegerSobolev outer 1) (h : BallL2 outer)
          (w : IntegerSobolev outer 1),
        (∀ᵐ x ∂volume.restrict outer.carrier,
          value w x = (η x : ℂ) ^ 2 * value u x) →
        (∀ i : Fin n, ∀ᵐ x ∂volume.restrict outer.carrier,
          gradient w i x = (η x : ℂ) ^ 2 * gradient u i x +
            (2 * (η x : ℂ) *
              coordinateDerivativeList [i] (fun y => (η y : ℂ)) x) * value u x) →
        ((∫ x in outer.carrier, (D.density x : ℂ) *
          ∑ i, ∑ j, (D.matrix x i j : ℂ) * gradient u j x * star (gradient w i x)) -
            z * (∫ x in outer.carrier,
              (D.density x : ℂ) * value u x * star (value w x)) =
              ∫ x in outer.carrier, (D.density x : ℂ) * h x * star (value w x)) →
        (∑ α : MultiIndex n 1,
          ∫ x in inner.carrier, ‖u.derivatives α x‖ ^ 2) ≤
          (C * (‖value u‖ + ‖h‖)) ^ 2 := by
  classical
  obtain ⟨K, hK, hcut⟩ := uniform_cutoff_with_derivative_bound n r R hr hrR
  let a := (cρ * κ) / 2
  let b := (n : ℝ) * (Cρ * (2 * K * Λ * (n : ℝ))) ^ 2 / (2 * (cρ * κ))
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let L := 1 + (b + |Cρ| * (M + 2)) / a
  have hL : 1 ≤ L := by
    have hh : 0 ≤ (b + |Cρ| * (M + 2)) / a := by positivity
    dsimp [L]; linarith
  refine ⟨L + 1, by linarith, ?_⟩
  intro inner outer hcenter hir hor
  obtain ⟨η, hηinner, hηrange, hηder⟩ := hcut inner outer hcenter hir hor
  refine ⟨η, hηinner, ?_⟩
  intro D z hz u h w hw hgw heq
  let μ := volume.restrict outer.carrier
  let E := fun x => (D.density x : ℂ) * ∑ i, ∑ j,
    (D.matrix x i j : ℂ) * gradient u j x * star (gradient w i x)
  let V := fun x => (D.density x : ℂ) * value u x * star (value w x)
  let H := fun x => (D.density x : ℂ) * h x * star (value w x)
  let G := fun x => (η x) ^ 2 * ∑ i, ‖gradient u i x‖ ^ 2
  have hEi : Integrable E μ := energy_integrable D hcρ hκ u w
  have hVi : Integrable V μ := mass_integrable D hcρ (value u) (value w)
  have hHi : Integrable H μ := mass_integrable D hcρ h (value w)
  have hUi : Integrable (fun x => ‖value u x‖ ^ 2) μ :=
    (Lp.memLp (value u)).integrable_norm_pow (by norm_num)
  have hhi : Integrable (fun x => ‖h x‖ ^ 2) μ :=
    (Lp.memLp h).integrable_norm_pow (by norm_num)
  have hgi (i : Fin n) : Integrable (fun x => ‖gradient u i x‖ ^ 2) μ :=
    (Lp.memLp (gradient u i)).integrable_norm_pow (by norm_num)
  have hgs : Integrable (fun x => ∑ i, ‖gradient u i x‖ ^ 2) μ :=
    integrable_finsetSum _ (fun i _ => hgi i)
  have hGi : Integrable G μ := by
    apply hgs.bdd_mul (c := 1) (η.continuous.pow 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change η x ^ 2 ≤ 1
    have ht := hηrange x
    nlinarith
  have hcoer : ∀ᵐ x ∂μ, a * G x ≤ (E x).re + b * ‖value u x‖ ^ 2 := by
    have hgall : ∀ᵐ x ∂μ, ∀ i : Fin n,
        gradient w i x = (η x : ℂ) ^ 2 * gradient u i x +
          (2 * (η x : ℂ) * coordinateDerivativeList [i] (fun y => (η y : ℂ)) x) * value u x :=
      (ae_all_iff).mpr hgw
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hgall] with x hx hgx
    dsimp [E]
    simp only [hgx]
    exact pointwise_cutoff_coercivity D hcρ hκ x hx hK.le (η x)
      (fun i => gradient u i x) _ (value u x) (fun i => hηder i x)
  have hlower : ∀ᵐ x ∂μ, (z * V x + H x).re ≤
      Cρ * (M + 1) * ‖value u x‖ ^ 2 + Cρ * ‖h x‖ ^ 2 := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hw] with x hx hwx
    dsimp [V, H]
    rw [hwx]
    exact pointwise_cutoff_lower_order D hcρ x hx hM z (value u x) (h x) hz (η x)
      (hηrange x).1 (hηrange x).2
  have hEre : Integrable (fun x => (E x).re) μ := Complex.reCLM.integrable_comp hEi
  have hZH : Integrable (fun x => (z * V x + H x).re) μ :=
    Complex.reCLM.integrable_comp ((hVi.const_mul z).add hHi)
  have hcoerint := integral_mono_ae (hGi.const_mul a) (hEre.add (hUi.const_mul b)) hcoer
  have hlowerint := integral_mono_ae hZH
    ((hUi.const_mul (Cρ * (M + 1))).add (hhi.const_mul Cρ)) hlower
  have hident : (∫ x, E x ∂μ) = z * (∫ x, V x ∂μ) + (∫ x, H x ∂μ) := by
    exact sub_eq_iff_eq_add.mp heq |>.trans (add_comm _ _)
  have hrealident : (∫ x, (E x).re ∂μ) = ∫ x, (z * V x + H x).re ∂μ := by
    change (∫ x, RCLike.re (E x) ∂μ) = ∫ x, RCLike.re (z * V x + H x) ∂μ
    have hsum : Integrable (fun x => z * V x + H x) μ := (hVi.const_mul z).add hHi
    rw [integral_re hEi, integral_re hsum,
      integral_add (hVi.const_mul z) hHi, integral_const_mul, hident]
  simp only [Pi.add_apply] at hcoerint hlowerint
  rw [integral_const_mul, integral_add hEre (hUi.const_mul b), integral_const_mul,
    hrealident] at hcoerint
  rw [integral_add (hUi.const_mul (Cρ * (M + 1))) (hhi.const_mul Cρ),
    integral_const_mul, integral_const_mul] at hlowerint
  have henergy : a * (∫ x, G x ∂μ) ≤
      (b + Cρ * (M + 1)) * ‖value u‖ ^ 2 + Cρ * ‖h‖ ^ 2 := by
    change a * (∫ x, G x ∂μ) ≤ _ at hcoerint
    change (∫ x, (z * V x + H x).re ∂μ) ≤
      Cρ * (M + 1) * (∫ x in outer.carrier, ‖value u x‖ ^ 2) +
        Cρ * (∫ x in outer.carrier, ‖h x‖ ^ 2) at hlowerint
    change a * (∫ x, G x ∂μ) ≤ (∫ x, (z * V x + H x).re ∂μ) +
      b * (∫ x in outer.carrier, ‖value u x‖ ^ 2) at hcoerint
    rw [← lp_norm_sq_eq_integral (value u)] at hcoerint
    rw [← lp_norm_sq_eq_integral (value u), ← lp_norm_sq_eq_integral h] at hlowerint
    nlinarith
  have hsub : inner.carrier ⊆ outer.carrier := by
    intro x hx
    change dist x outer.center < outer.radius
    have hdist : dist x outer.center < r := by
      simpa [LocalBall.carrier, hcenter, hir] using hx
    rw [hor]
    exact hdist.trans hrR
  have hvalue : (∫ x in inner.carrier, ‖value u x‖ ^ 2) ≤ ‖value u‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral]
    exact setIntegral_mono_set hUi (Filter.Eventually.of_forall (fun x => sq_nonneg _))
      (Filter.Eventually.of_forall (fun x => hsub (a := x)))
  have hgrad : (∑ i, ∫ x in inner.carrier, ‖gradient u i x‖ ^ 2) ≤ ∫ x, G x ∂μ := by
    have hGinner : (∫ x in inner.carrier, G x) =
        ∑ i, ∫ x in inner.carrier, ‖gradient u i x‖ ^ 2 := by
      calc
        _ = ∫ x in inner.carrier, ∑ i, ‖gradient u i x‖ ^ 2 := by
          apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
          intro x hx
          dsimp [G]
          rw [hηinner x hx]
          simp
        _ = _ := integral_finsetSum _ (fun i _ => (hgi i).mono_measure
          (Measure.restrict_mono hsub le_rfl))
    rw [← hGinner]
    exact setIntegral_mono_set hGi (Filter.Eventually.of_forall (fun x => by dsimp [G]; positivity))
      (Filter.Eventually.of_forall (fun x => hsub (a := x)))
  have htotal : (∑ α : MultiIndex n 1,
      ∫ x in inner.carrier, ‖u.derivatives α x‖ ^ 2) ≤ ‖value u‖ ^ 2 + ∫ x, G x ∂μ := by
    rw [raw_first_order_sum]
    exact add_le_add hvalue hgrad
  have hcoefficient : b + Cρ * (M + 1) ≤ b + |Cρ| * (M + 2) := by
    have ht := mul_le_mul_of_nonneg_right (le_abs_self Cρ) (by linarith : 0 ≤ M + 1)
    nlinarith [abs_nonneg Cρ]
  have hcoeffh : Cρ ≤ b + |Cρ| * (M + 2) := by
    nlinarith [le_abs_self Cρ, abs_nonneg Cρ, mul_nonneg (abs_nonneg Cρ) hM]
  have hbound : (∫ x, G x ∂μ) ≤ (L - 1) * (‖value u‖ ^ 2 + ‖h‖ ^ 2) := by
    apply (mul_le_mul_iff_right₀ ha).mp
    have hLa : (L - 1) * a = b + |Cρ| * (M + 2) := by
      dsimp [L]
      field_simp
      <;> ring
    rw [← mul_assoc, mul_comm a (L - 1), hLa]
    calc
      a * (∫ x, G x ∂μ) ≤ (b + Cρ * (M + 1)) * ‖value u‖ ^ 2 + Cρ * ‖h‖ ^ 2 := henergy
      _ ≤ (b + |Cρ| * (M + 2)) * (‖value u‖ ^ 2 + ‖h‖ ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_right hcoefficient (sq_nonneg ‖value u‖),
          mul_le_mul_of_nonneg_right hcoeffh (sq_nonneg ‖h‖)]
  calc
    _ ≤ ‖value u‖ ^ 2 + (L - 1) * (‖value u‖ ^ 2 + ‖h‖ ^ 2) :=
      htotal.trans (add_le_add_right hbound _)
    _ ≤ L * (‖value u‖ ^ 2 + ‖h‖ ^ 2) := by nlinarith [sq_nonneg ‖h‖]
    _ ≤ ((L + 1) * (‖value u‖ + ‖h‖)) ^ 2 := by
      have hsq : ‖value u‖ ^ 2 + ‖h‖ ^ 2 ≤ (‖value u‖ + ‖h‖) ^ 2 := by
        nlinarith [norm_nonneg (value u), norm_nonneg h]
      have hLL : L ≤ (L + 1) ^ 2 := by nlinarith [sq_nonneg L]
      have hh := mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ L)
      have hh' := mul_le_mul_of_nonneg_right hLL (sq_nonneg (‖value u‖ + ‖h‖))
      nlinarith

end DedekindZetaZeroFree.KPContLocalEnergy.SobolevEnergyEstimates

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.EllipticRegularity.DifferenceQuotientEnergy
section







noncomputable section

namespace DedekindZetaZeroFree.WeakH2.CoerciveDifference

open MeasureTheory KPContLocalNorm
open KPContLocalEnergy.SobolevEnergyEstimates.Raw

private theorem quotient_value_norm_le {n : ℕ} (mid outer : LocalBall n)
    (hcenter : mid.center = outer.center) (hgap : mid.radius < outer.radius)
    (u : IntegerSobolev outer 1) (k : Fin n) (t : ℝ)
    (ht : t ≠ 0) (hsafe : |t| < outer.radius - mid.radius)
    (q : IntegerSobolev mid 1)
    (hq : ∀ᵐ x ∂volume.restrict mid.carrier,
      value q x = differenceQuotient k t (zeroExtension (value u)) x) :
    ‖value q‖ ≤ ‖gradient u k‖ := by
  obtain ⟨q', hq', _, hnorm⟩ :=
    localized_difference_quotient mid outer hcenter hgap u k t ht hsafe
  have he : value q = value q' := by
    apply Lp.ext
    filter_upwards [hq, hq'] with x hx hx'
    exact hx.trans hx'.symm
  simpa only [he] using hnorm

private theorem gradient_norm_le_sobolevNorm {n : ℕ} {outer : LocalBall n}
    (u : IntegerSobolev outer 1) (k : Fin n) :
    ‖gradient u k‖ ≤ u.sobolevNorm := by
  have hs : ‖gradient u k‖ ^ 2 ≤ u.sobolevNorm ^ 2 := by
    rw [u.sobolevNorm_sq]
    exact Finset.single_le_sum (fun α _ => sq_nonneg ‖u.derivatives α‖)
      (Finset.mem_univ (firstIndex k))
  have hu : 0 ≤ u.sobolevNorm := Real.sqrt_nonneg _
  nlinarith [norm_nonneg (gradient u k)]

private theorem l2_pairing_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f g : X → ℂ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, f x * star (g x) ∂μ‖ ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  have he : (∫ x, f x * star (g x) ∂μ) = inner ℂ (hg.toLp g) (hf.toLp f) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    simp [RCLike.inner_apply, hx, hy]
  rw [he]
  exact (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)

private theorem l2_multiplier_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a f : X → ℂ) (hf : MemLp f 2 μ) (ha : MemLp a ⊤ μ)
    (C : ℝ) (hC : 0 ≤ C) (hab : ∀ᵐ x ∂μ, ‖a x‖ ≤ C) :
    ‖(show MemLp (fun x => a x * f x) 2 μ from ha.fun_mul hf).toLp (fun x => a x * f x)‖ ≤ C * ‖hf.toLp f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have hm : MemLp (fun x => a x * f x) 2 μ := ha.fun_mul hf
  filter_upwards [hm.coeFn_toLp, hf.coeFn_toLp, hab] with x hx hy hb
  rw [hx, hy, norm_mul]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

private theorem component_norm_le_sobolevNorm {n : ℕ} {outer : LocalBall n}
    (u : IntegerSobolev outer 1) (α : MultiIndex n 1) :
    ‖u.derivatives α‖ ≤ u.sobolevNorm := by
  have hs : ‖u.derivatives α‖ ^ 2 ≤ u.sobolevNorm ^ 2 := by
    rw [u.sobolevNorm_sq]
    exact Finset.single_le_sum (fun β _ => sq_nonneg ‖u.derivatives β‖) (Finset.mem_univ α)
  have hu : 0 ≤ u.sobolevNorm := Real.sqrt_nonneg _
  nlinarith [norm_nonneg (u.derivatives α)]

private theorem compact_sobolev_extension {n : ℕ} (B T : LocalBall n)
    (v : IntegerSobolev B 1) (K : Set (Space n)) (hK : IsCompact K)
    (hKB : K ⊆ B.carrier) (hKT : K ⊆ T.carrier)
    (hv : ∀ᵐ x ∂volume.restrict B.carrier, x ∉ K → value v x = 0) :
    ∃ V : IntegerSobolev T 1, ∀ α : MultiIndex n 1,
      (∀ᵐ x ∂volume.restrict T.carrier, V.derivatives α x =
        KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.compactZeroExtension K (v.derivatives α) x) ∧
      ‖V.derivatives α‖ = ‖v.derivatives α‖ := by
  let F := fun α => KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.compactZeroExtension K (v.derivatives α)
  have hF : ∀ α, MemLp (F α) 2 volume := fun α =>
    KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.compactZeroExtension_memLp hK hKB _
  let d := fun α => ((hF α).mono_measure (Measure.restrict_le_self (s := T.carrier))).toLp (F α)
  have hd : ∀ α, ∀ᵐ x ∂volume.restrict T.carrier, d α x = F α x := fun α => MemLp.coeFn_toLp _
  have hw : ∀ α, IsWeakDerivative T α (d (zeroIndex n 1)) (d α) := by
    intro α φ
    have he := KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.compactZeroExtension_weak_identity
      B v K hK hKB hv α (fun y => φ y) φ.contDiff
    change (∫ x in T.carrier, d (zeroIndex n 1) x * coordinateDerivative α (fun y => φ y) x) =
      (-1 : ℂ) ^ α.degree * ∫ x in T.carrier, d α x * φ x
    have hleft : (∫ x in T.carrier, d (zeroIndex n 1) x * coordinateDerivative α (fun y => φ y) x) =
        ∫ x, F (zeroIndex n 1) x * coordinateDerivative α (fun y => φ y) x := by
      calc
        _ = ∫ x in T.carrier, F (zeroIndex n 1) x * coordinateDerivative α (fun y => φ y) x := by
          apply integral_congr_ae
          filter_upwards [hd (zeroIndex n 1)] with x hx
          rw [hx]
        _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          have hn : x ∉ K := fun h => hx (hKT h)
          simp [F, KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.compactZeroExtension, hn])
    have hright : (∫ x in T.carrier, d α x * φ x) = ∫ x, F α x * φ x := by
      calc
        _ = ∫ x in T.carrier, F α x * φ x := by
          apply integral_congr_ae
          filter_upwards [hd α] with x hx
          rw [hx]
        _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          have hn : x ∉ K := fun h => hx (hKT h)
          simp [F, KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.compactZeroExtension, hn])
    rw [hleft, hright]
    exact he
  refine ⟨⟨d, hw⟩, fun α => ⟨hd α, ?_⟩⟩
  have hz := KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.weak_derivatives_zero_off_compact B v K hK hv α
  have ha := KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.compactZeroExtension_ae (v.derivatives α) hz
  have he : eLpNorm (F α) 2 (volume.restrict T.carrier) =
      eLpNorm (v.derivatives α) 2 (volume.restrict B.carrier) := by
    calc
      _ = eLpNorm (F α) 2 volume := by
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict (show MeasurableSet T.carrier from Metric.isOpen_ball.measurableSet).nullMeasurableSet]
        congr 1
        ext x
        by_cases hx : x ∈ T.carrier
        · simp [hx]
        · have hn : x ∉ K := fun h => hx (hKT h)
          simp [hx, F, KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.compactZeroExtension, hn]
      _ = eLpNorm (F α) 2 (volume.restrict B.carrier) := by
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict (show MeasurableSet B.carrier from Metric.isOpen_ball.measurableSet).nullMeasurableSet]
        congr 1
        ext x
        by_cases hx : x ∈ B.carrier
        · simp [hx]
        · have hn : x ∉ K := fun h => hx (hKB h)
          simp [hx, F, KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.compactZeroExtension, hn]
      _ = _ := eLpNorm_congr_ae ha
  change ‖d α‖ = _
  rw [Lp.norm_toLp, Lp.norm_def, he]

private theorem compact_difference_value_norm_le {n : ℕ} (B outer : LocalBall n)
    (v : IntegerSobolev B 1) (K : Set (Space n)) (hK : IsCompact K)
    (hKB : K ⊆ B.carrier) (hKO : K ⊆ outer.carrier)
    (hv : ∀ᵐ x ∂volume.restrict B.carrier, x ∉ K → value v x = 0)
    (k : Fin n) (t : ℝ) (ht : t ≠ 0) (w : IntegerSobolev outer 1)
    (hw : ∀ᵐ x ∂volume.restrict outer.carrier, value w x =
      -differenceQuotient k (-t)
        (KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.compactZeroExtension K (value v)) x) :
    ‖value w‖ ≤ ‖gradient v k‖ := by
  let T : LocalBall n := ⟨outer.dimension_pos, outer.center,
    outer.radius + |t| + 1, by have := outer.radius_pos; positivity⟩
  have hOT : outer.carrier ⊆ T.carrier := by
    apply Metric.ball_subset_ball
    change outer.radius ≤ outer.radius + |t| + 1
    linarith [abs_nonneg t]
  obtain ⟨V, hV⟩ := compact_sobolev_extension B T v K hK hKB (hKO.trans hOT) hv
  have hglobal : zeroExtension (value V) =ᵐ[volume]
      KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.compactZeroExtension K (value v) := by
    filter_upwards [(ae_restrict_iff' Metric.isOpen_ball.measurableSet).1 (hV (zeroIndex n 1)).1]
      with x hx
    by_cases hxT : x ∈ T.carrier
    · simp [zeroExtension, hxT, hx hxT, value]
    · have hn : x ∉ K := fun h => hxT (hOT (hKO h))
      simp [zeroExtension, hxT, KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.compactZeroExtension, hn]
  have hquot : differenceQuotient k (-t) (zeroExtension (value V)) =ᵐ[volume]
      differenceQuotient k (-t)
        (KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.compactZeroExtension K (value v)) := by
    filter_upwards [hglobal, (measurePreserving_add_right volume
      ((-t) • EuclideanSpace.single k 1)).quasiMeasurePreserving.ae_eq_comp hglobal] with x hx hy
    change zeroExtension (value V) (x + (-t) • EuclideanSpace.single k 1) = _ at hy
    simp only [differenceQuotient, hx, hy, Function.comp_apply]
  obtain ⟨q, hq, _, hb⟩ := localized_difference_quotient outer T rfl
    (by change outer.radius < outer.radius + |t| + 1; linarith [abs_nonneg t])
    V k (-t) (neg_ne_zero.mpr ht) (by
      change |-t| < outer.radius + |t| + 1 - outer.radius
      rw [abs_neg]
      linarith)
  have he : value w = -(value q) := by
    apply Lp.ext
    filter_upwards [hw, hq, Lp.coeFn_neg (value q),
      hquot.filter_mono (ae_mono Measure.restrict_le_self)] with x hx hy hz hq'
    simp only [Pi.neg_apply] at hz
    rw [hx, hz, hy, hq']
  rw [he, norm_neg]
  exact hb.trans_eq (hV (firstIndex k)).2

private theorem cutoff_leibniz_norm_bound {n : ℕ} (B : LocalBall n)
    (η : TestFunction B.toOpens ℝ ⊤) (q v : IntegerSobolev B 1)
    (hη : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (G : ℝ) (hG : 0 ≤ G)
    (hd : ∀ (j : Fin n) x,
      ‖coordinateDerivativeList [j] (fun y => (η y : ℂ)) x‖ ≤ G)
    (hv : ∀ j : Fin n, ∀ᵐ x ∂volume.restrict B.carrier,
      gradient v j x = (η x : ℂ) ^ 2 * gradient q j x +
        2 * (η x : ℂ) * coordinateDerivativeList [j] (fun y => (η y : ℂ)) x * value q x)
    (k : Fin n) :
    ‖gradient v k‖ ≤ Real.sqrt (∑ j : Fin n, ∫ x in B.carrier,
      ‖(η x : ℂ) * gradient q j x‖ ^ 2) + 2 * G * ‖value q‖ := by
  let μ := volume.restrict B.carrier
  let a : Space n → ℂ := fun x => (η x : ℂ) * gradient q k x
  have hηm : MemLp (fun x => (η x : ℂ)) ⊤ μ := η.memLp_top.ofReal
  have ha : MemLp a 2 μ := hηm.fun_mul (Lp.memLp _)
  let b : Space n → ℂ := fun x => 2 * (η x : ℂ) *
    coordinateDerivativeList [k] (fun y => (η y : ℂ)) x
  have hdm : MemLp (coordinateDerivativeList [k] (fun y => (η y : ℂ))) ⊤ μ := by
    let ψ := TestFunction.postcompCLM Complex.ofRealCLM η
    let dψ : TestFunction B.toOpens ℂ ⊤ := TestFunction.lineDerivCLM ℝ (EuclideanSpace.single k 1) ψ
    have hp : MemLp (fun x => dψ x) ⊤ μ := dψ.memLp_top
    convert hp using 1
    ext x
    dsimp [dψ]
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le _ (by simp)]
    rfl
  have hb : MemLp b ⊤ μ := (hηm.const_mul (2 : ℂ)).fun_mul hdm
  have hηb : ∀ᵐ x ∂μ, ‖(η x : ℂ)‖ ≤ 1 := by
    filter_upwards with x
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hη x).1]
    exact (hη x).2
  have hbb : ∀ᵐ x ∂μ, ‖b x‖ ≤ 2 * G := by
    filter_upwards [hηb] with x hx
    dsimp [b]
    simp only [norm_mul]
    rw [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    calc
      2 * ‖(η x : ℂ)‖ * ‖coordinateDerivativeList [k] (fun y => (η y : ℂ)) x‖ ≤
          2 * 1 * G := by gcongr; exact hd k x
      _ = 2 * G := by ring
  have hηa : MemLp (fun x => (η x : ℂ) * a x) 2 μ := hηm.fun_mul ha
  have hbq : MemLp (fun x => b x * value q x) 2 μ := hb.fun_mul (Lp.memLp _)
  have he : gradient v k = hηa.toLp (fun x => (η x : ℂ) * a x) +
      hbq.toLp (fun x => b x * value q x) := by
    apply Lp.ext
    filter_upwards [hv k, Lp.coeFn_add (hηa.toLp _) (hbq.toLp _),
      hηa.coeFn_toLp, hbq.coeFn_toLp] with x hx hs ha' hb'
    simp only [Pi.add_apply] at hs
    rw [hs, ha', hb', hx]
    dsimp [a, b]
    ring
  have haa := l2_multiplier_bound (fun x => (η x : ℂ)) a ha hηm 1 zero_le_one hηb
  have hba := l2_multiplier_bound b (fun x => value q x) (Lp.memLp _) hb (2 * G) (by positivity) hbb
  have hqn : ‖(Lp.memLp (value q)).toLp (fun x => value q x)‖ = ‖value q‖ := by
    congr 1
    apply Lp.ext
    exact MemLp.coeFn_toLp _
  have hsq : ‖ha.toLp a‖ ^ 2 = ∫ x in B.carrier, ‖a x‖ ^ 2 := by
    rw [KPContLocalEnergy.SobolevEnergyEstimates.lp_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp] with x hx
    rw [hx]
  have hE : ‖ha.toLp a‖ ^ 2 ≤ ∑ j : Fin n, ∫ x in B.carrier,
      ‖(η x : ℂ) * gradient q j x‖ ^ 2 := by
    rw [hsq]
    exact Finset.single_le_sum (f := fun j : Fin n => ∫ x in B.carrier, ‖(η x : ℂ) * gradient q j x‖ ^ 2)
      (fun j _ => integral_nonneg (fun x => sq_nonneg _)) (Finset.mem_univ k)
  have hEn : 0 ≤ ∑ j : Fin n, ∫ x in B.carrier,
      ‖(η x : ℂ) * gradient q j x‖ ^ 2 := le_trans (sq_nonneg _) hE
  have han : ‖ha.toLp a‖ ≤ Real.sqrt (∑ j : Fin n, ∫ x in B.carrier,
      ‖(η x : ℂ) * gradient q j x‖ ^ 2) := by
    nlinarith [Real.sq_sqrt hEn, Real.sqrt_nonneg (∑ j : Fin n, ∫ x in B.carrier,
      ‖(η x : ℂ) * gradient q j x‖ ^ 2), norm_nonneg (ha.toLp a)]
  simp only [one_mul] at haa
  rw [he]
  exact (norm_add_le _ _).trans (by simpa only [one_mul, hqn] using add_le_add (haa.trans han) hba)

private theorem difference_test_value_norm_bound {n : ℕ} (mid outer : LocalBall n)
    (hsub : mid.carrier ⊆ outer.carrier) (η : TestFunction mid.toOpens ℝ ⊤)
    (q : IntegerSobolev mid 1) (hη : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (G : ℝ) (hG : 0 ≤ G)
    (hd : ∀ (j : Fin n) x,
      ‖coordinateDerivativeList [j] (fun y => (η y : ℂ)) x‖ ≤ G)
    (k : Fin n) (t : ℝ) (ht : t ≠ 0)
    (w : IntegerSobolev outer 1)
    (hw : ∀ᵐ x ∂volume.restrict outer.carrier,
      value w x = -differenceQuotient k (-t) (FluxRaw.cutoffValue η q) x) :
    ‖value w‖ ≤ Real.sqrt (∑ j : Fin n, ∫ x in mid.carrier,
      ‖(η x : ℂ) * gradient q j x‖ ^ 2) + 2 * G * ‖value q‖ := by
  obtain ⟨v, hv, hvg⟩ := KPContLocalEnergy.SobolevEnergyEstimates.multiply_smooth_compact mid η q
  let K := tsupport (fun x => η x)
  have hK : IsCompact K := η.hasCompactSupport
  have hKB : K ⊆ mid.carrier := η.tsupport_subset
  have hvs : ∀ᵐ x ∂volume.restrict mid.carrier, x ∉ K → value v x = 0 := by
    filter_upwards [hv] with x hx hn
    rw [hx, image_eq_zero_of_notMem_tsupport hn]
    simp
  have hext := FluxRaw.DifferenceTestAtoms.global_indicator_ae K hKB (value v)
    (fun x => (η x : ℂ) ^ 2 * value q x) hv (fun x hn => by
      rw [image_eq_zero_of_notMem_tsupport hn]
      simp)
  have hquot : differenceQuotient k (-t)
      (KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.compactZeroExtension K (value v)) =ᵐ[volume]
      differenceQuotient k (-t) (FluxRaw.cutoffValue η q) := by
    filter_upwards [hext, (measurePreserving_add_right volume
      ((-t) • EuclideanSpace.single k 1)).quasiMeasurePreserving.ae_eq_comp hext] with x hx hy
    simp only [differenceQuotient, Function.comp_apply, FluxRaw.cutoffValue] at *
    rw [hx, hy]
  have hwb : ∀ᵐ x ∂volume.restrict outer.carrier, value w x =
      -differenceQuotient k (-t)
        (KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.compactZeroExtension K (value v)) x := by
    filter_upwards [hw, hquot.filter_mono (ae_mono Measure.restrict_le_self)] with x hx hy
    exact hx.trans (congrArg Neg.neg hy.symm)
  have hvg' : ∀ j : Fin n, ∀ᵐ x ∂volume.restrict mid.carrier,
      gradient v j x = (η x : ℂ) ^ 2 * gradient q j x +
        2 * (η x : ℂ) * coordinateDerivativeList [j] (fun y => (η y : ℂ)) x * value q x := by
    intro j
    filter_upwards [hvg j] with x hx
    exact hx
  exact (compact_difference_value_norm_le mid outer v K hK hKB
    (hKB.trans hsub) hvs k t ht w hwb).trans
      (cutoff_leibniz_norm_bound mid η q v hη G hG hd hvg' k)

private theorem bounded_l2_pairing {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a f g : X → ℂ) (ha : MemLp a ⊤ μ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (C : ℝ) (hC : 0 ≤ C) (hab : ∀ᵐ x ∂μ, ‖a x‖ ≤ C) :
    ‖∫ x, a x * f x * star (g x) ∂μ‖ ≤ C * ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  have haf : MemLp (fun x => a x * f x) 2 μ := ha.fun_mul hf
  exact (l2_pairing_bound _ _ haf hg).trans
    (mul_le_mul_of_nonneg_right (l2_multiplier_bound a f hf ha C hC hab) (norm_nonneg _))

private theorem density_pairing_bound {n : ℕ} {outer : LocalBall n}
    {cρ Cρ κ Λ : ℝ} (D : Coefficients outer cρ Cρ κ Λ)
    (hcρ : 0 < cρ) (f g : BallL2 outer) :
    ‖∫ x in outer.carrier, (D.density x : ℂ) * f x * star (g x)‖ ≤ Cρ * ‖f‖ * ‖g‖ := by
  have hC : 0 ≤ Cρ := by
    have hx : outer.center ∈ outer.carrier := by
      simpa [LocalBall.carrier] using outer.radius_pos
    exact hcρ.le.trans ((D.density_bounds _ hx).1.trans (D.density_bounds _ hx).2)
  have hρ : MemLp (fun x => (D.density x : ℂ)) ⊤ (volume.restrict outer.carrier) := by
    apply memLp_top_of_bound
      ((Complex.continuous_ofReal.comp_continuousOn D.density_smooth.continuousOn).aestronglyMeasurable
        Metric.isOpen_ball.measurableSet) Cρ
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    simp only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (hcρ.le.trans (D.density_bounds x hx).1)]
    exact (D.density_bounds x hx).2
  have hbound : ∀ᵐ x ∂volume.restrict outer.carrier, ‖(D.density x : ℂ)‖ ≤ Cρ := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    simp only [Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (hcρ.le.trans (D.density_bounds x hx).1)]
    exact (D.density_bounds x hx).2
  have hfn : (Lp.memLp f).toLp (fun x => f x) = f := by
    apply Lp.ext
    exact MemLp.coeFn_toLp _
  have hgn : (Lp.memLp g).toLp (fun x => g x) = g := by
    apply Lp.ext
    exact MemLp.coeFn_toLp _
  simpa only [hfn, hgn] using bounded_l2_pairing _ _ _ hρ (Lp.memLp f) (Lp.memLp g) Cρ hC hbound

private theorem difference_lower_order_bound {n : ℕ} (mid outer : LocalBall n)
    (hsub : mid.carrier ⊆ outer.carrier) (η : TestFunction mid.toOpens ℝ ⊤)
    (q : IntegerSobolev mid 1) (hη : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (G M : ℝ) (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hd : ∀ (j : Fin n) x,
      ‖coordinateDerivativeList [j] (fun y => (η y : ℂ)) x‖ ≤ G)
    (k : Fin n) (t : ℝ) (ht : t ≠ 0)
    {cρ Cρ κ Λ : ℝ} (D : Coefficients outer cρ Cρ κ Λ) (hcρ : 0 < cρ)
    (z : ℂ) (hz : ‖z‖ ≤ M) (u : IntegerSobolev outer 1) (h : BallL2 outer)
    (hq : ‖value q‖ ≤ u.sobolevNorm) (w : IntegerSobolev outer 1)
    (hw : ∀ᵐ x ∂volume.restrict outer.carrier,
      value w x = -differenceQuotient k (-t) (FluxRaw.cutoffValue η q) x) :
    let N := u.sobolevNorm + ‖h‖
    let E := ∑ j : Fin n, ∫ x in mid.carrier, ‖(η x : ℂ) * gradient q j x‖ ^ 2
    ‖z * (∫ x in outer.carrier, (D.density x : ℂ) * value u x * star (value w x)) +
      (∫ x in outer.carrier, (D.density x : ℂ) * h x * star (value w x))‖ ≤
      (2 * G * |Cρ| * (M + 1)) * N ^ 2 + |Cρ| * (M + 1) * N * Real.sqrt E := by
  dsimp only
  let N := u.sobolevNorm + ‖h‖
  let E := ∑ j : Fin n, ∫ x in mid.carrier, ‖(η x : ℂ) * gradient q j x‖ ^ 2
  have hu0 : 0 ≤ u.sobolevNorm := Real.sqrt_nonneg _
  have hN : 0 ≤ N := add_nonneg hu0 (norm_nonneg _)
  have hu : ‖value u‖ ≤ N := (component_norm_le_sobolevNorm u (zeroIndex n 1)).trans (by
    dsimp [N]; linarith [norm_nonneg h])
  have hh : ‖h‖ ≤ N := by dsimp [N]; linarith [hu0]
  have hqN : ‖value q‖ ≤ N := hq.trans (by dsimp [N]; linarith [norm_nonneg h])
  have hwN : ‖value w‖ ≤ Real.sqrt E + 2 * G * N := by
    exact (difference_test_value_norm_bound mid outer hsub η q hη G hG hd k t ht w hw).trans
      (by dsimp [E]; gcongr)
  have hf := (density_pairing_bound D hcρ (value u) (value w)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self Cρ) (norm_nonneg _)) (norm_nonneg _))
  have hg := (density_pairing_bound D hcρ h (value w)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self Cρ) (norm_nonneg _)) (norm_nonneg _))
  calc
    _ ≤ ‖z‖ * ‖∫ x in outer.carrier, (D.density x : ℂ) * value u x * star (value w x)‖ +
        ‖∫ x in outer.carrier, (D.density x : ℂ) * h x * star (value w x)‖ := by
      simpa only [norm_mul] using norm_add_le
        (z * (∫ x in outer.carrier, (D.density x : ℂ) * value u x * star (value w x)))
        (∫ x in outer.carrier, (D.density x : ℂ) * h x * star (value w x))
    _ ≤ M * (|Cρ| * N * (Real.sqrt E + 2 * G * N)) +
        |Cρ| * N * (Real.sqrt E + 2 * G * N) := by
      gcongr
      · exact hf.trans (by gcongr)
      · exact hg.trans (by gcongr)
    _ = _ := by dsimp [N, E]; ring

private theorem norm_toLp_self {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℂ 2 μ) : (Lp.memLp f).toLp (fun x => f x) = f := by
  apply Lp.ext
  exact MemLp.coeFn_toLp _

private theorem l2_sq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℂ) (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

private theorem integrated_flux_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (n : ℕ) (a b : Fin n → Fin n → X → ℂ) (F H S U : Fin n → X → ℂ)
    (ha : ∀ i j, MemLp (a i j) ⊤ μ) (hb : ∀ i j, MemLp (b i j) ⊤ μ)
    (hF : ∀ j, MemLp (F j) 2 μ) (hH : ∀ j, MemLp (H j) 2 μ)
    (hS : ∀ j, MemLp (S j) 2 μ) (hU : ∀ j, MemLp (U j) 2 μ)
    (K L V W T c : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hV : 0 ≤ V)
    (hW : 0 ≤ W) (hT : 0 ≤ T)
    (hab : ∀ i j, ∀ᵐ x ∂μ, ‖a i j x‖ ≤ K)
    (hbb : ∀ i j, ∀ᵐ x ∂μ, ‖b i j x‖ ≤ L)
    (hFn : ∀ j, ‖(hF j).toLp (F j)‖ ≤ V)
    (hHn : ∀ j, ‖(hH j).toLp (H j)‖ ≤ W)
    (hSn : ∀ j, ‖(hS j).toLp (S j)‖ ≤ V + W)
    (hUn : ∀ j, ‖(hU j).toLp (U j)‖ ≤ T)
    (hco : ∀ᵐ x ∂μ, c * (∑ j, ‖F j x‖ ^ 2) ≤
      (∑ i, ∑ j, a i j x * F j x * star (F i x)).re) :
    c * (∑ j, ∫ x, ‖F j x‖ ^ 2 ∂μ) ≤
      (∫ x, ∑ i, ∑ j, (a i j x * F j x * star (F i x) +
        a i j x * F j x * star (H i x) + b i j x * U j x * star (S i x)) ∂μ).re +
      (n : ℝ) ^ 2 * (K * V * W + L * T * (V + W)) := by
  classical
  let p := fun i j x => a i j x * F j x * star (F i x)
  let e := fun i j x => a i j x * F j x * star (H i x) + b i j x * U j x * star (S i x)
  have hp : ∀ i j, Integrable (p i j) μ := fun i j =>
    (show MemLp (fun x => a i j x * F j x) 2 μ from (ha i j).fun_mul (hF j)).integrable_mul (hF i).star
  have he : ∀ i j, Integrable (e i j) μ := fun i j =>
    ((show MemLp (fun x => a i j x * F j x) 2 μ from (ha i j).fun_mul (hF j)).integrable_mul (hH i).star).add
      ((show MemLp (fun x => b i j x * U j x) 2 μ from (hb i j).fun_mul (hU j)).integrable_mul (hS i).star)
  have hpi : Integrable (fun x => ∑ i, ∑ j, p i j x) μ :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hp i j))
  have hei : Integrable (fun x => ∑ i, ∑ j, e i j x) μ :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => he i j))
  have hmain : c * (∑ j, ∫ x, ‖F j x‖ ^ 2 ∂μ) ≤ (∫ x, ∑ i, ∑ j, p i j x ∂μ).re := by
    change _ ≤ RCLike.re (∫ x, ∑ i, ∑ j, p i j x ∂μ)
    rw [← integral_re hpi, ← integral_finsetSum _ (fun j _ => by
      simpa using (hF j).integrable_norm_rpow (by norm_num) (by norm_num)), ← integral_const_mul]
    apply integral_mono_ae
    · exact (integrable_finsetSum _ (fun j _ => by
        simpa using (hF j).integrable_norm_rpow (by norm_num) (by norm_num))).const_mul c
    · exact hpi.re
    · exact hco
  have heb : ∀ i j, ‖∫ x, e i j x ∂μ‖ ≤ K * V * W + L * T * (V + W) := by
    intro i j
    dsimp only [e]
    change ‖∫ x, (a i j x * F j x * star (H i x) + b i j x * U j x * star (S i x)) ∂μ‖ ≤ _
    have h1 : Integrable (fun x => a i j x * F j x * star (H i x)) μ :=
      (show MemLp (fun x => a i j x * F j x) 2 μ from (ha i j).fun_mul (hF j)).integrable_mul (hH i).star
    have h2 : Integrable (fun x => b i j x * U j x * star (S i x)) μ :=
      (show MemLp (fun x => b i j x * U j x) 2 μ from (hb i j).fun_mul (hU j)).integrable_mul (hS i).star
    rw [integral_add h1 h2]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · exact (bounded_l2_pairing _ _ _ (ha i j) (hF j) (hH i) K hK (hab i j)).trans (by gcongr; exact hFn j; exact hHn i)
    · exact (bounded_l2_pairing _ _ _ (hb i j) (hU j) (hS i) L hL (hbb i j)).trans (by gcongr; exact hUn j; exact hSn i)
  have herr : ‖∫ x, ∑ i, ∑ j, e i j x ∂μ‖ ≤ (n : ℝ) ^ 2 * (K * V * W + L * T * (V + W)) := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => he i j))]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, (K * V * W + L * T * (V + W)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [integral_finsetSum _ (fun j _ => he i j)]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => heb i j))
      _ = _ := by simp [pow_two, mul_assoc]; ring
  have hsplit : (∫ x, ∑ i, ∑ j, (p i j x + e i j x) ∂μ) =
      (∫ x, ∑ i, ∑ j, p i j x ∂μ) + ∫ x, ∑ i, ∑ j, e i j x ∂μ := by
    simp_rw [Finset.sum_add_distrib]
    exact integral_add hpi hei
  have hre : -(∫ x, ∑ i, ∑ j, e i j x ∂μ).re ≤ (n : ℝ)^2 * (K * V * W + L * T * (V + W)) :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans herr)
  have hz := congrArg Complex.re hsplit
  simp only [Complex.add_re] at hz
  dsimp only [p, e] at hz hmain hre
  simp only [add_assoc] at hz ⊢
  linarith

set_option maxHeartbeats 1600000 in

theorem uniform_difference_energy_inequality (n : ℕ) (hn : 0 < n)
    (r R cρ Cρ κ Λ L M G : ℝ) (hr : 0 < r) (hrR : r < R)
    (hcρ : 0 < cρ) (hκ : 0 < κ) (hL : 0 ≤ L) (hM : 0 ≤ M) (hG : 0 < G) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (mid outer : LocalBall n),
      mid.center = outer.center → mid.radius = (r + R) / 2 → outer.radius = R →
      ∀ η : TestFunction mid.toOpens ℝ ⊤,
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
        (∀ (j : Fin n) (x : Space n),
          ‖coordinateDerivativeList [j] (fun y => (η y : ℂ)) x‖ ≤ G) →
        Metric.cthickening ((R - r) / 8) (tsupport (fun x => η x)) ⊆ mid.carrier →
        ∀ D : Coefficients outer cρ Cρ κ Λ,
          (∀ x ∈ outer.carrier, ∀ i j k : Fin n,
            ‖fderiv ℝ (fun y => D.density y * D.matrix y i j) x
              (EuclideanSpace.single k 1)‖ ≤ L) →
          ∀ z : ℂ, ‖z‖ ≤ M → ∀ (u : IntegerSobolev outer 1) (h : BallL2 outer),
            ∀ (k : Fin n) (t : ℝ), t ≠ 0 → |t| < (R - r) / 8 →
            ∀ (q : IntegerSobolev mid 1) (w : IntegerSobolev outer 1),
              (∀ᵐ x ∂volume.restrict mid.carrier,
                value q x = differenceQuotient k t (zeroExtension (value u)) x) →
              (∀ j : Fin n, ∀ᵐ x ∂volume.restrict mid.carrier,
                gradient q j x = differenceQuotient k t (zeroExtension (gradient u j)) x) →
              (∀ᵐ x ∂volume.restrict outer.carrier,
                value w x = -differenceQuotient k (-t)
                  (mid.carrier.indicator (fun y => (η y : ℂ) ^ 2 * value q y)) x) →
              (∀ j : Fin n, ∀ᵐ x ∂volume.restrict outer.carrier,
                gradient w j x = -differenceQuotient k (-t)
                  (mid.carrier.indicator (fun y => (η y : ℂ) ^ 2 * gradient q j y +
                    2 * (η y : ℂ) * coordinateDerivativeList [j]
                      (fun a => (η a : ℂ)) y * value q y)) x) →
              ((∫ x in outer.carrier, (D.density x : ℂ) *
                ∑ i, ∑ j, (D.matrix x i j : ℂ) * gradient u j x * star (gradient w i x)) -
                z * (∫ x in outer.carrier, (D.density x : ℂ) * value u x * star (value w x)) =
                  ∫ x in outer.carrier, (D.density x : ℂ) * h x * star (value w x)) →
              let E := ∑ j : Fin n, ∫ x in mid.carrier,
                ‖(η x : ℂ) * differenceQuotient k t (zeroExtension (gradient u j)) x‖ ^ 2
              cρ * κ * E ≤ A * (u.sobolevNorm + ‖h‖) ^ 2 +
                B * (u.sobolevNorm + ‖h‖) * Real.sqrt E := by
  classical
  let K := |Cρ| * |Λ|
  let A := (2 * G * |Cρ| * (M + 1)) + (n : ℝ)^2 * (L * (2 * G))
  let B := |Cρ| * (M + 1) + (n : ℝ)^2 * (K * (2 * G) + L)
  refine ⟨A, B, by dsimp [A]; positivity, by dsimp [B, K]; positivity, ?_⟩
  intro mid outer hc hmr hor η hη hd hsupport D hD z hz u h k t ht hsmall q w hq hqg hw hwg hpde
  dsimp only
  have hgap : mid.radius < outer.radius := by rw [hmr, hor]; linarith
  have hstep : |t| < outer.radius - mid.radius := by rw [hmr, hor]; linarith
  have hsub : mid.carrier ⊆ outer.carrier := by
    rw [LocalBall.carrier, LocalBall.carrier, hc]
    exact Metric.ball_subset_ball hgap.le
  have hshift : ∀ x ∈ mid.carrier, x + t • EuclideanSpace.single k 1 ∈ outer.carrier :=
    fun x hx => safe_segment_mem mid outer hc k t hstep hx (le_refl _)
  have hsafe : Metric.cthickening |t| (tsupport (fun x => η x)) ⊆ mid.carrier :=
    (Metric.cthickening_mono hsmall.le _).trans hsupport
  have hflux := FluxRaw.difference_flux_identity_of_tested mid outer hc hgap η k t ht hstep
    hsafe hcρ hκ D z u h q hq hqg w hw hwg hpde
  let μ := volume.restrict mid.carrier
  let N := u.sobolevNorm + ‖h‖
  let E := ∑ j : Fin n, ∫ x in mid.carrier, ‖(η x : ℂ) * gradient q j x‖ ^ 2
  have hN : 0 ≤ N := add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hqN : ‖value q‖ ≤ N :=
    ((quotient_value_norm_le mid outer hc hgap u k t ht hstep q hq).trans
      (gradient_norm_le_sobolevNorm u k)).trans (by dsimp [N]; linarith [norm_nonneg h])
  have hqU : ‖value q‖ ≤ u.sobolevNorm :=
    (quotient_value_norm_le mid outer hc hgap u k t ht hstep q hq).trans
      (gradient_norm_le_sobolevNorm u k)
  let d := fun j x => coordinateDerivativeList [j] (fun y => (η y : ℂ)) x
  let F := fun j x => (η x : ℂ) * gradient q j x
  let H := fun j x => 2 * d j x * value q x
  let S := fun j x => F j x + H j x
  let U := fun j x => gradient u j x
  let a := fun i j x => ((D.density (x + t • EuclideanSpace.single k 1) *
      D.matrix (x + t • EuclideanSpace.single k 1) i j : ℝ) : ℂ)
  let b := fun i j x => differenceQuotient k t
      (fun y => ((D.density y * D.matrix y i j : ℝ) : ℂ)) x * (η x : ℂ)
  have hηb : ∀ x, ‖(η x : ℂ)‖ ≤ 1 := by
    intro x
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hη x).1]
    exact (hη x).2
  have hab : ∀ i j, ∀ᵐ x ∂μ, ‖a i j x‖ ≤ K := by
    intro i j
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hm := hshift x hx
    dsimp [a, K]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    apply mul_le_mul
    · rw [abs_of_nonneg (hcρ.le.trans (D.density_bounds _ hm).1)]
      exact (D.density_bounds _ hm).2.trans (le_abs_self _)
    · exact (D.matrix_entry_bound hκ.le _ hm i j).trans (le_abs_self _)
    · exact abs_nonneg _
    · exact abs_nonneg _
  have hbb : ∀ i j, ∀ᵐ x ∂μ, ‖b i j x‖ ≤ L := by
    intro i j
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    dsimp [b]
    rw [norm_mul]
    have hbound := FluxRaw.DifferenceTestAtoms.weighted_coefficient_difference_bound mid outer D hD hc k t ht hstep x hx i j
    exact (mul_le_mul hbound (hηb x) (norm_nonneg _) hL).trans_eq (mul_one _)
  have hac : ∀ i j, ContinuousOn (a i j) mid.carrier := by
    intro i j
    have hcont := Complex.continuous_ofReal.comp_continuousOn
      (D.density_smooth.mul (D.matrix_smooth i j)).continuousOn
    exact hcont.comp (by fun_prop) hshift
  have hbc : ∀ i j, ContinuousOn (b i j) mid.carrier := by
    intro i j
    have hcont := Complex.continuous_ofReal.comp_continuousOn
      (D.density_smooth.mul (D.matrix_smooth i j)).continuousOn
    have htcont := hcont.comp (by fun_prop) hshift
    have h0cont := hcont.mono hsub
    exact (continuousOn_const.mul (htcont.sub h0cont)).mul
      (Complex.continuous_ofReal.comp η.continuous).continuousOn
  have ha : ∀ i j, MemLp (a i j) ⊤ μ := fun i j => memLp_top_of_bound
    ((hac i j).aestronglyMeasurable Metric.isOpen_ball.measurableSet) K (hab i j)
  have hb : ∀ i j, MemLp (b i j) ⊤ μ := fun i j => memLp_top_of_bound
    ((hbc i j).aestronglyMeasurable Metric.isOpen_ball.measurableSet) L (hbb i j)
  have hdm : ∀ j, MemLp (d j) ⊤ μ := by
    intro j
    let ψ := TestFunction.postcompCLM Complex.ofRealCLM η
    let dψ : TestFunction mid.toOpens ℂ ⊤ := TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j 1) ψ
    have hp : MemLp (fun x => dψ x) ⊤ μ := dψ.memLp_top
    convert hp using 1
    ext x
    dsimp [dψ]
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le _ (by simp)]
    rfl
  have hF : ∀ j, MemLp (F j) 2 μ := fun j => η.memLp_top.ofReal.fun_mul (Lp.memLp _)
  have hH : ∀ j, MemLp (H j) 2 μ := fun j => ((hdm j).const_mul (2 : ℂ)).fun_mul (Lp.memLp _)
  have hS : ∀ j, MemLp (S j) 2 μ := fun j => (hF j).add (hH j)
  have hU : ∀ j, MemLp (U j) 2 μ := fun j => (Lp.memLp (gradient u j)).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hE : 0 ≤ E := Finset.sum_nonneg (fun j _ => integral_nonneg (fun x => sq_nonneg _))
  have hFn : ∀ j, ‖(hF j).toLp (F j)‖ ≤ Real.sqrt E := by
    intro j
    have hs : ‖(hF j).toLp (F j)‖ ^ 2 ≤ E := by
      rw [l2_sq_integral]
      exact Finset.single_le_sum (f := fun i : Fin n => ∫ x in mid.carrier, ‖F i x‖ ^ 2)
        (fun i _ => integral_nonneg (fun x => sq_nonneg _)) (Finset.mem_univ j)
    nlinarith [Real.sq_sqrt hE, Real.sqrt_nonneg E, norm_nonneg ((hF j).toLp (F j))]
  have hHn : ∀ j, ‖(hH j).toLp (H j)‖ ≤ 2 * G * N := by
    intro j
    have hh := l2_multiplier_bound (fun x => 2 * d j x) (fun x => value q x)
      (Lp.memLp _) ((hdm j).const_mul (2 : ℂ)) (2 * G) (by positivity) (by
        filter_upwards with x
        rw [norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
        exact mul_le_mul_of_nonneg_left (hd j x) (by norm_num))
    rw [norm_toLp_self] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hqN (by positivity))
  have hSn : ∀ j, ‖(hS j).toLp (S j)‖ ≤ Real.sqrt E + 2 * G * N := by
    intro j
    have he : (hS j).toLp (S j) = (hF j).toLp (F j) + (hH j).toLp (H j) := by
      apply Lp.ext
      filter_upwards [(hS j).coeFn_toLp, (hF j).coeFn_toLp, (hH j).coeFn_toLp,
        Lp.coeFn_add ((hF j).toLp (F j)) ((hH j).toLp (H j))] with x hs hf hh he
      simpa only [Pi.add_apply, S, hs, hf, hh] using he.symm
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (hFn j) (hHn j))
  have hUn : ∀ j, ‖(hU j).toLp (U j)‖ ≤ N := by
    intro j
    have hh : ‖(hU j).toLp (U j)‖ ^ 2 ≤ ‖gradient u j‖ ^ 2 := by
      rw [l2_sq_integral, KPContLocalEnergy.SobolevEnergyEstimates.lp_norm_sq_eq_integral]
      exact setIntegral_mono_set (by simpa [U, IntegrableOn] using (Lp.memLp (gradient u j)).integrable_norm_rpow (by norm_num) (by norm_num))
        (by filter_upwards with x; exact sq_nonneg _) (Filter.Eventually.of_forall hsub)
    have hn : ‖(hU j).toLp (U j)‖ ≤ ‖gradient u j‖ := by nlinarith [norm_nonneg (gradient u j), norm_nonneg ((hU j).toLp (U j))]
    exact (hn.trans (gradient_norm_le_sobolevNorm u j)).trans (by dsimp [N]; linarith [norm_nonneg h])
  have hco : ∀ᵐ x ∂μ, cρ * κ * (∑ j, ‖F j x‖ ^ 2) ≤
      (∑ i, ∑ j, a i j x * F j x * star (F i x)).re := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hp := D.complex_ellipticity _ (hshift x hx) (fun j => F j x)
    have hρ := D.density_bounds _ (hshift x hx)
    have hn : 0 ≤ ∑ j, ‖F j x‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have he : (∑ i, ∑ j, a i j x * F j x * star (F i x)) =
      (D.density (x + t • EuclideanSpace.single k 1) : ℂ) *
        (∑ i, ∑ j, (D.matrix (x + t • EuclideanSpace.single k 1) i j : ℂ) * F j x * star (F i x)) := by
      simp only [a, Complex.ofReal_mul, Finset.mul_sum, mul_assoc]
    rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    calc
      _ ≤ D.density (x + t • EuclideanSpace.single k 1) * (κ * ∑ j, ‖F j x‖^2) := by
        nlinarith [mul_le_mul_of_nonneg_right hρ.1 (mul_nonneg hκ.le hn)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (hcρ.le.trans hρ.1)
  have hib := integrated_flux_bound n a b F H S U ha hb hF hH hS hU K L
    (Real.sqrt E) (2 * G * N) N (cρ * κ) (by dsimp [K]; positivity) hL
    (Real.sqrt_nonneg _) (by positivity) hN hab hbb hFn hHn hSn hUn hco
  have hiEq : (∫ x, ∑ i, ∑ j, (a i j x * F j x * star (F i x) +
        a i j x * F j x * star (H i x) + b i j x * U j x * star (S i x)) ∂μ) =
      z * (∫ x in outer.carrier, (D.density x : ℂ) * value u x * star (value w x)) +
        (∫ x in outer.carrier, (D.density x : ℂ) * h x * star (value w x)) := by
    rw [← hflux]
    apply integral_congr_ae
    have hqgall := (Filter.eventually_all).2 hqg
    filter_upwards [hqgall, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hm
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [FluxRaw.cutoffGradient, Set.indicator_of_mem hm]
    rw [← hx j]
    dsimp [a, b, F, H, S, U, d]
    simp only [map_add, map_mul, map_pow, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [hiEq] at hib
  have hlower := difference_lower_order_bound mid outer hsub η q hη G M hG.le hM hd
    k t ht D hcρ z hz u h hqU w hw
  have hreal := (Complex.re_le_norm _).trans hlower
  have henergy : (∑ j : Fin n, ∫ x in mid.carrier,
      ‖(η x : ℂ) * differenceQuotient k t (zeroExtension (gradient u j)) x‖ ^ 2) = E := by
    apply Finset.sum_congr rfl
    intro j _
    apply integral_congr_ae
    filter_upwards [hqg j] with x hx
    rw [hx]
  rw [henergy]
  dsimp only [E, F] at hib
  dsimp only at hlower hreal
  have heq : A * N^2 + B * N * Real.sqrt E =
      (2 * G * |Cρ| * (M + 1)) * N^2 + |Cρ| * (M + 1) * N * Real.sqrt E +
        (n : ℝ)^2 * (K * Real.sqrt E * (2 * G * N) + L * N * (Real.sqrt E + 2 * G * N)) := by
    dsimp [A, B]; ring
  change cρ * κ * E ≤ A * N^2 + B * N * Real.sqrt E
  rw [heq]
  exact hib.trans (add_le_add hreal le_rfl)

end DedekindZetaZeroFree.WeakH2.CoerciveDifference

end

end
