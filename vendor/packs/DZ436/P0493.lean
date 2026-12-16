-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0499
public import DZ436.P0492
public import DZ436.P0489
public import DZ436.P0479

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Analysis.EllipticEquations.Regularity.DifferentiatedWeakEquations
section







noncomputable section

namespace DedekindZetaZeroFree.KPContLocalRegularity.SobolevIteration

open MeasureTheory KPContLocalNorm
namespace Raw
open KPContLocalEnergy.SobolevEnergyEstimates.Raw

def SmoothNearClosedBall {n : ℕ} {outer : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : Coefficients outer cρ Cρ κ Λ) : Prop :=
  ∃ U : Set (Space n), IsOpen U ∧
    Metric.closedBall outer.center outer.radius ⊆ U ∧
    ContDiffOn ℝ (⊤ : ℕ∞) D.density U ∧
    ∀ i j : Fin n, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => D.matrix x i j) U

def BoundedCoefficientDerivatives {n : ℕ} {outer : LocalBall n}
    {cρ Cρ κ Λ : ℝ} (D : Coefficients outer cρ Cρ κ Λ)
    (k : ℕ) (L : ℝ) : Prop :=
  ∀ α : MultiIndex n k, ∀ x ∈ outer.carrier,
    ‖coordinateDerivative α (fun y => (D.density y : ℂ)) x‖ ≤ L ∧
    ∀ i j : Fin n,
      ‖coordinateDerivative α
        (fun y => ((D.density y * D.matrix y i j : ℝ) : ℂ)) x‖ ≤ L

def functionSobolevNorm {n : ℕ} (B : LocalBall n) (r : ℕ)
    (h : Space n → ℂ) : ℝ :=
  Real.sqrt (∑ α : MultiIndex n r, (functionL2Norm B (coordinateDerivative α h)) ^ 2)

def WeakIntegerEstimate {n : ℕ} (inner outer : LocalBall n)
    {cρ Cρ κ Λ : ℝ} (D : Coefficients outer cρ Cρ κ Λ)
    (r : ℕ) (M C : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ M →
    ∀ (u : IntegerSobolev outer 1) (h : IntegerSobolev outer r),
      WeakEquation D z u (value h) →
      ∃ v : IntegerSobolev inner (r + 2),
        Represents v (fun x => value u x) ∧
        v.sobolevNorm ≤ C * (‖value u‖ + h.sobolevNorm)

def SmoothSourceIntegerEstimate {n : ℕ} (inner outer : LocalBall n)
    {cρ Cρ κ Λ : ℝ} (D : Coefficients outer cρ Cρ κ Λ)
    (r : ℕ) (M C : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ M →
    ∀ (u : IntegerSobolev outer 1) (h : Space n → ℂ)
      (U : Set (Space n)), IsOpen U →
      Metric.closedBall outer.center outer.radius ⊆ U →
      ContDiffOn ℝ (⊤ : ℕ∞) h U →
      ∀ hL2 : MemLp h 2 (volume.restrict outer.carrier),
        WeakEquation D z u (hL2.toLp h) →
        ∃ v : IntegerSobolev inner (r + 2),
          Represents v (fun x => value u x) ∧
          v.sobolevNorm ≤ C * (‖value u‖ + functionSobolevNorm outer r h)

def SmoothIntegerEstimate {n : ℕ} (inner outer : LocalBall n)
    {cρ Cρ κ Λ : ℝ} (D : Coefficients outer cρ Cρ κ Λ)
    (r : ℕ) (M C : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ M →
    ∀ (u h : Space n → ℂ) (U : Set (Space n)), IsOpen U →
      Metric.closedBall outer.center outer.radius ⊆ U →
      ContDiffOn ℝ (⊤ : ℕ∞) u U → ContDiffOn ℝ (⊤ : ℕ∞) h U →
      (∀ᵐ x ∂volume.restrict outer.carrier,
        divergenceOperator D u x - z * u x = h x) →
      ∃ v : IntegerSobolev inner (r + 2),
        RepresentsClassicalDerivatives v u ∧
        v.sobolevNorm ≤ C * (functionL2Norm outer u + functionSobolevNorm outer r h)
end Raw

def restrictCoefficients {n : ℕ} {inner outer : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (hsub : inner.carrier ⊆ outer.carrier)
    (D : KPContLocalEnergy.SobolevEnergyEstimates.Raw.Coefficients outer cρ Cρ κ Λ) :
    KPContLocalEnergy.SobolevEnergyEstimates.Raw.Coefficients inner cρ Cρ κ Λ where
  density := D.density
  matrix := D.matrix
  density_smooth := D.density_smooth.mono hsub
  matrix_smooth i j := (D.matrix_smooth i j).mono hsub
  density_bounds x hx := D.density_bounds x (hsub hx)
  symmetric x hx := D.symmetric x (hsub hx)
  ellipticity x hx := D.ellipticity x (hsub hx)
  upper_bound x hx := D.upper_bound x (hsub hx)

open KPContLocalEnergy
open KPContLocalEnergy.SobolevEnergyEstimates.Raw hiding gradient value

theorem restrict_weak_equation {n : ℕ} {inner outer : LocalBall n}
    {cρ Cρ κ Λ : ℝ} (hsub : inner.carrier ⊆ outer.carrier)
    (D : KPContLocalEnergy.SobolevEnergyEstimates.Raw.Coefficients outer cρ Cρ κ Λ)
    (z : ℂ) (u : IntegerSobolev outer 1) (h : BallL2 outer)
    (heq : KPContLocalEnergy.SobolevEnergyEstimates.Raw.WeakEquation D z u h) :
    ∃ (v : IntegerSobolev inner 1) (g : BallL2 inner),
      (∀ α : MultiIndex n 1, ∀ᵐ x ∂volume.restrict inner.carrier,
        v.derivatives α x = u.derivatives α x) ∧
      (∀ᵐ x ∂volume.restrict inner.carrier, g x = h x) ∧
      v.sobolevNorm ≤ u.sobolevNorm ∧ ‖g‖ ≤ ‖h‖ ∧
      KPContLocalEnergy.SobolevEnergyEstimates.Raw.WeakEquation (restrictCoefficients hsub D) z v g := by
  refine ⟨restrictSobolev hsub u, restrictBallL2 hsub h,
    (fun α => restrictBallL2_ae hsub _), restrictBallL2_ae hsub h,
    sobolevNorm_restrictSobolev_le hsub u, norm_restrictBallL2_le hsub h, ?_⟩
  intro φ
  let ψ : TestFunction outer.toOpens ℂ ⊤ :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hsub⟩
  have heqOuter := heq ψ
  have hgrad : ∀ᵐ x ∂volume.restrict inner.carrier,
      ∀ j, gradient (restrictSobolev hsub u) j x = gradient u j x := by
    apply ae_all_iff.mpr
    intro j
    exact restrictBallL2_ae hsub _
  have hv := restrictSobolev_represents hsub u
  have hh := restrictBallL2_ae hsub h
  change (∫ x in inner.carrier, (D.density x : ℂ) *
      ∑ i, ∑ j, (D.matrix x i j : ℂ) * gradient (restrictSobolev hsub u) j x *
        star (coordinateDerivativeList [i] (fun y => φ y) x)) -
      z * (∫ x in inner.carrier, (D.density x : ℂ) * value (restrictSobolev hsub u) x * star (φ x)) =
        ∫ x in inner.carrier, (D.density x : ℂ) * restrictBallL2 hsub h x * star (φ x)
  have hi : (∫ x in inner.carrier, (D.density x : ℂ) *
      ∑ i, ∑ j, (D.matrix x i j : ℂ) * gradient (restrictSobolev hsub u) j x *
        star (coordinateDerivativeList [i] (fun y => φ y) x)) =
      ∫ x in outer.carrier, (D.density x : ℂ) *
      ∑ i, ∑ j, (D.matrix x i j : ℂ) * gradient u j x *
        star (coordinateDerivativeList [i] (fun y => φ y) x) := by
    trans ∫ x in inner.carrier, (D.density x : ℂ) *
      ∑ i, ∑ j, (D.matrix x i j : ℂ) * gradient u j x *
        star (coordinateDerivativeList [i] (fun y => φ y) x)
    · apply integral_congr_ae
      filter_upwards [hgrad] with x hx
      simp only [hx]
    · symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Metric.isOpen_ball.measurableSet hsub
      intro x hx
      have hz : ∀ i, coordinateDerivativeList [i] (fun y => φ y) x = 0 := by
        intro i
        apply image_eq_zero_of_notMem_tsupport
        intro hm
        exact hx.2 (φ.tsupport_subset (coordinateDerivativeList_tsupport_subset [i] _ hm))
      simp [hz]
  have h0 (f : BallL2 outer) :
      (∫ x in inner.carrier, (D.density x : ℂ) * restrictBallL2 hsub f x * star (φ x)) =
      ∫ x in outer.carrier, (D.density x : ℂ) * f x * star (φ x) := by
    trans ∫ x in inner.carrier, (D.density x : ℂ) * f x * star (φ x)
    · apply integral_congr_ae
      filter_upwards [restrictBallL2_ae hsub f] with x hx
      rw [hx]
    · symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Metric.isOpen_ball.measurableSet hsub
      intro x hx
      have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx.2 (φ.tsupport_subset hm))
      simp [hz]
  rw [hi, h0 h]
  change (∫ x in outer.carrier, _) - z * (∫ x in inner.carrier,
    (D.density x : ℂ) * restrictBallL2 hsub (value u) x * star (φ x)) = _
  rw [h0 (value u)]
  exact heqOuter

abbrev Counts (n : ℕ) := Fin n → ℕ

def counts {n k : ℕ} (α : MultiIndex n k) : Counts n := fun i => (α.val i).val

def indexOfCounts {n k : ℕ} (γ : Counts n) (hγ : (∑ i, γ i) ≤ k) : MultiIndex n k :=
  ⟨fun i => ⟨γ i, by
      have hi : γ i ≤ ∑ j, γ j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (γ j)) (Finset.mem_univ i)
      omega⟩, hγ⟩

def jet {n k : ℕ} {B : LocalBall n} (u : IntegerSobolev B k)
    (γ : Counts n) : BallL2 B :=
  if hγ : (∑ i, γ i) ≤ k then u.derivatives (indexOfCounts γ hγ) else 0

def coefficientJet {n : ℕ} (γ : Counts n) (f : Space n → ℂ) : Space n → ℂ :=
  coordinateDerivativeList ((List.finRange n).flatMap (fun i => List.replicate (γ i) i)) f

def unitCount {n : ℕ} (i : Fin n) : Counts n := fun j => if j = i then 1 else 0

def multiChoose {n k : ℕ} (α β : MultiIndex n k) : ℕ :=
  ∏ i, Nat.choose (counts α i) (counts β i)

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

open KPContLocalEnergy.SobolevEnergyEstimates.Raw

 theorem list_smooth {n : ℕ} (l : List (Fin n)) {f : Space n → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivativeList l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private theorem list_perm {n : ℕ} {l k : List (Fin n)} (hp : l.Perm k)
    {f : Space n → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    coordinateDerivativeList l f = coordinateDerivativeList k f := by
  induction hp with
  | nil => rfl
  | cons i hp ih => simp only [coordinateDerivativeList, ih]
  | swap i j l =>
    have hs := list_smooth l hf
    funext x
    simp only [coordinateDerivativeList]
    have hd : Differentiable ℝ (fderiv ℝ (coordinateDerivativeList l f)) :=
      (hs.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable (by norm_num)
    simpa [fderiv_clm_apply (hd x) (differentiableAt_const _)] using
      (hs.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp)).eq
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  | trans hp hq ih ij => exact ih.trans ij

private theorem list_append {n : ℕ} (l k : List (Fin n)) (f : Space n → ℂ) :
    coordinateDerivativeList (l ++ k) f =
      coordinateDerivativeList l (coordinateDerivativeList k f) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append, coordinateDerivativeList, ih]

private theorem directions_count {n k : ℕ} (α : MultiIndex n k) (i : Fin n) :
    α.directions.count i = counts α i := by
  rw [MultiIndex.directions, List.count_flatMap,
    ← List.sum_toFinset _ (List.nodup_finRange n)]
  simp [Function.comp_def, List.count_replicate, counts]

private theorem counts_index {n k : ℕ} (γ : Counts n) (hγ : (∑ i, γ i) ≤ k) :
    counts (indexOfCounts γ hγ) = γ := rfl

private theorem degree_index {n k : ℕ} (γ : Counts n) (hγ : (∑ i, γ i) ≤ k) :
    (indexOfCounts γ hγ).degree = ∑ i, γ i := rfl

private theorem coordinate_add {n a b k : ℕ} (α : MultiIndex n a) (β : MultiIndex n b)
    (hab : (∑ i, (counts α + counts β) i) ≤ k) {f : Space n → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    coordinateDerivative α (coordinateDerivative β f) =
      coordinateDerivative (indexOfCounts (counts α + counts β) hab) f := by
  rw [coordinateDerivative, coordinateDerivative, ← list_append]
  apply list_perm _ hf
  apply List.perm_iff_count.mpr
  intro i
  simp only [List.count_append, directions_count, counts_index, Pi.add_apply]

 def derivativeTest {n k : ℕ} {B : LocalBall n} (α : MultiIndex n k)
    (φ : TestFunction B.toOpens ℂ ⊤) : TestFunction B.toOpens ℂ ⊤ :=
  ⟨coordinateDerivative α (fun y => φ y), list_smooth _ φ.contDiff,
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
      (KPContLocalEnergy.coordinateDerivativeList_tsupport_subset _ _),
    (KPContLocalEnergy.coordinateDerivativeList_tsupport_subset _ _).trans φ.tsupport_subset⟩

 theorem jet_weak_derivative {n k a b : ℕ} {B : LocalBall n}
    (u : IntegerSobolev B k) (α : MultiIndex n a) (β : MultiIndex n b)
    (ha : (∑ i, counts α i) ≤ k)
    (hab : (∑ i, (counts α + counts β) i) ≤ k) :
    IsWeakDerivative B β (jet u (counts α)) (jet u (counts α + counts β)) := by
  intro φ
  let A := indexOfCounts (counts α) ha
  let AB := indexOfCounts (counts α + counts β) hab
  have h₁ := u.weak_derivatives A (derivativeTest β φ)
  have h₂ := u.weak_derivatives AB φ
  have hcomp : coordinateDerivative A (coordinateDerivative β (fun y => φ y)) =
      coordinateDerivative AB (fun y => φ y) := by
    exact coordinate_add A β hab φ.contDiff
  change (∫ x in B.carrier, u.derivatives (KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex n k) x *
    coordinateDerivative A (coordinateDerivative β (fun y => φ y)) x) =
    (-1 : ℂ) ^ A.degree *
      (∫ x in B.carrier, u.derivatives A x * coordinateDerivative β (fun y => φ y) x) at h₁
  rw [hcomp] at h₁
  change (∫ x in B.carrier, u.derivatives (KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex n k) x *
    coordinateDerivative AB (fun y => φ y) x) =
    (-1 : ℂ) ^ AB.degree * (∫ x in B.carrier, u.derivatives AB x * φ x) at h₂
  rw [h₂] at h₁
  have hdeg : AB.degree = A.degree + β.degree := by
    change (∑ i, (counts α + counts β) i) = (∑ i, counts α i) + (∑ i, counts β i)
    exact Finset.sum_add_distrib
  rw [hdeg, pow_add] at h₁
  have hne : (-1 : ℂ) ^ A.degree ≠ 0 := pow_ne_zero _ (by norm_num)
  change (∫ x in B.carrier, jet u (counts α) x * coordinateDerivative β (fun y => φ y) x) =
    (-1 : ℂ) ^ β.degree * (∫ x in B.carrier, jet u (counts α + counts β) x * φ x)
  simp only [jet, dif_pos ha, dif_pos hab]
  apply (mul_left_cancel₀ hne)
  simpa only [mul_assoc] using h₁.symm

theorem shifted_jet_sobolev {n r : ℕ} {B : LocalBall n}
    (u : IntegerSobolev B (r + 1)) (α : MultiIndex n r) :
    ∃ w : IntegerSobolev B 1, ∀ δ : MultiIndex n 1,
      w.derivatives δ = jet u (counts α + counts δ) := by
  have hab (δ : MultiIndex n 1) : (∑ i, (counts α + counts δ) i) ≤ r + 1 := by
    simpa only [Pi.add_apply, Finset.sum_add_distrib, counts] using
      Nat.add_le_add α.property δ.property
  have ha : (∑ i, counts α i) ≤ r + 1 := α.property.trans (Nat.le_succ r)
  have hz : counts (KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex n 1) = 0 := rfl
  refine ⟨⟨fun δ => jet u (counts α + counts δ), ?_⟩, fun _ => rfl⟩
  intro δ
  change IsWeakDerivative B δ (jet u (counts α + counts (KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex n 1))) _
  rw [hz, add_zero]
  exact jet_weak_derivative u α δ ha (hab δ)

private theorem l2_test_unique {n : ℕ} {B : LocalBall n} (v w : BallL2 B)
    (heq : ∀ φ : TestFunction B.toOpens ℂ ⊤,
      (∫ x in B.carrier, v x * φ x) = ∫ x in B.carrier, w x * φ x) : v = w := by
  have hl := ((Lp.memLp v).sub (Lp.memLp w)).locallyIntegrable (by norm_num)
  have h := Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (μ := volume.restrict B.carrier) (f := fun x => v x - w x)
    (hl.locallyIntegrableOn B.carrier)
  have ht : ∀ g : Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      tsupport g ⊆ B.carrier → (∫ x in B.carrier, g x • (v x - w x)) = 0 := by
    intro g hg hgc hgs
    have hcast : ContDiff ℝ (⊤ : ℕ∞) (fun x => (g x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hg
    have hsupp : tsupport (fun x => (g x : ℂ)) = tsupport g := by
      unfold tsupport
      congr 1
      ext x
      simp
    let φ : TestFunction B.toOpens ℂ ⊤ :=
      ⟨fun x => (g x : ℂ), hcast, by change IsCompact _; rw [hsupp]; exact hgc,
        fun x hx => hgs (hsupp ▸ hx)⟩
    have hv : Integrable (fun x => v x * φ x) (volume.restrict B.carrier) :=
      (Lp.memLp v).integrable_mul (φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport |>.restrict _)
    have hw : Integrable (fun x => w x * φ x) (volume.restrict B.carrier) :=
      (Lp.memLp w).integrable_mul (φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport |>.restrict _)
    change (∫ x in B.carrier, g x • (v x - w x)) = 0
    simp only [Complex.real_smul]
    have he : (fun x => (g x : ℂ) * (v x - w x)) =
        (fun x => v x * φ x - w x * φ x) := by
      funext x
      change (g x : ℂ) * (v x - w x) = v x * (g x : ℂ) - w x * (g x : ℂ)
      ring
    rw [he, integral_sub hv hw, sub_eq_zero]
    exact heq φ
  apply Lp.ext
  filter_upwards [h ht, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hxB
  exact sub_eq_zero.mp (hx hxB)

theorem jet_unique_of_represents {n k l a : ℕ} {B : LocalBall n}
    (u : IntegerSobolev B k) (v : IntegerSobolev B l)
    (huv : KPContLocalEnergy.SobolevEnergyEstimates.Raw.Represents u (fun x => KPContLocalEnergy.SobolevEnergyEstimates.Raw.value v x)) (α : MultiIndex n a)
    (hk : (∑ i, counts α i) ≤ k) (hl : (∑ i, counts α i) ≤ l) :
    jet u (counts α) = jet v (counts α) := by
  apply l2_test_unique
  intro φ
  have h₁ := u.weak_derivatives (indexOfCounts (counts α) hk) φ
  have h₂ := v.weak_derivatives (indexOfCounts (counts α) hl) φ
  have hd : coordinateDerivative (indexOfCounts (counts α) hk) (fun y => φ y) =
      coordinateDerivative (indexOfCounts (counts α) hl) (fun y => φ y) := rfl
  change (∫ x in B.carrier, KPContLocalEnergy.SobolevEnergyEstimates.Raw.value u x * coordinateDerivative _ (fun y => φ y) x) =
    (-1 : ℂ) ^ _ * (∫ x in B.carrier, u.derivatives _ x * φ x) at h₁
  change (∫ x in B.carrier, KPContLocalEnergy.SobolevEnergyEstimates.Raw.value v x * coordinateDerivative _ (fun y => φ y) x) =
    (-1 : ℂ) ^ _ * (∫ x in B.carrier, v.derivatives _ x * φ x) at h₂
  have hi : (∫ x in B.carrier, KPContLocalEnergy.SobolevEnergyEstimates.Raw.value u x * coordinateDerivative (indexOfCounts (counts α) hk) (fun y => φ y) x) =
      ∫ x in B.carrier, KPContLocalEnergy.SobolevEnergyEstimates.Raw.value v x * coordinateDerivative (indexOfCounts (counts α) hl) (fun y => φ y) x := by
    rw [hd]
    apply integral_congr_ae
    filter_upwards [huv] with x hx
    rw [hx]
  rw [h₁, h₂, degree_index, degree_index] at hi
  simp only [jet, dif_pos hk, dif_pos hl]
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hi

private theorem counts_zero {n k : ℕ} :
    counts (KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex n k) = 0 := rfl

private theorem counts_injective {n k : ℕ} :
    Function.Injective (counts (n := n) (k := k)) := by
  intro α β h
  apply Subtype.ext
  funext i
  apply Fin.ext
  exact congrFun h i

private theorem below_zero {n r : ℕ} :
    Finset.univ.filter (fun β : MultiIndex n r => ∀ i, counts β i ≤ 0) =
      {KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex n r} := by
  classical
  ext β
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    apply counts_injective
    funext i
    exact Nat.eq_zero_of_le_zero (h i)
  · rintro rfl
    simp [counts_zero]

private theorem coefficientJet_zero {n : ℕ} (f : Space n → ℂ) :
    coefficientJet (0 : Counts n) f = f := by
  have hl : (List.finRange n).flatMap (fun _ => ([] : List (Fin n))) = [] := by
    simp
  simp [coefficientJet, hl, coordinateDerivativeList]

private theorem jet_index {n k : ℕ} {B : LocalBall n}
    (u : IntegerSobolev B k) (α : MultiIndex n k) :
    jet u (counts α) = u.derivatives α := by
  have hi : indexOfCounts (counts α) α.property = α := by
    apply counts_injective
    rfl
  have ha : (∑ i, counts α i) ≤ k := α.property
  rw [jet, dif_pos ha, hi]

private theorem jet_zero {n k : ℕ} {B : LocalBall n} (u : IntegerSobolev B k) :
    jet u (0 : Counts n) = KPContLocalEnergy.SobolevEnergyEstimates.Raw.value u := by
  rw [← counts_zero]
  exact jet_index u _

private theorem zero_degree {n r : ℕ} :
    (KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex n r).degree = 0 := by
  simp [MultiIndex.degree, KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex]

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

theorem differentiated_weak_equation_zero {n r : ℕ} {B : LocalBall n}
    {cρ Cρ κ Λ : ℝ}
    (D : KPContLocalEnergy.SobolevEnergyEstimates.Raw.Coefficients B cρ Cρ κ Λ)
    (hcρ : 0 < cρ) (z : ℂ)
    (u₁ : IntegerSobolev B 1) (u : IntegerSobolev B (r + 1))
    (h : IntegerSobolev B r)
    (hu : KPContLocalEnergy.SobolevEnergyEstimates.Raw.Represents u
      (fun x => KPContLocalEnergy.SobolevEnergyEstimates.Raw.value u₁ x))
    (heq : KPContLocalEnergy.SobolevEnergyEstimates.Raw.WeakEquation D z u₁
      (KPContLocalEnergy.SobolevEnergyEstimates.Raw.value h))
    (hg : MemLp (commutatorSource D z u h (KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex n r))
      2 (volume.restrict B.carrier)) :
    ∃ w : IntegerSobolev B 1,
      (∀ δ : MultiIndex n 1, ∀ᵐ x ∂volume.restrict B.carrier,
        w.derivatives δ x = jet u (counts (KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex n r) + counts δ) x) ∧
      KPContLocalEnergy.SobolevEnergyEstimates.Raw.WeakEquation D z w
        (hg.toLp (commutatorSource D z u h (KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex n r))) := by
  have hj (δ : MultiIndex n 1) : u₁.derivatives δ = jet u (counts δ) := by
    rw [← jet_index u₁ δ]
    exact (jet_unique_of_represents u u₁ hu δ
      (δ.property.trans (by omega)) δ.property).symm
  refine ⟨u₁, ?_, ?_⟩
  · intro δ
    rw [counts_zero, zero_add, ← hj δ]
    exact Filter.Eventually.of_forall (fun _ => rfl)
  · intro φ
    have hi : (∫ x in B.carrier, (D.density x : ℂ) *
        hg.toLp (commutatorSource D z u h (KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex n r)) x * star (φ x)) =
        ∫ x in B.carrier, (D.density x : ℂ) * KPContLocalEnergy.SobolevEnergyEstimates.Raw.value h x * star (φ x) := by
      apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hxB
      rw [hx, commutatorSource_zero D hcρ z u h x hxB]
    rw [hi]
    exact heq φ

private theorem counts_first {n : ℕ} (i : Fin n) :
    counts (KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex i) = unitCount i := by
  classical
  funext j
  by_cases hji : j = i <;> simp [counts, KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex, unitCount, hji]

theorem differentiated_weak_equation_of_jet_pairing {n r : ℕ} {B : LocalBall n}
    {cρ Cρ κ Λ : ℝ}
    (D : KPContLocalEnergy.SobolevEnergyEstimates.Raw.Coefficients B cρ Cρ κ Λ) (z : ℂ)
    (u : IntegerSobolev B (r + 1)) (h : IntegerSobolev B r)
    (α : MultiIndex n r)
    (hg : MemLp (commutatorSource D z u h α) 2 (volume.restrict B.carrier))
    (hpair : ∀ φ : TestFunction B.toOpens ℂ ⊤,
      (∫ x in B.carrier, (D.density x : ℂ) *
        ∑ i, ∑ j, (D.matrix x i j : ℂ) * jet u (counts α + unitCount j) x *
          star (coordinateDerivativeList [i] (fun y => φ y) x)) -
        z * (∫ x in B.carrier, (D.density x : ℂ) * jet u (counts α) x * star (φ x)) =
      ∫ x in B.carrier, (D.density x : ℂ) * commutatorSource D z u h α x * star (φ x)) :
    ∃ w : IntegerSobolev B 1,
      (∀ δ : MultiIndex n 1, ∀ᵐ x ∂volume.restrict B.carrier,
        w.derivatives δ x = jet u (counts α + counts δ) x) ∧
      KPContLocalEnergy.SobolevEnergyEstimates.Raw.WeakEquation D z w
        (hg.toLp (commutatorSource D z u h α)) := by
  obtain ⟨w, hw⟩ := shifted_jet_sobolev u α
  refine ⟨w, fun δ => Filter.Eventually.of_forall (fun x => congrArg (fun f : BallL2 B => f x) (hw δ)), ?_⟩
  intro φ
  have hgrad (j : Fin n) : KPContLocalEnergy.SobolevEnergyEstimates.Raw.gradient w j =
      jet u (counts α + unitCount j) := by
    simpa only [KPContLocalEnergy.SobolevEnergyEstimates.Raw.gradient, counts_first] using
      hw (KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex j)
  have hvalue : KPContLocalEnergy.SobolevEnergyEstimates.Raw.value w = jet u (counts α) := by
    simpa only [KPContLocalEnergy.SobolevEnergyEstimates.Raw.value, counts_zero, add_zero] using
      hw (KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex n 1)
  change (∫ x in B.carrier, (D.density x : ℂ) *
      ∑ i, ∑ j, (D.matrix x i j : ℂ) * KPContLocalEnergy.SobolevEnergyEstimates.Raw.gradient w j x *
        star (coordinateDerivativeList [i] (fun y => φ y) x)) -
      z * (∫ x in B.carrier, (D.density x : ℂ) * KPContLocalEnergy.SobolevEnergyEstimates.Raw.value w x * star (φ x)) = _
  simp only [hgrad, hvalue]
  rw [hpair φ]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

theorem differentiated_weak_equation {n r : ℕ} {B : LocalBall n}
    {cρ Cρ κ Λ : ℝ}
    (D : KPContLocalEnergy.SobolevEnergyEstimates.Raw.Coefficients B cρ Cρ κ Λ)
    (hcρ : 0 < cρ) (z : ℂ)
    (u₁ : IntegerSobolev B 1) (u : IntegerSobolev B (r + 1))
    (h : IntegerSobolev B r)
    (hu : KPContLocalEnergy.SobolevEnergyEstimates.Raw.Represents u
      (fun x => KPContLocalEnergy.SobolevEnergyEstimates.Raw.value u₁ x))
    (heq : KPContLocalEnergy.SobolevEnergyEstimates.Raw.WeakEquation D z u₁
      (KPContLocalEnergy.SobolevEnergyEstimates.Raw.value h))
    (α : MultiIndex n r)
    (hg : MemLp (commutatorSource D z u h α) 2 (volume.restrict B.carrier)) :
    ∃ w : IntegerSobolev B 1,
      (∀ δ : MultiIndex n 1, ∀ᵐ x ∂volume.restrict B.carrier,
        w.derivatives δ x = jet u (counts α + counts δ) x) ∧
      KPContLocalEnergy.SobolevEnergyEstimates.Raw.WeakEquation D z w
        (hg.toLp (commutatorSource D z u h α)) := by
  apply differentiated_weak_equation_of_jet_pairing D z u h α hg
  intro φ
  exact DedekindZetaZeroFree.WeakJets.Raw.differentiated_pairing
    (DedekindZetaZeroFree.WeakJets.Raw.weak_product_rule B)
    (DedekindZetaZeroFree.WeakJets.Raw.weak_product_rule B)
    D hcρ z u₁ u h hu heq α φ

end DedekindZetaZeroFree.KPContLocalRegularity.SobolevIteration

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Sobolev.Mollification.WeakDerivativeCommutation
section






noncomputable section

namespace DedekindZetaZeroFree.KPCompactInteriorH1

open MeasureTheory Function
open scoped ContDiff Convolution Pointwise

theorem allTests_weak_derivative_mollification
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (C : Set (E n)) (hC : IsCompact C)
    (F : E n → V r) (G : Fin n → E n → V r)
    (hF : MemLp F 2 volume) (hG : ∀ j, MemLp (G j) 2 volume)
    (hF_zero : ∀ x, x ∉ C → F x = 0)
    (hG_zero : ∀ j x, x ∉ C → G j x = 0)
    (hweak : ∀ (j : Fin n) (ψ : E n → ℂ), ContDiff ℝ ∞ ψ →
      ∀ a : Fin r,
        (∫ x, (F x) a * coordinatePartial j ψ x ∂volume) =
          -(∫ x, (G j x) a * ψ x ∂volume))
    (φ : ContDiffBump (0 : E n)) :
    let ρ := φ.normed volume
    let u := convolution ρ F (ContinuousLinearMap.lsmul ℝ ℝ) volume
    ContDiff ℝ ∞ u ∧
      HasCompactSupport u ∧
      tsupport u ⊆ Metric.cthickening φ.rOut C ∧
      ∀ (x : E n) (j : Fin n),
        fderiv ℝ u x (coordinateDirection j) =
          convolution ρ (G j) (ContinuousLinearMap.lsmul ℝ ℝ) volume x := by
  have hρ_cd : ContDiff ℝ ∞ (φ.normed volume) := φ.contDiff_normed
  have hρ_cs : HasCompactSupport (φ.normed volume) := φ.hasCompactSupport_normed
  have hρ_cont : Continuous (φ.normed volume) := hρ_cd.continuous
  have hF_li : LocallyIntegrable F volume := hF.locallyIntegrable (by norm_num)
  have hF_supp : support F ⊆ C := fun x hx => by_contra fun h => hx (hF_zero x h)
  have hF_cs : HasCompactSupport F :=
    hC.of_isClosed_subset isClosed_closure (closure_minimal hF_supp hC.isClosed)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hρ_cs.contDiff_convolution_left _ (hρ_cd.of_le (by simp)) hF_li
  · exact hρ_cs.convolution _ hF_cs
  · apply closure_minimal _ Metric.isClosed_cthickening
    intro x hx
    have hs := support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hx
    rcases Set.mem_add.mp hs with ⟨a, ha, b, hb, rfl⟩
    have ha' : ‖a‖ ≤ φ.rOut := by
      rw [φ.support_normed_eq, Metric.mem_ball, dist_zero_right] at ha
      exact ha.le
    exact Metric.mem_cthickening_of_dist_le (a + b) b φ.rOut C (hF_supp hb)
      (by simpa [dist_eq_norm] using ha')
  · intro x j
    have hDρ_cont : Continuous (fderiv ℝ (φ.normed volume)) :=
      hρ_cd.continuous_fderiv (by simp)
    have hderiv : fderiv ℝ (convolution (φ.normed volume) F (ContinuousLinearMap.lsmul ℝ ℝ)
          volume) x =
        (fderiv ℝ (φ.normed volume) ⋆[ContinuousLinearMap.precompL (E n)
          (ContinuousLinearMap.lsmul ℝ ℝ), volume] F) x :=
      (hρ_cs.hasFDerivAt_convolution_left _ (hρ_cd.of_le (by simp)) hF_li x).fderiv
    rw [hderiv]
    have hi : Integrable (fun t => ContinuousLinearMap.precompL (E n)
        (ContinuousLinearMap.lsmul ℝ ℝ) (fderiv ℝ (φ.normed volume) t) (F (x - t))) volume :=
      (hρ_cs.fderiv ℝ).convolutionExists_left _ hDρ_cont hF_li x
    have key : ((fderiv ℝ (φ.normed volume) ⋆[ContinuousLinearMap.precompL (E n)
          (ContinuousLinearMap.lsmul ℝ ℝ), volume] F) x) (coordinateDirection j) =
        ((fun t => fderiv ℝ (φ.normed volume) t (coordinateDirection j))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) x := by
      rw [convolution_def, convolution_def, ContinuousLinearMap.integral_apply hi]
      simp only [ContinuousLinearMap.precompL_apply]
    rw [key, convolution_lsmul_swap, convolution_lsmul_swap]
    have hψ_cd : ContDiff ℝ ∞ (fun y : E n => (φ.normed volume (x - y) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hρ_cd.comp (by fun_prop))
    have hcoord : ∀ y : E n,
        coordinatePartial j (fun y : E n => (φ.normed volume (x - y) : ℂ)) y =
          -(((fderiv ℝ (φ.normed volume) (x - y) (coordinateDirection j)) : ℝ) : ℂ) := by
      intro y
      have hd : Differentiable ℝ (φ.normed volume) := hρ_cd.differentiable (by simp)
      have h1 : HasFDerivAt (fun z : E n => φ.normed volume (x - z))
          ((fderiv ℝ (φ.normed volume) (x - y)).comp (-ContinuousLinearMap.id ℝ (E n))) y :=
        (hd (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
      have h2 : HasFDerivAt (fun z : E n => (φ.normed volume (x - z) : ℂ))
          (Complex.ofRealCLM.comp ((fderiv ℝ (φ.normed volume) (x - y)).comp
            (-ContinuousLinearMap.id ℝ (E n)))) y :=
        Complex.ofRealCLM.hasFDerivAt.comp y h1
      rw [coordinatePartial, h2.fderiv]
      simp [ContinuousLinearMap.comp_apply]
    apply WithLp.ofLp_injective
    funext a
    show EuclideanSpace.proj a (∫ t,
          (fderiv ℝ (φ.normed volume) (x - t) (coordinateDirection j)) • F t) =
        EuclideanSpace.proj a (∫ t, (φ.normed volume) (x - t) • G j t)
    have hi1 : Integrable (fun t =>
        (fderiv ℝ (φ.normed volume) t (coordinateDirection j)) • F (x - t)) volume := by
      simpa only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.precompL_apply,
        ContinuousLinearMap.lsmul_apply] using
        ContinuousLinearMap.integrable_comp
          (ContinuousLinearMap.apply ℝ (V r) (coordinateDirection j)) hi
    have h1int : Integrable (fun t =>
        (fderiv ℝ (φ.normed volume) (x - t) (coordinateDirection j)) • F t) volume :=
      by simpa only [sub_sub_cancel] using
        (integrable_comp_sub_left (fun s =>
          (fderiv ℝ (φ.normed volume) s (coordinateDirection j)) • F (x - s)) x).mpr hi1
    have hi2 : Integrable (fun t => (φ.normed volume) t • G j (x - t)) volume :=
      hρ_cs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ_cont
        ((hG j).locallyIntegrable (by norm_num)) x
    have h2int : Integrable (fun t => (φ.normed volume) (x - t) • G j t) volume :=
      by simpa only [sub_sub_cancel] using
        (integrable_comp_sub_left (fun s => (φ.normed volume) s • G j (x - s)) x).mpr hi2
    rw [← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj a) h1int,
      ← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj a) h2int]
    have hL : (fun t => EuclideanSpace.proj a
          ((fderiv ℝ (φ.normed volume) (x - t) (coordinateDirection j)) • F t)) =
        fun t => (F t) a *
          ((fderiv ℝ (φ.normed volume) (x - t) (coordinateDirection j)) : ℂ) := by
      funext t; simp [mul_comm]
    have hR : (fun t => EuclideanSpace.proj a ((φ.normed volume) (x - t) • G j t)) =
        fun t => (G j t) a * ((φ.normed volume) (x - t) : ℂ) := by
      funext t; simp [mul_comm]
    rw [hL, hR]
    have hw := hweak j (fun y : E n => (φ.normed volume (x - y) : ℂ)) hψ_cd a
    simp_rw [hcoord] at hw
    rw [show (∫ y, (F y) a *
          (-(((fderiv ℝ (φ.normed volume) (x - y) (coordinateDirection j)) : ℝ) : ℂ))) =
        -(∫ y, (F y) a *
          (((fderiv ℝ (φ.normed volume) (x - y) (coordinateDirection j)) : ℝ) : ℂ)) by
      simp_rw [mul_neg, integral_neg]] at hw
    exact neg_injective hw

end DedekindZetaZeroFree.KPCompactInteriorH1

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Sobolev.Approximation.CompactInteriorSmoothDensity
section







noncomputable section

namespace DedekindZetaZeroFree.KPCompactInteriorH1

open MeasureTheory TopologicalSpace Filter
open scoped ContDiff Topology

theorem exists_nonequivariant_h1_sequence {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) {Ω O : Opens (E n)}
    {K : Set (E n)} {f : E n → V r} {g : Fin n → E n → V r}
    (hK : IsCompact K) (hKO : K ⊆ (O : Set (E n)))
    (hOΩ : (O : Set (E n)) ⊆ (Ω : Set (E n)))
    (hfg : WeakFirst Ω f g)
    (hf : ∀ᵐ x ∂volume.restrict (Ω : Set (E n)),
      x ∈ (Ω : Set (E n)) \ K → f x = 0) :
    let F := compactZeroExtension K f
    let G := fun j => compactZeroExtension K (g j)
    ∃ u : ℕ → E n → V r,
      (∀ m, ContDiff ℝ ∞ (u m)) ∧
      (∀ m, HasCompactSupport (u m)) ∧
      (∀ m, tsupport (u m) ⊆ (O : Set (E n))) ∧
      MemLp F 2 volume ∧
      (∀ j, MemLp (G j) 2 volume) ∧
      (∀ m, MemLp (u m) 2 volume) ∧
      (∀ m j, MemLp (fun x => fderiv ℝ (u m) x (coordinateDirection j)) 2 volume) ∧
      ∃ (herror : ∀ m, MemLp (fun x => u m x - F x) 2 volume)
        (hderror : ∀ m j, MemLp
          (fun x => fderiv ℝ (u m) x (coordinateDirection j) - G j x) 2 volume),
        Tendsto (fun m => l2Norm volume (fun x => u m x - F x) (herror m))
          atTop (𝓝 0) ∧
        ∀ j, Tendsto
          (fun m => l2Norm volume
            (fun x => fderiv ℝ (u m) x (coordinateDirection j) - G j x)
            (hderror m j)) atTop (𝓝 0) := by
  have hKΩ : K ⊆ (Ω : Set (E n)) := hKO.trans hOΩ
  obtain ⟨hF, hG, _hFint, _hGint, hFzero, hGzero, _hFtsup, _hGtsup, _hFae, _hGae⟩ :=
    compactZeroExtension_properties hK hKΩ hfg hf
  obtain ⟨δ, hδpos, hδO⟩ := hK.exists_cthickening_subset_open O.2 hKO
  let φ : ℕ → ContDiffBump (0 : E n) := fun m =>
    KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.shrinkingBump δ hδpos m
  have hφrOut : Tendsto (fun m => (φ m).rOut) atTop (𝓝 0) := by
    simpa only [φ] using
      KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.shrinkingBump_rOut_tendsto
        (n := n) δ hδpos
  have hφle : ∀ m, (φ m).rOut ≤ δ := fun m => by
    simpa only [φ] using
      KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.shrinkingBump_rOut_le
        (n := n) δ hδpos m
  have hweak : ∀ (j : Fin n) (ψ : E n → ℂ), ContDiff ℝ ∞ ψ → ∀ a : Fin r,
      (∫ x, (compactZeroExtension K f x) a * coordinatePartial j ψ x ∂volume) =
        -(∫ x, (compactZeroExtension K (g j) x) a * ψ x ∂volume) :=
    fun j ψ hψ a => (compactZeroExtension_weak_identity hK hKΩ hfg hf ψ hψ j a).2.2
  have hmoll : ∀ m, ContDiff ℝ ∞ (mollifyVector (φ m) (compactZeroExtension K f)) ∧
      HasCompactSupport (mollifyVector (φ m) (compactZeroExtension K f)) ∧
      tsupport (mollifyVector (φ m) (compactZeroExtension K f)) ⊆
        Metric.cthickening (φ m).rOut K ∧
      (∀ (x : E n) (j : Fin n),
        fderiv ℝ (mollifyVector (φ m) (compactZeroExtension K f)) x (coordinateDirection j) =
          mollifyVector (φ m) (compactZeroExtension K (g j)) x) := by
    intro m
    have h := allTests_weak_derivative_mollification hn hr K hK
      (compactZeroExtension K f) (fun j => compactZeroExtension K (g j))
      hF hG hFzero hGzero hweak (φ m)
    simpa only [mollifyVector] using h
  refine ⟨fun m => mollifyVector (φ m) (compactZeroExtension K f),
    fun m => (hmoll m).1, fun m => (hmoll m).2.1, ?_, hF, hG,
    fun m => mollification_memLp hn hr K hK (compactZeroExtension K f) hF hFzero (φ m),
    ?_, ?_⟩
  · intro m
    exact ((hmoll m).2.2.1).trans ((Metric.cthickening_mono (hφle m) K).trans hδO)
  · intro m j
    have hbase := mollification_memLp hn hr K hK
      (compactZeroExtension K (g j)) (hG j) (hGzero j) (φ m)
    refine MemLp.ae_eq ?_ hbase
    filter_upwards with x
    exact ((hmoll m).2.2.2 x j).symm
  · refine ⟨fun m =>
        (mollification_memLp hn hr K hK (compactZeroExtension K f) hF hFzero (φ m)).sub hF,
      fun m j => ?_, ?_, ?_⟩
    · have hbase := (mollification_memLp hn hr K hK
        (compactZeroExtension K (g j)) (hG j) (hGzero j) (φ m)).sub (hG j)
      refine MemLp.ae_eq ?_ hbase
      filter_upwards with x
      simp only [Pi.sub_apply]
      rw [(hmoll m).2.2.2 x j]
    · simpa only [l2Norm, Pi.sub_apply] using
        mollification_l2_tendsto hn hr K hK (compactZeroExtension K f) hF hFzero φ hφrOut
    · intro j
      have hbase := mollification_l2_tendsto hn hr K hK
        (compactZeroExtension K (g j)) (hG j) (hGzero j) φ hφrOut
      refine Tendsto.congr (fun m => ?_) hbase
      simp only [l2Norm, Pi.sub_apply]
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      rw [(hmoll m).2.2.2 x j]

end DedekindZetaZeroFree.KPCompactInteriorH1

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Sobolev.EquivariantSections.SmoothAveragingBounds
section






noncomputable section

open MeasureTheory Filter
open scoped ContDiff Topology

namespace DedekindZetaZeroFree

open KPCompactInteriorH1

private theorem act_inv_act {n r : ℕ} {Γ : Type*} [Group Γ]
    (D : KPChartL2.Data n r Γ) (γ : Γ) {x : E n} (hx : x ∈ D.chart) :
    D.act γ⁻¹ (D.act γ x) = x := by
  have h := D.act_mul γ⁻¹ γ x hx
  rw [inv_mul_cancel, D.act_one x hx] at h
  exact h.symm

private theorem average_eq_zero_off {n r : ℕ} {Γ : Type*} [Group Γ] [Fintype Γ]
    (D : KPChartL2.Data n r Γ) (u : E n → V r) (hu : tsupport u ⊆ D.chart)
    {x : E n} (hx : x ∉ ⋃ γ : Γ, D.act γ⁻¹ '' tsupport u) :
    KPChartL2.average n r Γ D.chart D.act D.cocycle u x = 0 := by
  classical
  by_cases hxc : x ∈ D.chart
  · rw [KPChartL2.average, Set.indicator_of_mem hxc]
    have hz : ∀ γ : Γ, u (D.act γ x) = 0 := by
      intro γ
      by_contra hnz
      exact hx (Set.mem_iUnion.mpr
        ⟨γ, D.act γ x, subset_closure hnz, act_inv_act D γ hxc⟩)
    simp [hz]
  · rw [KPChartL2.average, Set.indicator_of_notMem hxc]

private theorem tsupport_average_subset {n r : ℕ} {Γ : Type*} [Group Γ] [Fintype Γ]
    (D : KPChartL2.Data n r Γ) (u : E n → V r)
    (hcomp : HasCompactSupport u) (hu : tsupport u ⊆ D.chart) :
    tsupport (KPChartL2.average n r Γ D.chart D.act D.cocycle u) ⊆
      ⋃ γ : Γ, D.act γ⁻¹ '' tsupport u := by
  have hKc : IsCompact (⋃ γ : Γ, D.act γ⁻¹ '' tsupport u) :=
    isCompact_iUnion fun γ =>
      hcomp.image_of_continuousOn ((D.smooth_action γ⁻¹).continuousOn.mono hu)
  refine closure_minimal (fun x hx => ?_) hKc.isClosed
  by_contra hxK
  exact hx (average_eq_zero_off D u hu hxK)

private theorem contDiff_average {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {Γ : Type*} [Group Γ] [Fintype Γ]
    (D : KPChartL2.Data n r Γ) (u : E n → V r)
    (hu : ContDiff ℝ ∞ u) (hcomp : HasCompactSupport u) (hsup : tsupport u ⊆ D.chart) :
    ContDiff ℝ ∞ (KPChartL2.average n r Γ D.chart D.act D.cocycle u) := by
  classical
  have hKc : IsCompact (⋃ γ : Γ, D.act γ⁻¹ '' tsupport u) :=
    isCompact_iUnion fun γ =>
      hcomp.image_of_continuousOn ((D.smooth_action γ⁻¹).continuousOn.mono hsup)
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ (⋃ γ : Γ, D.act γ⁻¹ '' tsupport u)
  · have hxchart : x ∈ D.chart := by
      obtain ⟨γ, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
      exact D.act_mem γ⁻¹ y (hsup hy)
    have hon : ContDiffOn ℝ ∞
        (KPChartL2.average n r Γ D.chart D.act D.cocycle u) D.chart :=
      (kp_cont_chart_equivariant_average_smooth n r hn hr Γ D u
        hu.contDiffOn hcomp hsup).1
    exact hon.contDiffAt (D.open_chart.mem_nhds hxchart)
  · have hev : KPChartL2.average n r Γ D.chart D.act D.cocycle u =ᶠ[nhds x]
        fun _ => (0 : V r) := by
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact average_eq_zero_off D u hsup hy
    exact (contDiffAt_const (c := (0 : V r))).congr_of_eventuallyEq hev

private theorem tsupport_average_subset_invariant {n r : ℕ} {Γ : Type*} [Group Γ] [Fintype Γ]
    (D : KPChartL2.Data n r Γ) (u : E n → V r) (hcomp : HasCompactSupport u)
    (O : Set (E n)) (hOchart : O ⊆ D.chart)
    (hOinv : ∀ (γ : Γ) (x : E n), x ∈ O → D.act γ x ∈ O)
    (hsupO : tsupport u ⊆ O) :
    tsupport (KPChartL2.average n r Γ D.chart D.act D.cocycle u) ⊆ O := by
  refine (tsupport_average_subset D u hcomp (hsupO.trans hOchart)).trans ?_
  intro x hx
  obtain ⟨γ, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
  exact hOinv γ⁻¹ y (hsupO hy)

private theorem inverse_cocycle' {n r : ℕ} {Γ : Type*} [Group Γ]
    (D : KPChartL2.Data n r Γ) (γ : Γ) {x : E n} (hx : x ∈ D.chart) (v : V r) :
    (D.cocycle γ x).symm v = D.cocycle γ⁻¹ (D.act γ x) v := by
  have hc := D.cocycle_mul γ⁻¹ γ x hx ((D.cocycle γ x).symm v)
  simpa [D.cocycle_one x hx] using hc

private theorem contDiffOn_inverse_cocycle_apply {n r : ℕ} {Γ : Type*} [Group Γ]
    (D : KPChartL2.Data n r Γ) (γ : Γ) :
    ContDiffOn ℝ ∞ (fun p : E n × V r => (D.cocycle γ p.1).symm p.2)
      (D.chart ×ˢ Set.univ) := by
  have hact : ContDiffOn ℝ ∞ (fun p : E n × V r => D.act γ p.1)
      (D.chart ×ˢ Set.univ) :=
    (D.smooth_action γ).comp contDiffOn_fst (fun p hp => hp.1)
  have hpair : ContDiffOn ℝ ∞ (fun p : E n × V r => (D.act γ p.1, p.2))
      (D.chart ×ˢ Set.univ) := hact.prodMk contDiffOn_snd
  have hcc : ContDiffOn ℝ ∞ (fun p : E n × V r => D.cocycle γ⁻¹ p.1 p.2)
      (D.chart ×ˢ Set.univ) := D.smooth_cocycle γ⁻¹
  exact (hcc.comp hpair (fun p hp => ⟨D.act_mem γ p.1 hp.1, Set.mem_univ _⟩)).congr
    (fun p hp => inverse_cocycle' D γ hp.1 p.2)

private theorem hasFDerivAt_average_term {n r : ℕ} {Γ : Type*} [Group Γ]
    (D : KPChartL2.Data n r Γ) (γ : Γ) (u : E n → V r) (hu : ContDiff ℝ ∞ u)
    {x : E n} (hx : x ∈ D.chart) :
    HasFDerivAt (fun y => (D.cocycle γ y).symm (u (D.act γ y)))
      ((fderiv ℝ (fun p : E n × V r => (D.cocycle γ p.1).symm p.2)
          (x, u (D.act γ x))).comp
        (fderiv ℝ (fun y => (y, u (D.act γ y))) x)) x := by
  have hn0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hΨ : HasFDerivAt (fun p : E n × V r => (D.cocycle γ p.1).symm p.2)
      (fderiv ℝ (fun p : E n × V r => (D.cocycle γ p.1).symm p.2)
        (x, u (D.act γ x))) (x, u (D.act γ x)) :=
    (((contDiffOn_inverse_cocycle_apply D γ).contDiffAt
        ((D.open_chart.prod isOpen_univ).mem_nhds ⟨hx, Set.mem_univ _⟩)).differentiableAt
      hn0).hasFDerivAt
  have hdact : HasFDerivAt (D.act γ) (fderiv ℝ (D.act γ) x) x :=
    (((D.smooth_action γ).contDiffAt (D.open_chart.mem_nhds hx)).differentiableAt
      hn0).hasFDerivAt
  have hdu : HasFDerivAt u (fderiv ℝ u (D.act γ x)) (D.act γ x) :=
    ((hu.differentiable hn0) (D.act γ x)).hasFDerivAt
  have hcomp2 : HasFDerivAt (fun y => u (D.act γ y))
      ((fderiv ℝ u (D.act γ x)).comp (fderiv ℝ (D.act γ) x)) x :=
    HasFDerivAt.comp x hdu hdact
  have hg : HasFDerivAt (fun y => (y, u (D.act γ y)))
      ((1 : E n →L[ℝ] E n).prod
        ((fderiv ℝ u (D.act γ x)).comp (fderiv ℝ (D.act γ) x))) x :=
    (hasFDerivAt_id x).prodMk hcomp2
  have h := HasFDerivAt.comp x hΨ hg
  rw [hg.fderiv]
  exact h

private theorem norm_average_le {n r : ℕ} {Γ : Type*} [Group Γ] [Fintype Γ]
    (D : KPChartL2.Data n r Γ) (u : E n → V r) {x : E n} (hx : x ∈ D.chart) :
    ‖KPChartL2.average n r Γ D.chart D.act D.cocycle u x‖ ≤
      (Fintype.card Γ : ℝ)⁻¹ * ∑ γ : Γ, ‖u (D.act γ x)‖ := by
  rw [KPChartL2.average, Set.indicator_of_mem hx, norm_smul, norm_inv,
    Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖∑ γ : Γ, (D.cocycle γ x).symm (u (D.act γ x))‖
      ≤ ∑ γ : Γ, ‖(D.cocycle γ x).symm (u (D.act γ x))‖ := norm_sum_le _ _
    _ = ∑ γ : Γ, ‖u (D.act γ x)‖ := by
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [LinearIsometryEquiv.norm_map]

private theorem fderiv_average {n r : ℕ} {Γ : Type*} [Group Γ] [Fintype Γ]
    (D : KPChartL2.Data n r Γ) (u : E n → V r) (hu : ContDiff ℝ ∞ u)
    {x : E n} (hx : x ∈ D.chart) :
    fderiv ℝ (KPChartL2.average n r Γ D.chart D.act D.cocycle u) x =
      (Fintype.card Γ : ℂ)⁻¹ •
        ∑ γ : Γ, fderiv ℝ (fun y => (D.cocycle γ y).symm (u (D.act γ y))) x := by
  have hev : KPChartL2.average n r Γ D.chart D.act D.cocycle u =ᶠ[nhds x]
      (fun y => (Fintype.card Γ : ℂ)⁻¹ •
        ∑ γ : Γ, (D.cocycle γ y).symm (u (D.act γ y))) := by
    filter_upwards [D.open_chart.mem_nhds hx] with y hy
    rw [KPChartL2.average, Set.indicator_of_mem hy]
  have hterm : ∀ γ ∈ (Finset.univ : Finset Γ),
      HasFDerivAt (fun y => (D.cocycle γ y).symm (u (D.act γ y)))
        (fderiv ℝ (fun y => (D.cocycle γ y).symm (u (D.act γ y))) x) x := by
    intro γ _
    have h := hasFDerivAt_average_term D γ u hu hx
    rw [← h.fderiv] at h
    exact h
  have hfin := (HasFDerivAt.fun_sum hterm).const_smul (Fintype.card Γ : ℂ)⁻¹
  exact ((hev.hasFDerivAt_iff).mpr hfin).fderiv

private theorem norm_average_sq_le {n r : ℕ} {Γ : Type*} [Group Γ] [Fintype Γ]
    (D : KPChartL2.Data n r Γ) (u : E n → V r) {x : E n} (hx : x ∈ D.chart) :
    ‖KPChartL2.average n r Γ D.chart D.act D.cocycle u x‖ ^ 2 ≤
      (Fintype.card Γ : ℝ)⁻¹ * ∑ γ : Γ, ‖u (D.act γ x)‖ ^ 2 := by
  have hcard : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have h := norm_average_le D u hx
  have hR : 0 ≤ (Fintype.card Γ : ℝ)⁻¹ * ∑ γ : Γ, ‖u (D.act γ x)‖ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun γ _ => norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  have hsq : (∑ γ : Γ, ‖u (D.act γ x)‖) ^ 2 ≤
      (Fintype.card Γ : ℝ) * ∑ γ : Γ, ‖u (D.act γ x)‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun γ : Γ => ‖u (D.act γ x)‖)
  calc ((Fintype.card Γ : ℝ)⁻¹ * ∑ γ : Γ, ‖u (D.act γ x)‖) ^ 2
      = (Fintype.card Γ : ℝ)⁻¹ ^ 2 * (∑ γ : Γ, ‖u (D.act γ x)‖) ^ 2 := by
        rw [mul_pow]
    _ ≤ (Fintype.card Γ : ℝ)⁻¹ ^ 2 *
          ((Fintype.card Γ : ℝ) * ∑ γ : Γ, ‖u (D.act γ x)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (Fintype.card Γ : ℝ)⁻¹ * ∑ γ : Γ, ‖u (D.act γ x)‖ ^ 2 := by
        field_simp

private theorem norm_fderiv_average_le {n r : ℕ} {Γ : Type*} [Group Γ] [Fintype Γ]
    (D : KPChartL2.Data n r Γ) (u : E n → V r) (hu : ContDiff ℝ ∞ u)
    {x : E n} (hx : x ∈ D.chart) (j : Fin n) :
    ‖fderiv ℝ (KPChartL2.average n r Γ D.chart D.act D.cocycle u) x
        (coordinateDirection j)‖ ≤
      (Fintype.card Γ : ℝ)⁻¹ *
        ∑ γ : Γ, ‖fderiv ℝ (fun y => (D.cocycle γ y).symm (u (D.act γ y))) x
          (coordinateDirection j)‖ := by
  rw [fderiv_average D u hu hx, ContinuousLinearMap.smul_apply, norm_smul, norm_inv,
    Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [ContinuousLinearMap.sum_apply]
  exact norm_sum_le _ _

 noncomputable def inverseOperator {n r : ℕ} {Γ : Type*} [Group Γ]
    (D : KPChartL2.Data n r Γ) (γ : Γ) (x : E n) : V r →L[ℝ] V r :=
  (D.cocycle γ x).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ

private theorem contDiffOn_inverseOperator {n r : ℕ} {Γ : Type*} [Group Γ]
    (D : KPChartL2.Data n r Γ) (γ : Γ) :
    ContDiffOn ℝ ∞ (inverseOperator D γ) D.chart := by
  apply contDiffOn_clm_apply.mpr
  intro v
  exact (contDiffOn_inverse_cocycle_apply D γ).comp
    (contDiffOn_id.prodMk contDiffOn_const) (fun x hx => ⟨hx, Set.mem_univ _⟩)

private theorem exists_differential_bounds {n r : ℕ} {Γ : Type*} [Group Γ] [Fintype Γ]
    (D : KPChartL2.Data n r Γ) (C : Set (E n)) (hC : IsCompact C) (hCchart : C ⊆ D.chart) :
    ∃ A K : ℝ, 1 ≤ A ∧ 1 ≤ K ∧ ∀ γ x, x ∈ C →
      ‖fderiv ℝ (D.act γ) x‖ ≤ A ∧ ‖fderiv ℝ (inverseOperator D γ) x‖ ≤ K := by
  classical
  have hact : ∀ γ : Γ, ∃ A : ℝ, ∀ x ∈ C, ‖fderiv ℝ (D.act γ) x‖ ≤ A := fun γ =>
    hC.exists_bound_of_continuousOn
      (((D.smooth_action γ).continuousOn_fderiv_of_isOpen D.open_chart (by simp)).mono hCchart)
  have hinv : ∀ γ : Γ, ∃ K : ℝ, ∀ x ∈ C, ‖fderiv ℝ (inverseOperator D γ) x‖ ≤ K := fun γ =>
    hC.exists_bound_of_continuousOn
      (((contDiffOn_inverseOperator D γ).continuousOn_fderiv_of_isOpen
        D.open_chart (by simp)).mono hCchart)
  choose a ha using hact
  choose k hk using hinv
  refine ⟨1 + ∑ γ : Γ, |a γ|, 1 + ∑ γ : Γ, |k γ|,
    by have : 0 ≤ ∑ γ : Γ, |a γ| := Finset.sum_nonneg (fun γ _ => abs_nonneg (a γ)); linarith,
    by have : 0 ≤ ∑ γ : Γ, |k γ| := Finset.sum_nonneg (fun γ _ => abs_nonneg (k γ)); linarith, ?_⟩
  intro γ x hx
  constructor
  · exact (ha γ x hx).trans ((le_abs_self _).trans (by
      have := Finset.single_le_sum (fun δ _ => abs_nonneg (a δ)) (Finset.mem_univ γ)
      linarith))
  · exact (hk γ x hx).trans ((le_abs_self _).trans (by
      have := Finset.single_le_sum (fun δ _ => abs_nonneg (k δ)) (Finset.mem_univ γ)
      linarith))

private theorem norm_fderiv_operator_term_le {n r : ℕ} {Γ : Type*} [Group Γ]
    (D : KPChartL2.Data n r Γ) (γ : Γ) (u : E n → V r) (hu : ContDiff ℝ ∞ u)
    {x : E n} (hx : x ∈ D.chart) (z : E n) :
    ‖fderiv ℝ (fun y => (D.cocycle γ y).symm (u (D.act γ y))) x z‖ ≤
      ‖fderiv ℝ u (D.act γ x)‖ * ‖fderiv ℝ (D.act γ) x‖ * ‖z‖ +
        ‖fderiv ℝ (inverseOperator D γ) x‖ * ‖u (D.act γ x)‖ * ‖z‖ := by
  have hact := ((D.smooth_action γ).contDiffAt (D.open_chart.mem_nhds hx)).differentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hi := ((contDiffOn_inverseOperator D γ).contDiffAt
    (D.open_chart.mem_nhds hx)).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hud := (hu.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)) (D.act γ x)
  have hd := hi.hasFDerivAt.clm_apply (hud.hasFDerivAt.comp x hact.hasFDerivAt)
  change ‖fderiv ℝ (fun y => inverseOperator D γ y ((u ∘ D.act γ) y)) x z‖ ≤ _
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · change ‖(D.cocycle γ x).symm (fderiv ℝ u (D.act γ x) (fderiv ℝ (D.act γ) x z))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    calc ‖fderiv ℝ u (D.act γ x) (fderiv ℝ (D.act γ) x z)‖
        ≤ ‖fderiv ℝ u (D.act γ x)‖ * ‖fderiv ℝ (D.act γ) x z‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ u (D.act γ x)‖ * (‖fderiv ℝ (D.act γ) x‖ * ‖z‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = _ := by ring
  · calc ‖(fderiv ℝ (inverseOperator D γ) x z) (u (D.act γ x))‖
        ≤ ‖fderiv ℝ (inverseOperator D γ) x z‖ * ‖u (D.act γ x)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (inverseOperator D γ) x‖ * ‖z‖) * ‖u (D.act γ x)‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = _ := by ring

private theorem finiteH0_smooth_compact {n r : ℕ} (u : E n → V r)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    FiniteH0 Set.univ u (fun j x => fderiv ℝ u x (coordinateDirection j)) := by
  simp only [FiniteH0, Measure.restrict_univ]
  refine ⟨hu.continuous.memLp_of_hasCompactSupport hc, fun j => ?_⟩
  have hcont : Continuous (fun x => fderiv ℝ u x (coordinateDirection j)) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcc : HasCompactSupport (fun x => fderiv ℝ u x (coordinateDirection j)) :=
    (hc.fderiv ℝ).comp_left (g := fun T : E n →L[ℝ] V r => T (coordinateDirection j)) rfl
  exact hcont.memLp_of_hasCompactSupport hcc

private theorem opNorm_le_coordinate_sum {n r : ℕ} (T : E n →L[ℝ] V r) :
    ‖T‖ ≤ ∑ j : Fin n, ‖T (coordinateDirection j)‖ := by
  classical
  apply T.opNorm_le_bound (Finset.sum_nonneg fun j _ => norm_nonneg _)
  intro z
  have hz : ∑ j : Fin n, (z j) • coordinateDirection j = z := by
    have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr z
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
      coordinateDirection] using h
  calc ‖T z‖ = ‖∑ j : Fin n, (z j) • T (coordinateDirection j)‖ := by
          conv_lhs => rw [← hz, map_sum]
          simp only [map_smul]
    _ ≤ ∑ j : Fin n, ‖(z j) • T (coordinateDirection j)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin n, ‖T (coordinateDirection j)‖ * ‖z‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le z j) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

private theorem compact_weighted_finite {n r : ℕ} {Γ : Type*} [Group Γ]
    (D : KPChartL2.Data n r Γ) {K : Set (E n)} (hK : IsCompact K) (hKD : K ⊆ D.chart) :
    KPChartL2.weightedMeasure n D.chart D.weight K < ⊤ := by
  rw [KPChartL2.weightedMeasure, withDensity_apply _ hK.measurableSet,
    Measure.restrict_restrict hK.measurableSet, Set.inter_eq_left.mpr hKD]
  have hi := (D.locally_integrable_weight.mono_set hKD).integrableOn_isCompact hK
  apply lt_of_le_of_lt _ hi.hasFiniteIntegral
  apply lintegral_mono
  intro x
  dsimp only
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

private theorem smooth_compact_weighted_memLp {n r : ℕ} {Γ : Type*} [Group Γ]
    (D : KPChartL2.Data n r Γ) (u : E n → V r) (hu : Continuous u)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ D.chart) :
    MemLp u 2 (KPChartL2.weightedMeasure n D.chart D.weight) := by
  let μ := KPChartL2.weightedMeasure n D.chart D.weight
  let K := tsupport u
  have hKm : MeasurableSet K := hc.measurableSet
  haveI : IsFiniteMeasure (μ.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact compact_weighted_finite D hc hs⟩
  have hmem : MemLp u 2 (μ.restrict K) := hu.memLp_of_hasCompactSupport hc
  have hind := (memLp_indicator_iff_restrict hKm.nullMeasurableSet).mpr hmem
  have heq : K.indicator u = u := Set.indicator_eq_self.mpr subset_closure
  rwa [heq] at hind

private theorem average_congr_ae {n r : ℕ} {Γ : Type*} [Group Γ] [Fintype Γ]
    (D : KPChartL2.Data n r Γ) (u w : E n → V r)
    (h : u =ᵐ[KPChartL2.weightedMeasure n D.chart D.weight] w) :
    KPChartL2.average n r Γ D.chart D.act D.cocycle u =ᵐ[
      KPChartL2.weightedMeasure n D.chart D.weight]
      KPChartL2.average n r Γ D.chart D.act D.cocycle w := by
  classical
  have ht : ∀ᵐ x ∂KPChartL2.weightedMeasure n D.chart D.weight,
      ∀ γ : Γ, u (D.act γ x) = w (D.act γ x) := by
    rw [Filter.eventually_all]
    intro γ
    exact (D.invariant_measure γ).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [ht] with x hx
  simp only [KPChartL2.average]
  by_cases hxc : x ∈ D.chart
  · simp [Set.indicator_of_mem hxc, hx]
  · simp [Set.indicator_of_notMem hxc]

private theorem average_toLp_eq {n r : ℕ} {Γ : Type*} [Group Γ] [Fintype Γ]
    (D : KPChartL2.Data n r Γ)
    (P : Lp (V r) 2 (KPChartL2.weightedMeasure n D.chart D.weight) →L[ℂ]
      Lp (V r) 2 (KPChartL2.weightedMeasure n D.chart D.weight))
    (hP : ∀ f, ∀ᵐ x ∂KPChartL2.weightedMeasure n D.chart D.weight,
      (P f) x = KPChartL2.average n r Γ D.chart D.act D.cocycle f x)
    (u : E n → V r) (hu : MemLp u 2 (KPChartL2.weightedMeasure n D.chart D.weight))
    (hv : MemLp (KPChartL2.average n r Γ D.chart D.act D.cocycle u) 2
      (KPChartL2.weightedMeasure n D.chart D.weight)) :
    hv.toLp _ = P (hu.toLp u) := by
  apply Lp.ext
  have hp : (P (hu.toLp u)) =ᵐ[KPChartL2.weightedMeasure n D.chart D.weight]
      KPChartL2.average n r Γ D.chart D.act D.cocycle (hu.toLp u) := hP _
  exact (MemLp.coeFn_toLp hv).trans
    ((average_congr_ae D _ _ (MemLp.coeFn_toLp hu).symm).trans hp.symm)

private theorem norm_fderiv_average_coordinate_le {n r : ℕ} {Γ : Type*}
    [Group Γ] [Fintype Γ] (D : KPChartL2.Data n r Γ)
    (C : Set (E n)) (hCchart : C ⊆ D.chart) (A K : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hb : ∀ γ x, x ∈ C → ‖fderiv ℝ (D.act γ) x‖ ≤ A ∧
      ‖fderiv ℝ (inverseOperator D γ) x‖ ≤ K)
    (u : E n → V r) (hu : ContDiff ℝ ∞ u) {x : E n} (hx : x ∈ C) (j : Fin n) :
    ‖fderiv ℝ (KPChartL2.average n r Γ D.chart D.act D.cocycle u) x
      (coordinateDirection j)‖ ≤
      (Fintype.card Γ : ℝ)⁻¹ * ∑ γ : Γ,
        (A * (∑ k : Fin n, ‖fderiv ℝ u (D.act γ x) (coordinateDirection k)‖) +
          K * ‖u (D.act γ x)‖) := by
  refine (norm_fderiv_average_le D u hu (hCchart hx) j).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun γ _ => ?_
  have ht := norm_fderiv_operator_term_le D γ u hu (hCchart hx) (coordinateDirection j)
  have hz : ‖coordinateDirection j‖ = 1 := by simp [coordinateDirection, PiLp.norm_single]
  rw [hz, mul_one, mul_one] at ht
  refine ht.trans (add_le_add ?_ ?_)
  · calc ‖fderiv ℝ u (D.act γ x)‖ * ‖fderiv ℝ (D.act γ) x‖
        ≤ ‖fderiv ℝ u (D.act γ x)‖ * A :=
          mul_le_mul_of_nonneg_left (hb γ x hx).1 (norm_nonneg _)
      _ ≤ (∑ k : Fin n, ‖fderiv ℝ u (D.act γ x) (coordinateDirection k)‖) * A :=
          mul_le_mul_of_nonneg_right (opNorm_le_coordinate_sum _) hA
      _ = _ := mul_comm _ _
  · exact mul_le_mul_of_nonneg_right (hb γ x hx).2 (norm_nonneg _)

private theorem sq_average_le {Γ : Type*} [Group Γ] [Fintype Γ] (t : Γ → ℝ) :
    ((Fintype.card Γ : ℝ)⁻¹ * ∑ γ : Γ, t γ) ^ 2 ≤
      (Fintype.card Γ : ℝ)⁻¹ * ∑ γ : Γ, (t γ) ^ 2 := by
  classical
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := t)
  simp only [Finset.card_univ] at h
  calc ((Fintype.card Γ : ℝ)⁻¹ * ∑ γ : Γ, t γ) ^ 2
      = (Fintype.card Γ : ℝ)⁻¹ ^ 2 * (∑ γ : Γ, t γ) ^ 2 := mul_pow _ _ _
    _ ≤ (Fintype.card Γ : ℝ)⁻¹ ^ 2 *
        ((Fintype.card Γ : ℝ) * ∑ γ : Γ, (t γ) ^ 2) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by
      have hc : (Fintype.card Γ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      field_simp

private theorem coordinate_derivative_square_bound {n r : ℕ} {Γ : Type*}
    [Group Γ] [Fintype Γ] (D : KPChartL2.Data n r Γ)
    (C : Set (E n)) (hCchart : C ⊆ D.chart) (A K : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hb : ∀ γ x, x ∈ C → ‖fderiv ℝ (D.act γ) x‖ ≤ A ∧
      ‖fderiv ℝ (inverseOperator D γ) x‖ ≤ K)
    (u : E n → V r) (hu : ContDiff ℝ ∞ u) {x : E n} (hx : x ∈ C) (j : Fin n) :
    ‖fderiv ℝ (KPChartL2.average n r Γ D.chart D.act D.cocycle u) x
      (coordinateDirection j)‖ ^ 2 ≤
      (Fintype.card Γ : ℝ)⁻¹ * ∑ γ : Γ,
        (2 * A ^ 2 * n * (∑ k : Fin n, ‖fderiv ℝ u (D.act γ x) (coordinateDirection k)‖ ^ 2) +
          2 * K ^ 2 * ‖u (D.act γ x)‖ ^ 2) := by
  classical
  have ht := norm_fderiv_average_coordinate_le D C hCchart A K hA hK hb u hu hx j
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ((sq_average_le _).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun γ _ => ?_
  have hsum := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun k => ‖fderiv ℝ u (D.act γ x) (coordinateDirection k)‖)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have hsum' := mul_le_mul_of_nonneg_left hsum (sq_nonneg A)
  nlinarith [sq_nonneg (A * (∑ k : Fin n, ‖fderiv ℝ u (D.act γ x) (coordinateDirection k)‖) -
    K * ‖u (D.act γ x)‖)]

private theorem averaged_projection_and_contraction {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {Γ : Type*} [Group Γ] [Fintype Γ] (D : KPChartL2.Data n r Γ)
    (P : Lp (V r) 2 (KPChartL2.weightedMeasure n D.chart D.weight) →L[ℂ]
      Lp (V r) 2 (KPChartL2.weightedMeasure n D.chart D.weight))
    (hPnorm : ∀ f, ‖P f‖ ≤ ‖f‖)
    (hP : ∀ f, ∀ᵐ x ∂KPChartL2.weightedMeasure n D.chart D.weight,
      (P f) x = KPChartL2.average n r Γ D.chart D.act D.cocycle f x)
    (u u' : E n → V r) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ D.chart) (hu' : ContDiff ℝ ∞ u') (hc' : HasCompactSupport u')
    (hs' : tsupport u' ⊆ D.chart) :
    let v := KPChartL2.average n r Γ D.chart D.act D.cocycle u
    let v' := KPChartL2.average n r Γ D.chart D.act D.cocycle u'
    ∃ (hum : MemLp u 2 (KPChartL2.weightedMeasure n D.chart D.weight))
      (hu'm : MemLp u' 2 (KPChartL2.weightedMeasure n D.chart D.weight))
      (hvm : MemLp v 2 (KPChartL2.weightedMeasure n D.chart D.weight))
      (hv'm : MemLp v' 2 (KPChartL2.weightedMeasure n D.chart D.weight)),
      ‖hvm.toLp v - hv'm.toLp v'‖ ≤ ‖hum.toLp u - hu'm.toLp u'‖ := by
  dsimp only
  have hav := kp_cont_chart_equivariant_average_smooth n r hn hr Γ D u hu.contDiffOn hc hs
  have hav' := kp_cont_chart_equivariant_average_smooth n r hn hr Γ D u' hu'.contDiffOn hc' hs'
  have hum := smooth_compact_weighted_memLp D u hu.continuous hc hs
  have hu'm := smooth_compact_weighted_memLp D u' hu'.continuous hc' hs'
  have hvm := smooth_compact_weighted_memLp D _ (contDiff_average hn hr D u hu hc hs).continuous
    hav.2.1 hav.2.2.1
  have hv'm := smooth_compact_weighted_memLp D _ (contDiff_average hn hr D u' hu' hc' hs').continuous
    hav'.2.1 hav'.2.2.1
  refine ⟨hum, hu'm, hvm, hv'm, ?_⟩
  rw [average_toLp_eq D P hP u hum hvm, average_toLp_eq D P hP u' hu'm hv'm, ← map_sub]
  exact hPnorm _

private theorem H0_bound_of_energy {n r : ℕ} (u v : E n → V r)
    (g h : Fin n → E n → V r) (hu : FiniteH0 Set.univ u g) (hv : FiniteH0 Set.univ v h)
    (T : ℝ) (hT : 0 ≤ T)
    (hb : (∫ x, ‖v x‖ ^ 2) + (∑ j : Fin n, ∫ x, ‖h j x‖ ^ 2) ≤
      T * ((∫ x, ‖u x‖ ^ 2) + (∑ j : Fin n, ∫ x, ‖g j x‖ ^ 2))) :
    H0 Set.univ v h hv ≤ (2 * Real.sqrt T) * H0 Set.univ u g hu := by
  have hF : 0 ≤ ∫ x, ‖u x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hG : 0 ≤ ∑ j : Fin n, ∫ x, ‖g j x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hV : 0 ≤ ∫ x, ‖v x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hH : 0 ≤ ∑ j : Fin n, ∫ x, ‖h j x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have heq : ∀ (f : E n → V r) (a : Fin n → E n → V r) (hf : FiniteH0 Set.univ f a),
      H0 Set.univ f a hf = Real.sqrt (∫ x, ‖f x‖ ^ 2) +
        Real.sqrt (∑ j : Fin n, ∫ x, ‖a j x‖ ^ 2) := by
    intro f a hf
    simp only [H0, l2Norm, Measure.restrict_univ]
    congr 2
    exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  rw [heq v h hv, heq u g hu]
  have hs := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_mul hT] at hs
  have hlow : Real.sqrt ((∫ x, ‖u x‖ ^ 2) + (∑ j : Fin n, ∫ x, ‖g j x‖ ^ 2)) ≤
      Real.sqrt (∫ x, ‖u x‖ ^ 2) + Real.sqrt (∑ j : Fin n, ∫ x, ‖g j x‖ ^ 2) := by
    nlinarith [Real.sq_sqrt hF, Real.sq_sqrt hG, Real.sq_sqrt (add_nonneg hF hG),
      Real.sqrt_nonneg ((∫ x, ‖u x‖ ^ 2) + (∑ j : Fin n, ∫ x, ‖g j x‖ ^ 2)),
      Real.sqrt_nonneg (∫ x, ‖u x‖ ^ 2), Real.sqrt_nonneg (∑ j : Fin n, ∫ x, ‖g j x‖ ^ 2),
      mul_nonneg (Real.sqrt_nonneg (∫ x, ‖u x‖ ^ 2))
        (Real.sqrt_nonneg (∑ j : Fin n, ∫ x, ‖g j x‖ ^ 2))]
  have hupp : Real.sqrt (∫ x, ‖v x‖ ^ 2) + Real.sqrt (∑ j : Fin n, ∫ x, ‖h j x‖ ^ 2) ≤
      2 * Real.sqrt ((∫ x, ‖v x‖ ^ 2) + (∑ j : Fin n, ∫ x, ‖h j x‖ ^ 2)) := by
    nlinarith [Real.sq_sqrt hV, Real.sq_sqrt hH, Real.sq_sqrt (add_nonneg hV hH),
      Real.sqrt_nonneg ((∫ x, ‖v x‖ ^ 2) + (∑ j : Fin n, ∫ x, ‖h j x‖ ^ 2)),
      Real.sqrt_nonneg (∫ x, ‖v x‖ ^ 2), Real.sqrt_nonneg (∑ j : Fin n, ∫ x, ‖h j x‖ ^ 2),
      sq_nonneg (Real.sqrt (∫ x, ‖v x‖ ^ 2) - Real.sqrt (∑ j : Fin n, ∫ x, ‖h j x‖ ^ 2))]
  have hh := mul_le_mul_of_nonneg_left hlow (Real.sqrt_nonneg T)
  nlinarith only [hupp, hs, hh]

private theorem averaged_energy_bound {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {Γ : Type*} [Group Γ] [Fintype Γ] (D : KPChartL2.Data n r Γ)
    (C : Set (E n)) (hC : IsCompact C) (hCchart : C ⊆ D.chart)
    (A K L : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hb : ∀ γ x, x ∈ C → ‖fderiv ℝ (D.act γ) x‖ ≤ A ∧
      ‖fderiv ℝ (inverseOperator D γ) x‖ ≤ K)
    (u : E n → V r) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ D.chart)
    (hvs : tsupport (KPChartL2.average n r Γ D.chart D.act D.cocycle u) ⊆ C)
    (htransport : ∀ γ : Γ,
      (∫ x in C, ‖u (D.act γ x)‖ ^ 2) ≤ L * (∫ x, ‖u x‖ ^ 2))
    (hdtransport : ∀ (γ : Γ) (j : Fin n),
      (∫ x in C, ‖fderiv ℝ u (D.act γ x) (coordinateDirection j)‖ ^ 2) ≤
        L * (∫ x, ‖fderiv ℝ u x (coordinateDirection j)‖ ^ 2)) :
    let v := KPChartL2.average n r Γ D.chart D.act D.cocycle u
    (∫ x, ‖v x‖ ^ 2) + (∑ j : Fin n, ∫ x, ‖fderiv ℝ v x (coordinateDirection j)‖ ^ 2) ≤
      (L + 2 * K ^ 2 * n * L + 2 * A ^ 2 * n ^ 2 * L) *
        ((∫ x, ‖u x‖ ^ 2) + (∑ j : Fin n, ∫ x, ‖fderiv ℝ u x (coordinateDirection j)‖ ^ 2)) := by
  classical
  let v := KPChartL2.average n r Γ D.chart D.act D.cocycle u
  have hv := contDiff_average hn hr D u hu hc hs
  have hvc := (kp_cont_chart_equivariant_average_smooth n r hn hr Γ D u hu.contDiffOn hc hs).2.1
  have h0v := finiteH0_smooth_compact v hv hvc
  simp only [FiniteH0, Measure.restrict_univ] at h0v
  have hcU : ∀ γ : Γ, IntegrableOn (fun x => ‖u (D.act γ x)‖ ^ 2) C := fun γ =>
    ((hu.continuous.continuousOn.comp ((D.smooth_action γ).continuousOn.mono hCchart)
      (fun _ _ => Set.mem_univ _)).norm.pow 2).integrableOn_compact hC
  have hcG : ∀ (γ : Γ) (j : Fin n),
      IntegrableOn (fun x => ‖fderiv ℝ u (D.act γ x) (coordinateDirection j)‖ ^ 2) C := by
    intro γ j
    have hd : Continuous (fun x => fderiv ℝ u x (coordinateDirection j)) :=
      (hu.continuous_fderiv (by simp)).clm_apply continuous_const
    exact ((hd.continuousOn.comp ((D.smooth_action γ).continuousOn.mono hCchart)
      (fun _ _ => Set.mem_univ _)).norm.pow 2).integrableOn_compact hC
  have heqU : (∫ x in C, ‖v x‖ ^ 2) = ∫ x, ‖v x‖ ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have hz : v x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hvs h))
      simp [hz])
  have heqG : ∀ j : Fin n,
      (∫ x in C, ‖fderiv ℝ v x (coordinateDirection j)‖ ^ 2) =
        ∫ x, ‖fderiv ℝ v x (coordinateDirection j)‖ ^ 2 := by
    intro j
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : fderiv ℝ v x = 0 := image_eq_zero_of_notMem_tsupport
      (fun ht => hx (hvs (tsupport_fderiv_subset ℝ ht)))
    simp [hz]
  have hcR : IntegrableOn (fun x => (Fintype.card Γ : ℝ)⁻¹ *
      ∑ γ : Γ, ‖u (D.act γ x)‖ ^ 2) C :=
    (integrable_finsetSum _ (fun γ _ => hcU γ)).const_mul _
  have hval : (∫ x, ‖v x‖ ^ 2) ≤ L * (∫ x, ‖u x‖ ^ 2) := by
    have hh := integral_mono_ae ((h0v.1.integrable_norm_pow (by norm_num)).restrict (s := C)) hcR
      (by filter_upwards [ae_restrict_mem hC.measurableSet] with x hx; exact norm_average_sq_le D u (hCchart hx))
    rw [heqU, integral_const_mul, integral_finsetSum _ (fun γ _ => hcU γ)] at hh
    refine hh.trans ?_
    calc (Fintype.card Γ : ℝ)⁻¹ * ∑ γ : Γ, ∫ x in C, ‖u (D.act γ x)‖ ^ 2
        ≤ (Fintype.card Γ : ℝ)⁻¹ * ∑ γ : Γ, L * (∫ x, ‖u x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun γ _ => htransport γ) (by positivity)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (show (Fintype.card Γ : ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)]
  have hder : ∀ j : Fin n, (∫ x, ‖fderiv ℝ v x (coordinateDirection j)‖ ^ 2) ≤
      2 * A ^ 2 * n * L * (∑ k : Fin n, ∫ x, ‖fderiv ℝ u x (coordinateDirection k)‖ ^ 2) +
      2 * K ^ 2 * L * (∫ x, ‖u x‖ ^ 2) := by
    intro j
    have hR : IntegrableOn (fun x => (Fintype.card Γ : ℝ)⁻¹ * ∑ γ : Γ,
        (2 * A ^ 2 * n * (∑ k : Fin n, ‖fderiv ℝ u (D.act γ x) (coordinateDirection k)‖ ^ 2) +
          2 * K ^ 2 * ‖u (D.act γ x)‖ ^ 2)) C := by
      refine (integrable_finsetSum _ (fun γ _ => ?_)).const_mul _
      exact ((integrable_finsetSum _ (fun k _ => hcG γ k)).const_mul _).add ((hcU γ).const_mul _)
    have hh := integral_mono_ae (((h0v.2 j).integrable_norm_pow (by norm_num)).restrict (s := C)) hR
      (by filter_upwards [ae_restrict_mem hC.measurableSet] with x hx;
          exact coordinate_derivative_square_bound D C hCchart A K hA hK hb u hu hx j)
    have hi : ∀ γ : Γ, IntegrableOn (fun x =>
        2 * A ^ 2 * n * (∑ k : Fin n, ‖fderiv ℝ u (D.act γ x) (coordinateDirection k)‖ ^ 2) +
          2 * K ^ 2 * ‖u (D.act γ x)‖ ^ 2) C := fun γ =>
      ((integrable_finsetSum _ (fun k _ => hcG γ k)).const_mul _).add ((hcU γ).const_mul _)
    rw [heqG j, integral_const_mul, integral_finsetSum _ (fun γ _ => hi γ)] at hh
    refine hh.trans ?_
    have hterm : ∀ γ : Γ,
      (∫ x in C, 2 * A ^ 2 * n * (∑ k : Fin n, ‖fderiv ℝ u (D.act γ x) (coordinateDirection k)‖ ^ 2) +
        2 * K ^ 2 * ‖u (D.act γ x)‖ ^ 2) ≤
      2 * A ^ 2 * n * L * (∑ k : Fin n, ∫ x, ‖fderiv ℝ u x (coordinateDirection k)‖ ^ 2) +
      2 * K ^ 2 * L * (∫ x, ‖u x‖ ^ 2) := by
      intro γ
      rw [integral_add ((integrable_finsetSum _ (fun k _ => hcG γ k)).const_mul _)
        ((hcU γ).const_mul _), integral_const_mul, integral_const_mul,
        integral_finsetSum _ (fun k _ => hcG γ k)]
      have hd := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hdtransport γ k)
      rw [← Finset.mul_sum] at hd
      have hh1 := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2 * A ^ 2 * n by positivity)
      have hh2 := mul_le_mul_of_nonneg_left (htransport γ) (show 0 ≤ 2 * K ^ 2 by positivity)
      nlinarith only [hh1, hh2]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun γ _ => hterm γ)) (by positivity)).trans_eq
      (by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcΓ : (Fintype.card Γ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        field_simp)
  have hd := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hder j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hd
  have hF : 0 ≤ ∫ x, ‖u x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hG : 0 ≤ ∑ j : Fin n, ∫ x, ‖fderiv ℝ u x (coordinateDirection j)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  dsimp only
  nlinarith [mul_nonneg (show 0 ≤ 2 * A ^ 2 * (n : ℝ) ^ 2 * L by positivity) hF,
    mul_nonneg (show 0 ≤ L + 2 * K ^ 2 * n * L by positivity) hG]

theorem kp_cont_compact_h1_smooth_average_bound
    (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (Γ : Type*) [Group Γ] [Fintype Γ] (D : KPChartL2.Data n r Γ)
    (C : Set (E n)) (hC : IsCompact C) (hCchart : C ⊆ D.chart) :
    let μ := KPChartL2.weightedMeasure n D.chart D.weight
    ∃ (B : ℝ) (P : Lp (V r) 2 μ →L[ℂ] Lp (V r) 2 μ),
      1 ≤ B ∧
      (∀ f, ‖P f‖ ≤ ‖f‖) ∧
      (∀ f, P (P f) = P f) ∧
      Set.range P = KPChartL2.equivariantL2 n r Γ μ D.act D.cocycle ∧
      (∀ f, ∀ᵐ x ∂μ,
        (P f) x = KPChartL2.average n r Γ D.chart D.act D.cocycle f x) ∧
      ∀ (O : Set (E n)), IsOpen O → O ⊆ D.chart →
        (∀ (γ : Γ) (x : E n), x ∈ O → D.act γ x ∈ O) → closure O = C →
        ((∀ (u : E n → V r), ContDiff ℝ ∞ u → HasCompactSupport u →
            tsupport u ⊆ O →
          let v := KPChartL2.average n r Γ D.chart D.act D.cocycle u
          ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O ∧
          (∀ γ x, x ∈ D.chart → v (D.act γ x) = D.cocycle γ x (v x)) ∧
          ∃ (h0u : FiniteH0 Set.univ u
              (fun j x => fderiv ℝ u x (coordinateDirection j)))
            (h0v : FiniteH0 Set.univ v
              (fun j x => fderiv ℝ v x (coordinateDirection j)))
            (hu : MemLp u 2 μ) (hv : MemLp v 2 μ),
            H0 Set.univ v (fun j x => fderiv ℝ v x (coordinateDirection j)) h0v ≤
              B * H0 Set.univ u (fun j x => fderiv ℝ u x (coordinateDirection j)) h0u ∧
            hv.toLp v = P (hu.toLp u)) ∧
        (∀ (u u' : E n → V r),
          ContDiff ℝ ∞ u → HasCompactSupport u → tsupport u ⊆ O →
          ContDiff ℝ ∞ u' → HasCompactSupport u' → tsupport u' ⊆ O →
          let v := KPChartL2.average n r Γ D.chart D.act D.cocycle u
          let v' := KPChartL2.average n r Γ D.chart D.act D.cocycle u'
          ∃ (hu : MemLp u 2 μ) (hu' : MemLp u' 2 μ)
            (hv : MemLp v 2 μ) (hv' : MemLp v' 2 μ),
            ‖hv.toLp v - hv'.toLp v'‖ ≤ ‖hu.toLp u - hu'.toLp u'‖)) := by
  classical
  dsimp only
  obtain ⟨A, K, hA, hK, hb⟩ := exists_differential_bounds D C hC hCchart
  obtain ⟨L, hLp, hLt⟩ := integral_action_le_compact_weight D C hC hCchart
  have hL : 0 ≤ L := hLp.le
  have htransport : ∀ (O : Set (E n)),
      (∀ γ x, x ∈ O → D.act γ x ∈ O) → closure O = C →
      ∀ (γ : Γ) (f : E n → V r), Continuous f → HasCompactSupport f → tsupport f ⊆ C →
        (∫ x in C, ‖f (D.act γ x)‖ ^ 2) ≤ L * (∫ x, ‖f x‖ ^ 2) := by
    intro O hOinv hOC γ f hf hc hs
    apply hLt γ (fun x => ‖f x‖ ^ 2) (hf.norm.pow 2) (fun _ => sq_nonneg _)
    intro x hx
    apply hs
    apply subset_closure
    intro hz
    exact hx (by simp [hz])
  let T := L + 2 * K ^ 2 * n * L + 2 * A ^ 2 * n ^ 2 * L
  have hT : 0 ≤ T := by dsimp [T]; positivity
  obtain ⟨P, hPn, hPid, hPr, hPf⟩ :=
    (kp_cont_chart_equivariant_l2_projection n r hn hr Γ D).2
  refine ⟨max 1 (2 * Real.sqrt T), P, le_max_left _ _, hPn, hPid, hPr, hPf, ?_⟩
  intro O hO hOchart hOinv hOC
  constructor
  · intro u hu hc hs
    let v := KPChartL2.average n r Γ D.chart D.act D.cocycle u
    have hschart := hs.trans hOchart
    have hsuC : tsupport u ⊆ C := hs.trans (hOC ▸ subset_closure)
    have hav := kp_cont_chart_equivariant_average_smooth n r hn hr Γ D u hu.contDiffOn hc hschart
    have hvsO := tsupport_average_subset_invariant D u hc O hOchart hOinv hs
    have hv := contDiff_average hn hr D u hu hc hschart
    refine ⟨hv, hav.2.1, hvsO, hav.2.2.2, ?_⟩
    have h0u := finiteH0_smooth_compact u hu hc
    have h0v := finiteH0_smooth_compact v hv hav.2.1
    have hum := smooth_compact_weighted_memLp D u hu.continuous hc hschart
    have hvm := smooth_compact_weighted_memLp D v hv.continuous hav.2.1 hav.2.2.1
    refine ⟨h0u, h0v, hum, hvm, ?_, average_toLp_eq D P hPf u hum hvm⟩
    have hen := averaged_energy_bound hn hr D C hC hCchart A K L (by linarith) (by linarith)
      hL hb u hu hc hschart (hvsO.trans (hOC ▸ subset_closure))
      (fun γ => htransport O hOinv hOC γ u hu.continuous hc hsuC) (fun γ j => ?_)
    · exact (H0_bound_of_energy u v _ _ h0u h0v T hT hen).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by
          unfold H0 l2Norm
          exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    · have hder : Continuous (fun x => fderiv ℝ u x (coordinateDirection j)) :=
        (hu.continuous_fderiv (by simp)).clm_apply continuous_const
      have hcder : HasCompactSupport (fun x => fderiv ℝ u x (coordinateDirection j)) :=
        (hc.fderiv ℝ).comp_left (g := fun T : E n →L[ℝ] V r => T (coordinateDirection j)) rfl
      have hsder : tsupport (fun x => fderiv ℝ u x (coordinateDirection j)) ⊆ C :=
        (tsupport_comp_subset (g := fun T : E n →L[ℝ] V r => T (coordinateDirection j)) rfl
          (fderiv ℝ u)).trans
          ((tsupport_fderiv_subset ℝ).trans hsuC)
      exact htransport O hOinv hOC γ (fun x => fderiv ℝ u x (coordinateDirection j)) hder hcder hsder
  · intro u u' hu hc hs hu' hc' hs'
    exact averaged_projection_and_contraction hn hr D P hPn hPf u u' hu hc (hs.trans hOchart)
      hu' hc' (hs'.trans hOchart)

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Sobolev.WeakDerivatives.L2ClosednessAndUniqueness
section






noncomputable section

namespace DedekindZetaZeroFree.KPCompactInteriorH1

open MeasureTheory TopologicalSpace Filter
open scoped Topology ContDiff

private theorem locallyL2_of_memLp {n r : ℕ} {Ω : Opens (E n)}
    {f : E n → V r} (hf : MemLp f 2 (volume.restrict (Ω : Set (E n)))) :
    LocallyL2 Ω f := by
  refine ⟨hf.aestronglyMeasurable, fun L _ hL => ?_⟩
  exact hf.mono_measure (Measure.restrict_mono hL le_rfl)

private theorem locallyL2_component_integrable {n r : ℕ} {Ω : Opens (E n)}
    {f : E n → V r} (hf : LocallyL2 Ω f) (a : Fin r) :
    LocallyIntegrableOn (fun x => (f x) a) (Ω : Set (E n))
      (volume.restrict (Ω : Set (E n))) := by
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
  intro k hk hkc
  haveI : IsFiniteMeasure (volume.restrict k) :=
    isFiniteMeasure_restrict.2 hkc.measure_ne_top
  have hi := (EuclideanSpace.proj a : V r →L[ℂ] ℂ).integrable_comp
    ((hf.2 k hkc hk).integrable (by norm_num))
  show Integrable _ ((volume.restrict (Ω : Set (E n))).restrict k)
  rw [Measure.restrict_restrict hkc.measurableSet, Set.inter_eq_left.mpr hk]
  simpa only [Function.comp_apply, EuclideanSpace.coe_proj] using hi

private theorem partial_continuous {n : ℕ} {ψ : E n → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (j : Fin n) : Continuous (coordinatePartial j ψ) := by
  exact (hψ.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem partial_compact {n : ℕ} {ψ : E n → ℂ}
    (hψ : HasCompactSupport ψ) (j : Fin n) : HasCompactSupport (coordinatePartial j ψ) :=
  hψ.fderiv_apply ℝ (coordinateDirection j)

private theorem pairing_tendsto {n r : ℕ} (μ : Measure (E n))
    (fm : ℕ → E n → V r) (f : E n → V r)
    (hfm : ∀ m, MemLp (fm m) 2 μ) (hf : MemLp f 2 μ)
    (hlim : Tendsto (fun m => eLpNorm (fm m - f) 2 μ) atTop (𝓝 0))
    (ψ : E n → ℂ) (hψ : MemLp ψ 2 μ) (a : Fin r) :
    Tendsto (fun m => ∫ x, (fm m x) a * ψ x ∂μ) atTop
      (𝓝 (∫ x, (f x) a * ψ x ∂μ)) := by
  let P := (ContinuousLinearMap.mul ℂ ℂ).lpPairing μ 2 2
  let A := (EuclideanSpace.proj a : V r →L[ℂ] ℂ).compLpL 2 μ
  have ht : Tendsto (fun m => (hfm m).toLp (fm m)) atTop (𝓝 (hf.toLp f)) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    simpa only [Lp.edist_toLp_toLp] using hlim
  have heq : ∀ (u : E n → V r) (hu : MemLp u 2 μ),
      P (A (hu.toLp u)) (hψ.toLp ψ) = ∫ x, (u x) a * ψ x ∂μ := by
    intro u hu
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [(EuclideanSpace.proj a : V r →L[ℂ] ℂ).coeFn_compLpL (p := 2) (μ := μ) (hu.toLp u),
      hu.coeFn_toLp, hψ.coeFn_toLp] with x hx hu' hψ'
    change (A (hu.toLp u)) x = _ at hx
    simp only [ContinuousLinearMap.mul_apply', hx, hu', hψ', EuclideanSpace.coe_proj]
  have ht' := ((P.flip (hψ.toLp ψ)).continuous.tendsto _).comp
    (A.continuous.tendsto _ |>.comp ht)
  change Tendsto (fun m => P (A ((hfm m).toLp (fm m))) (hψ.toLp ψ))
    atTop (𝓝 (P (A (hf.toLp f)) (hψ.toLp ψ))) at ht'
  simpa only [heq] using ht'

theorem weakFirst_of_l2_limit {n r : ℕ} (Ω : Opens (E n))
    (fm : ℕ → E n → V r) (f : E n → V r)
    (gm : ℕ → Fin n → E n → V r) (q : Fin n → E n → V r)
    (hfm : ∀ m, MemLp (fm m) 2 (volume.restrict (Ω : Set (E n))))
    (hf : MemLp f 2 (volume.restrict (Ω : Set (E n))))
    (hgm : ∀ m j, MemLp (gm m j) 2 (volume.restrict (Ω : Set (E n))))
    (hq : ∀ j, MemLp (q j) 2 (volume.restrict (Ω : Set (E n))))
    (hweak : ∀ m, WeakFirst Ω (fm m) (gm m))
    (hf_limit : Tendsto
      (fun m => eLpNorm (fm m - f) 2 (volume.restrict (Ω : Set (E n))))
      atTop (𝓝 0))
    (hg_limit : ∀ j, Tendsto
      (fun m => eLpNorm (gm m j - q j) 2 (volume.restrict (Ω : Set (E n))))
      atTop (𝓝 0)) :
    WeakFirst Ω f q := by
  refine ⟨locallyL2_of_memLp hf, fun j => locallyL2_of_memLp (hq j), ?_⟩
  intro j ψ a
  have ht := pairing_tendsto (volume.restrict (Ω : Set (E n))) fm f hfm hf
    hf_limit (coordinatePartial j ψ)
    ((partial_continuous ψ.contDiff j).memLp_of_hasCompactSupport
      (partial_compact ψ.hasCompactSupport j)) a
  have ht' := (pairing_tendsto (volume.restrict (Ω : Set (E n)))
    (fun m => gm m j) (q j) (fun m => hgm m j) (hq j) (hg_limit j) ψ
    (ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport) a).neg
  exact tendsto_nhds_unique ht (ht'.congr' (Eventually.of_forall
    (fun m => ((hweak m).weak_identity j ψ a).symm)))

theorem WeakFirst.derivative_ae_eq {n r : ℕ} {Ω : Opens (E n)}
    {f : E n → V r} {q g : Fin n → E n → V r}
    (hq : WeakFirst Ω f q) (hg : WeakFirst Ω f g) :
    ∀ j, q j =ᵐ[volume.restrict (Ω : Set (E n))] g j := by
  intro j
  have hcomp : ∀ a : Fin r, ∀ᵐ x ∂volume.restrict (Ω : Set (E n)),
      (q j x) a = (g j x) a := by
    intro a
    have hqi := locallyL2_component_integrable (hq.derivative_locallyL2 j) a
    have hgi := locallyL2_component_integrable (hg.derivative_locallyL2 j) a
    have hz : ∀ᵐ x ∂volume.restrict (Ω : Set (E n)),
        x ∈ (Ω : Set (E n)) → (q j x) a - (g j x) a = 0 := by
      refine Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hqi.sub hgi) ?_
      intro φ hφ hφc hφs
      have hcast : ContDiff ℝ ∞ (fun x => (φ x : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp hφ
      have hsupp : tsupport (fun x => (φ x : ℂ)) = tsupport φ := by
        unfold tsupport
        congr 1
        ext x
        simp
      let ψ : TestFunction Ω ℂ ⊤ :=
        ⟨fun x => (φ x : ℂ), hcast, by change IsCompact _; rw [hsupp]; exact hφc,
          hsupp ▸ hφs⟩
      let ψR : TestFunction Ω ℝ ⊤ := ⟨φ, hφ, hφc, hφs⟩
      have heq : (∫ x in (Ω : Set (E n)), (q j x) a * ψ x) =
          ∫ x in (Ω : Set (E n)), (g j x) a * ψ x := by
        exact neg_injective ((hq.weak_identity j ψ a).symm.trans
          (hg.weak_identity j ψ a))
      have heq' : (∫ x in (Ω : Set (E n)), φ x • (q j x) a) =
          ∫ x in (Ω : Set (E n)), φ x • (g j x) a := by
        simpa only [show (fun x => ψ x) = (fun x => (φ x : ℂ)) from rfl,
          Complex.real_smul, mul_comm] using heq
      change (∫ x in (Ω : Set (E n)), ψR x • ((q j x) a - (g j x) a)) = 0
      simp only [smul_sub]
      rw [integral_sub (ψR.integrable_smul hqi) (ψR.integrable_smul hgi)]
      change (∫ x in (Ω : Set (E n)), φ x • (q j x) a) -
        (∫ x in (Ω : Set (E n)), φ x • (g j x) a) = 0
      rw [heq', sub_self]
    filter_upwards [hz, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    exact sub_eq_zero.mp (hx hxΩ)
  filter_upwards [Filter.eventually_all.mpr hcomp] with x hx
  ext a
  exact hx a

private theorem smooth_derivative_memLp {n r : ℕ} {u : E n → V r}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (j : Fin n)
    (S : Set (E n)) :
    MemLp (fun x => fderiv ℝ u x (coordinateDirection j)) 2 (volume.restrict S) := by
  exact ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hc.fderiv_apply ℝ (coordinateDirection j))

theorem weakFirst_smooth_compactSupport {n r : ℕ} (Ω : Opens (E n))
    (u : E n → V r) (hu : ContDiff ℝ ∞ u)
    (hu_compact : HasCompactSupport u)
    (hu_support : tsupport u ⊆ (Ω : Set (E n))) :
    WeakFirst Ω u (fun j x => fderiv ℝ u x (coordinateDirection j)) := by
  refine ⟨locallyL2_of_memLp (hu.continuous.memLp_of_hasCompactSupport hu_compact),
    fun j => locallyL2_of_memLp (smooth_derivative_memLp hu hu_compact j _), ?_⟩
  intro j ψ a
  let ua : E n → ℂ := fun x => (u x) a
  have hua : ContDiff ℝ ∞ ua :=
    (EuclideanSpace.proj a : V r →L[ℂ] ℂ).restrictScalars ℝ |>.contDiff.comp hu
  have huac : HasCompactSupport ua :=
    hu_compact.comp_left (show (EuclideanSpace.proj a : V r →L[ℂ] ℂ) 0 = 0 by simp)
  have hdua : ∀ x, fderiv ℝ ua x (coordinateDirection j) =
      (fderiv ℝ u x (coordinateDirection j)) a := by
    intro x
    have hh := ((EuclideanSpace.proj a : V r →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp x
      ((hu.differentiable (by simp)).differentiableAt.hasFDerivAt)
    exact congrArg (fun T => T (coordinateDirection j)) hh.fderiv
  have hduac : HasCompactSupport (fun x => fderiv ℝ ua x (coordinateDirection j)) :=
    huac.fderiv_apply ℝ (coordinateDirection j)
  have hdu : Continuous (fun x => fderiv ℝ ua x (coordinateDirection j)) :=
    (hua.continuous_fderiv (by simp)).clm_apply continuous_const
  have hp := partial_continuous ψ.contDiff j
  have hpc := partial_compact ψ.hasCompactSupport j
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (E n))) (v := coordinateDirection j)
    ((hdu.mul ψ.continuous).integrable_of_hasCompactSupport hduac.mul_right)
    ((hua.continuous.mul hp).integrable_of_hasCompactSupport huac.mul_right)
    ((hua.continuous.mul ψ.continuous).integrable_of_hasCompactSupport huac.mul_right)
    (fun x _ => (hua.differentiable (by simp)).differentiableAt)
    (fun x _ => (ψ.contDiff.differentiable (by simp)).differentiableAt)
  have hleft : (∫ x in (Ω : Set (E n)), ua x * coordinatePartial j ψ x) =
      ∫ x, ua x * coordinatePartial j ψ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : ua x = 0 := image_eq_zero_of_notMem_tsupport
      (fun hh => hx (hu_support ((tsupport_comp_subset
        (g := (EuclideanSpace.proj a : V r →L[ℂ] ℂ)) (by simp) u) hh)))
    simp [hz]
  have hright : (∫ x in (Ω : Set (E n)), fderiv ℝ ua x (coordinateDirection j) * ψ x) =
      ∫ x, fderiv ℝ ua x (coordinateDirection j) * ψ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : ψ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun hh => hx (ψ.tsupport_subset hh))
    simp [hz]
  change (∫ x in (Ω : Set (E n)), ua x * coordinatePartial j ψ x) = _
  simp_rw [← hdua]
  rw [hleft, hright]
  exact hibp

theorem weakFirst_of_smooth_compactSupport_l2_limit {n r : ℕ}
    (Ω : Opens (E n)) (fm : ℕ → E n → V r) (f : E n → V r)
    (q : Fin n → E n → V r)
    (hfm_smooth : ∀ m, ContDiff ℝ ∞ (fm m))
    (hfm_compact : ∀ m, HasCompactSupport (fm m))
    (hfm_support : ∀ m, tsupport (fm m) ⊆ (Ω : Set (E n)))
    (hf : MemLp f 2 (volume.restrict (Ω : Set (E n))))
    (hq : ∀ j, MemLp (q j) 2 (volume.restrict (Ω : Set (E n))))
    (hf_limit : Tendsto
      (fun m => eLpNorm (fm m - f) 2 (volume.restrict (Ω : Set (E n))))
      atTop (𝓝 0))
    (hg_limit : ∀ j, Tendsto
      (fun m => eLpNorm
        ((fun x => fderiv ℝ (fm m) x (coordinateDirection j)) - q j)
        2 (volume.restrict (Ω : Set (E n)))) atTop (𝓝 0)) :
    WeakFirst Ω f q := by
  apply weakFirst_of_l2_limit Ω fm f
    (fun m j x => fderiv ℝ (fm m) x (coordinateDirection j)) q
    (fun m => (hfm_smooth m).continuous.memLp_of_hasCompactSupport (hfm_compact m)) hf
    (fun m j => smooth_derivative_memLp (hfm_smooth m) (hfm_compact m) j _) hq
    (fun m => weakFirst_smooth_compactSupport Ω (fm m) (hfm_smooth m)
      (hfm_compact m) (hfm_support m)) hf_limit hg_limit

end DedekindZetaZeroFree.KPCompactInteriorH1

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.HolomorphicFunctions.SmoothFamilies.SpatialCauchyDifferentiation
section






set_option maxHeartbeats 800000
noncomputable section
namespace DedekindZetaZeroFree.KPContLocalHolomorphyUpgrade.CauchyAssembly.ContourLift
open KPContLocalNorm MeasureTheory Filter Set
open scoped Topology

 def assemble {n : ℕ} (v : Fin n → ℂ) : Space n →L[ℝ] ℂ :=
  ∑ i, (EuclideanSpace.proj i).smulRight (v i)

private lemma assemble_deriv {n : ℕ} (u : Space n → ℂ) (x : Space n) :
    fderiv ℝ u x = assemble (fun i => coordinateDerivativeList [i] u x) := by
  classical
  apply ContinuousLinearMap.ext
  intro y
  have he : y = ∑ i : Fin n, y i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [PiLp.single_apply, Pi.single_apply]
  rw [he]
  simp [assemble, coordinateDerivativeList, map_sum, PiLp.single_apply]

private lemma list_index {n : ℕ} (l : List (Fin n)) :
    ∃ m, ∃ α : MultiIndex n m, l.Perm α.directions := by
  classical
  let m := ∑ i : Fin n, l.count i
  let α : MultiIndex n m := ⟨fun i => ⟨l.count i, by
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (l.count j)) (Finset.mem_univ i)
    dsimp [m]; omega⟩, by simp [m]⟩
  refine ⟨m, α, List.perm_iff_count.mpr ?_⟩
  intro i
  rw [MultiIndex.directions, List.count_flatMap,
    ← List.sum_toFinset _ (List.nodup_finRange n)]
  simp [α, Function.comp_def, List.count_replicate]

private lemma list_sub {n : ℕ} (B : LocalBall n) (u v : Space n → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u B.carrier)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v B.carrier) (l : List (Fin n)) :
    EqOn (coordinateDerivativeList l (fun y => u y - v y))
      (fun y => coordinateDerivativeList l u y - coordinateDerivativeList l v y) B.carrier := by
  induction l with
  | nil => intro x hx; rfl
  | cons i l ih =>
    intro x hx
    have he := (eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx) ih).fderiv_eq (𝕜 := ℝ)
    have hd (w : Space n → ℂ) (hw : ContDiffOn ℝ (⊤ : ℕ∞) w B.carrier) :=
      ((WeakJets.Raw.coordinateDerivativeList_smooth_on l hw).differentiableOn (by simp)).differentiableAt
        (Metric.isOpen_ball.mem_nhds hx)
    simp only [coordinateDerivativeList]
    rw [he]
    exact congrArg (fun L : Space n →L[ℝ] ℂ => L (EuclideanSpace.single i 1))
      (fderiv_sub (hd u hu) (hd v hv))

private lemma list_family_continuous {n : ℕ} (B : LocalBall n)
    (O : Set ℂ) (f : ℂ → Space n → ℂ)
    (hf : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (f z) B.carrier)
    (hj : Raw.JetContinuousOn B f O)
    (K : Set (Space n)) (hK : IsCompact K) (hKB : K ⊆ B.carrier)
    (l : List (Fin n)) :
    Continuous (fun z : O => (⟨fun x : K => coordinateDerivativeList l (f z) x,
      ((WeakJets.Raw.coordinateDerivativeList_smooth_on l (hf z z.property)).continuousOn.mono hKB).restrict⟩ : C(K, ℂ))) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨m, α, hp⟩ := list_index l
  apply Metric.continuous_iff.mpr
  intro z₀ ε hε
  obtain ⟨δ, hδ, hb⟩ := hj z₀ z₀.property K hK hKB m ε hε
  refine ⟨δ, hδ, ?_⟩
  intro z hz
  rw [dist_eq_norm]
  apply (ContinuousMap.norm_lt_iff _ hε).mpr
  intro x
  change ‖coordinateDerivativeList l (f z) x - coordinateDerivativeList l (f z₀) x‖ < ε
  have he := list_sub B _ _ (hf z z.property) (hf z₀ z₀.property) l (hKB x.property)
  dsimp only at he
  rw [← he]
  rw [WeakJets.Raw.coordinateDerivativeList_perm_on hp
    ((hf z z.property).sub (hf z₀ z₀.property)) (hKB x.property)]
  exact hb z z.property hz α x

private lemma joint_list {n : ℕ} (B : LocalBall n) (O : Set ℂ)
    (f : ℂ → Space n → ℂ)
    (hf : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (f z) B.carrier)
    (hj : Raw.JetContinuousOn B f O) (K : Set (Space n))
    (hK : IsCompact K) (hKB : K ⊆ B.carrier) (l : List (Fin n))
    (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hc : Metric.closedBall c ρ ⊆ O) :
    Continuous (fun p : K × ℝ => coordinateDerivativeList l (f (circleMap c ρ p.2)) p.1) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hz : ∀ t, circleMap c ρ t ∈ O := fun t =>
    hc (Metric.sphere_subset_closedBall (circleMap_mem_sphere c hρ.le t))
  have hh := (list_family_continuous B O f hf hj K hK hKB l).comp
    ((continuous_circleMap c ρ).subtype_mk hz)
  exact continuous_eval.comp ((hh.comp continuous_snd).prodMk continuous_fst)

private lemma compact_integral_deriv {n : ℕ} (B : LocalBall n)
    (g : List (Fin n) → Space n → ℝ → ℂ)
    (hs : ∀ l t, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g l x t) B.carrier)
    (hd : ∀ l i x t, x ∈ B.carrier →
      fderiv ℝ (fun y => g l y t) x (EuclideanSpace.single i 1) = g (i :: l) x t)
    (hj : ∀ K : Set (Space n), IsCompact K → K ⊆ B.carrier →
      ∀ l, Continuous (fun p : K × ℝ => g l p.1 p.2))
    (l : List (Fin n)) {x : Space n} (hx : x ∈ B.carrier) :
    HasFDerivAt (fun x => ∫ t in Icc 0 (2 * Real.pi), g l x t)
      (assemble (fun i => ∫ t in Icc 0 (2 * Real.pi), g (i :: l) x t)) x := by
  classical
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hx)
  let K := Metric.closedBall x (r / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKB : K ⊆ B.carrier := fun y hy => hrB (Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hy).trans_lt (by linarith)))
  have hxK : x ∈ K := Metric.mem_closedBall_self (by positivity)
  let g' : Space n → ℝ → Space n →L[ℝ] ℂ := fun y t => assemble (fun i => g (i :: l) y t)
  have hc' : Continuous (fun p : K × ℝ => g' p.1 p.2) := by
    apply continuous_finsetSum
    intro i _
    exact (ContinuousLinearMap.smulRightL ℝ (Space n) ℂ (EuclideanSpace.proj i)).continuous.comp
      (hj K hK hKB (i :: l))
  obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_Icc : IsCompact (Icc (0 : ℝ) (2 * Real.pi)))).exists_bound_of_continuousOn hc'.continuousOn
  let μ := volume.restrict (Icc (0 : ℝ) (2 * Real.pi))
  have hcont (k : List (Fin n)) (y : Space n) (hy : y ∈ K) : Continuous (g k y) :=
    (hj K hK hKB k).comp ((continuous_const (y := (⟨y, hy⟩ : K))).prodMk continuous_id)
  have hi' : Integrable (g' x) μ :=
    (hc'.comp ((continuous_const (y := (⟨x, hxK⟩ : K))).prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
  have HH := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ) (F := g l) (F' := g') (s := K) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds x (by positivity))
    (by filter_upwards [Metric.closedBall_mem_nhds x (show 0 < r / 2 by positivity)] with y hy
        exact (hcont l y hy).aestronglyMeasurable)
    ((hcont l x hxK).continuousOn.integrableOn_compact isCompact_Icc)
    hi'.aestronglyMeasurable
    (by
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun t ht y hy => hC (⟨y, hy⟩, t) ⟨mem_univ _, ht⟩)
    (integrable_const C)
    (Eventually.of_forall fun t y hy => by
      have hh := ((hs l t).differentiableOn (by simp)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hKB hy))
      convert hh.hasFDerivAt using 1
      rw [assemble_deriv]
      change assemble (fun i => g (i :: l) y t) = assemble _
      congr 1
      funext i
      exact (hd l i y t (hKB hy)).symm)
  have he : (∫ t, g' x t ∂μ) = assemble (fun i => ∫ t, g (i :: l) x t ∂μ) := by
    simp only [g', assemble]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      exact (ContinuousLinearMap.smulRightL ℝ (Space n) ℂ (EuclideanSpace.proj i)).integral_comp_comm
        ((hcont (i :: l) x hxK).continuousOn.integrableOn_compact isCompact_Icc)
    · intro i _
      exact (ContinuousLinearMap.smulRightL ℝ (Space n) ℂ (EuclideanSpace.proj i)).integrable_comp
        ((hcont (i :: l) x hxK).continuousOn.integrableOn_compact isCompact_Icc)
  exact he ▸ HH

theorem coefficient_smooth_and_derivatives {n : ℕ} (B : LocalBall n)
    (O : Set ℂ) (f : ℂ → Space n → ℂ)
    (hf : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (f z) B.carrier)
    (hjets : Raw.JetContinuousOn B f O)
    (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hclosed : Metric.closedBall c ρ ⊆ O)
    (j : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (cauchyPowerSeries (fun z => f z x) c ρ j) (fun _ => (1 : ℂ)))
      B.carrier ∧
    ∀ (m : ℕ) (α : MultiIndex n m),
      Set.EqOn
        (coordinateDerivative α
          (fun x => (cauchyPowerSeries (fun z => f z x) c ρ j) (fun _ => (1 : ℂ))))
        (fun x => (cauchyPowerSeries (fun z => coordinateDerivative α (f z) x)
          c ρ j) (fun _ => (1 : ℂ))) B.carrier := by
  classical
  have hz (t : ℝ) : circleMap c ρ t ∈ O :=
    hclosed (Metric.sphere_subset_closedBall (circleMap_mem_sphere c hρ.le t))
  have hn (t : ℝ) : circleMap c ρ t - c ≠ 0 := by
    have hh := circleMap_mem_sphere c hρ.le t
    rw [Metric.mem_sphere, dist_eq_norm] at hh
    intro he
    rw [he, norm_zero] at hh
    linarith
  let k : ℝ → ℂ := fun t => (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    deriv (circleMap c ρ) t * (circleMap c ρ t - c)⁻¹ ^ j * (circleMap c ρ t - c)⁻¹
  have hk : Continuous k := by
    dsimp [k]
    apply Continuous.mul
    · apply Continuous.mul
      · exact continuous_const.mul (by
        change Continuous (fun t => deriv (circleMap c ρ) t)
        simp only [deriv_circleMap]
        exact (continuous_circleMap 0 ρ).mul continuous_const)
      · exact (((continuous_circleMap c ρ).sub continuous_const).inv₀ hn).pow j
    · exact ((continuous_circleMap c ρ).sub continuous_const).inv₀ hn
  let g : List (Fin n) → Space n → ℝ → ℂ := fun l x t =>
    k t * coordinateDerivativeList l (f (circleMap c ρ t)) x
  let J : List (Fin n) → Space n → ℂ := fun l x => ∫ t in Icc 0 (2 * Real.pi), g l x t
  have hs (l : List (Fin n)) (t : ℝ) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g l x t) B.carrier :=
    contDiffOn_const.mul (WeakJets.Raw.coordinateDerivativeList_smooth_on l (hf _ (hz t)))
  have hd (l : List (Fin n)) (i : Fin n) (x : Space n) (t : ℝ) (hx : x ∈ B.carrier) :
      fderiv ℝ (fun y => g l y t) x (EuclideanSpace.single i 1) = g (i :: l) x t := by
    have hh := ((WeakJets.Raw.coordinateDerivativeList_smooth_on l (hf _ (hz t))).differentiableOn
      (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hx)
    have he := (hh.hasFDerivAt.const_smul (k t)).fderiv
    exact congrArg (fun L : Space n →L[ℝ] ℂ => L (EuclideanSpace.single i 1)) he
  have hj (K : Set (Space n)) (hK : IsCompact K) (hKB : K ⊆ B.carrier) (l : List (Fin n)) :
      Continuous (fun p : K × ℝ => g l p.1 p.2) :=
    (hk.comp continuous_snd).mul (joint_list B O f hf hjets K hK hKB l c ρ hρ hclosed)
  have hJd (l : List (Fin n)) (x : Space n) (hx : x ∈ B.carrier) :
      HasFDerivAt (J l) (assemble (fun i => J (i :: l) x)) x :=
    compact_integral_deriv B g hs hd hj l hx
  have hJs (m : ℕ) (l : List (Fin n)) : ContDiffOn ℝ m (J l) B.carrier := by
    induction m generalizing l with
    | zero =>
      exact contDiffOn_zero.mpr (fun x hx => (hJd l x hx).differentiableAt.continuousAt.continuousWithinAt)
    | succ m ih =>
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by simp,
        contDiffOn_succ_iff_fderiv_of_isOpen (show IsOpen B.carrier from Metric.isOpen_ball)]
      refine ⟨fun x hx => (hJd l x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      have hh : ContDiffOn ℝ m (fun x => assemble (fun i => J (i :: l) x)) B.carrier := by
        apply ContDiffOn.sum
        intro i _
        exact (ContinuousLinearMap.smulRightL ℝ (Space n) ℂ (EuclideanSpace.proj i)).contDiff.comp_contDiffOn (ih (i :: l))
      exact hh.congr (fun x hx => (hJd l x hx).fderiv)
  have hJe (l : List (Fin n)) : EqOn (coordinateDerivativeList l (J [])) (J l) B.carrier := by
    induction l with
    | nil => intro x hx; rfl
    | cons i l ih =>
      intro x hx
      have he := (eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx) ih).fderiv_eq (𝕜 := ℝ)
      simp only [coordinateDerivativeList]
      rw [he, (hJd l x hx).fderiv]
      simp [assemble, PiLp.single_apply, Pi.single_apply]
  have hformula (l : List (Fin n)) (x : Space n) :
      (cauchyPowerSeries (fun z => coordinateDerivativeList l (f z) x) c ρ j) (fun _ => (1 : ℂ)) = J l x := by
    rw [cauchyPowerSeries_apply, circleIntegral_def_Icc]
    simp only [one_div, smul_eq_mul, J, g, k]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by ring
  have hzero : (fun x => (cauchyPowerSeries (fun z => f z x) c ρ j) (fun _ => (1 : ℂ))) = J [] := by
    funext x
    exact hformula [] x
  rw [hzero]
  refine ⟨contDiffOn_infty.mpr (fun m => hJs m []), ?_⟩
  intro m α x hx
  exact (hJe α.directions hx).trans (hformula α.directions x).symm
end DedekindZetaZeroFree.KPContLocalHolomorphyUpgrade.CauchyAssembly.ContourLift

end

end
