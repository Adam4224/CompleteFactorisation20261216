-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0456

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Analysis.Sobolev.WeakDerivatives.MultiIndexLeibnizRule
section






noncomputable section
namespace DedekindZetaZeroFree.WeakJets.Raw
open MeasureTheory KPContLocalNorm
open scoped Topology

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

 theorem list_tsupport_subset {n : ℕ} (l : List (Fin n))
    (f : Space n → ℂ) : tsupport (coordinateDerivativeList l f) ⊆ tsupport f := by
  induction l with
  | nil => exact Set.Subset.rfl
  | cons i l ih =>
    exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans ih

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
      (list_tsupport_subset _ _),
    (list_tsupport_subset _ _).trans φ.tsupport_subset⟩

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

theorem counts_zero {n k : ℕ} :
    counts (KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex n k) = 0 := rfl

theorem counts_injective {n k : ℕ} :
    Function.Injective (counts (n := n) (k := k)) := by
  intro α β h
  apply Subtype.ext
  funext i
  apply Fin.ext
  exact congrFun h i

theorem below_zero {n r : ℕ} :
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

theorem coefficientJet_zero {n : ℕ} (f : Space n → ℂ) :
    coefficientJet (0 : Counts n) f = f := by
  have hl : (List.finRange n).flatMap (fun _ => ([] : List (Fin n))) = [] := by
    simp
  simp [coefficientJet, hl, coordinateDerivativeList]

theorem jet_index {n k : ℕ} {B : LocalBall n}
    (u : IntegerSobolev B k) (α : MultiIndex n k) :
    jet u (counts α) = u.derivatives α := by
  have hi : indexOfCounts (counts α) α.property = α := by
    apply counts_injective
    rfl
  have ha : (∑ i, counts α i) ≤ k := α.property
  rw [jet, dif_pos ha, hi]

theorem jet_zero {n k : ℕ} {B : LocalBall n} (u : IntegerSobolev B k) :
    jet u (0 : Counts n) = KPContLocalEnergy.SobolevEnergyEstimates.Raw.value u := by
  rw [← counts_zero]
  exact jet_index u _

theorem zero_degree {n r : ℕ} :
    (KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex n r).degree = 0 := by
  simp [MultiIndex.degree, KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex]

 theorem local_mul_smooth {n : ℕ} {B : LocalBall n}
    {a : Space n → ℂ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a B.carrier)
    (φ : TestFunction B.toOpens ℂ ⊤) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => a x * φ x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport (fun y => φ y)
  · exact ((ha x (φ.tsupport_subset hx)).contDiffAt (Metric.isOpen_ball.mem_nhds (φ.tsupport_subset hx))).mul φ.contDiff.contDiffAt
  · have he : (fun y => a y * φ y) =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
      filter_upwards [(isClosed_tsupport (f := fun y => φ y)).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq he
 def localProductTest {n : ℕ} {B : LocalBall n}
    {a : Space n → ℂ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a B.carrier)
    (φ : TestFunction B.toOpens ℂ ⊤) : TestFunction B.toOpens ℂ ⊤ :=
  ⟨fun x => a x * φ x, local_mul_smooth ha φ,
    φ.hasCompactSupport.mul_left, (tsupport_mul_subset_right (f := a) (g := fun x => φ x)).trans φ.tsupport_subset⟩

private theorem local_partial_smooth {n : ℕ} {B : LocalBall n}
    {a : Space n → ℂ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a B.carrier) (i : Fin n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coordinateDerivativeList [i] a) B.carrier := by
  exact ((contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball).mp ha).2.clm_apply contDiffOn_const

private theorem localTest_integrable {n : ℕ} {B : LocalBall n}
    {a : Space n → ℂ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a B.carrier)
    (φ : TestFunction B.toOpens ℂ ⊤) (v : BallL2 B) :
    Integrable (fun x => v x * (a x * φ x)) (volume.restrict B.carrier) := by
  exact (Lp.memLp v).integrable_mul ((localProductTest ha φ).continuous.memLp_of_hasCompactSupport
    (p := 2) (localProductTest ha φ).hasCompactSupport |>.restrict _)

private theorem counts_first {n : ℕ} (i : Fin n) :
    counts (KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex i) = unitCount i := by
  classical
  funext j
  by_cases hji : j = i <;> simp [counts, KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex, unitCount, hji]

private theorem first_dirs {n : ℕ} (i : Fin n) : (KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex i).directions = [i] := by
  classical
  simp only [MultiIndex.directions, KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex, apply_ite Fin.val, Fin.val_one,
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

 def firstDerivativeTest {n : ℕ} {B : LocalBall n}
    (i : Fin n) (φ : TestFunction B.toOpens ℂ ⊤) : TestFunction B.toOpens ℂ ⊤ :=
  TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ
private theorem firstDerivativeTest_eq {n : ℕ} {B : LocalBall n}
    (i : Fin n) (φ : TestFunction B.toOpens ℂ ⊤) :
    (fun x => firstDerivativeTest i φ x) = coordinateDerivativeList [i] (fun x => φ x) := by
  funext x
  rw [firstDerivativeTest, TestFunction.lineDerivCLM_eq_fderivCLM]
  rw [TestFunction.fderivCLM_apply_of_le _ (by simp)]
  rfl

theorem weak_product_rule_first {n k : ℕ} {B : LocalBall n}
    (u : IntegerSobolev B k) (γ : Counts n) (i : Fin n)
    (hγ : (∑ j, (γ + unitCount i) j) ≤ k)
    {a : Space n → ℂ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a B.carrier)
    (φ : TestFunction B.toOpens ℂ ⊤) :
    (∫ x in B.carrier, a x * jet u γ x * coordinateDerivativeList [i] (fun y => φ y) x) =
      -(∫ x in B.carrier,
        (coordinateDerivativeList [i] a x * jet u γ x +
          a x * jet u (γ + unitCount i) x) * φ x) := by
  have hbase : (∑ j, γ j) ≤ k := (Finset.sum_le_sum (fun j _ => Nat.le_add_right _ _)).trans hγ
  let A := indexOfCounts γ hbase
  have hA : counts A = γ := rfl
  have hw := jet_weak_derivative u A (KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex i)
    hbase (by simpa only [counts_first, hA] using hγ) (localProductTest ha φ)
  have hdeg : (KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex i).degree = 1 := by
    simp only [MultiIndex.degree, KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex, apply_ite Fin.val, Fin.val_one, Fin.val_zero]
    simp
  simp only [hA, counts_first, coordinateDerivative, first_dirs, hdeg, pow_one] at hw
  have hd (x : Space n) (hx : x ∈ B.carrier) :
      coordinateDerivativeList [i] (fun y => localProductTest ha φ y) x =
        coordinateDerivativeList [i] a x * φ x +
          a x * coordinateDerivativeList [i] (fun y => φ y) x := by
    change (fderiv ℝ (fun y => a y * φ y) x) (EuclideanSpace.single i 1) = _
    rw [fderiv_fun_mul (((ha x hx).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp))
      (φ.contDiff.differentiable (by simp)).differentiableAt]
    simp only [coordinateDerivativeList, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hexpand : (∫ x in B.carrier, jet u γ x *
      coordinateDerivativeList [i] (fun y => localProductTest ha φ y) x) =
      (∫ x in B.carrier, jet u γ x * (coordinateDerivativeList [i] a x * φ x)) +
        (∫ x in B.carrier, jet u γ x * (a x * coordinateDerivativeList [i] (fun y => φ y) x)) := by
    have h2 := localTest_integrable ha (firstDerivativeTest i φ) (jet u γ)
    simp only [firstDerivativeTest_eq] at h2
    rw [← integral_add (localTest_integrable (local_partial_smooth ha i) φ _) h2]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    rw [hd x hx]
    ring
  rw [hexpand] at hw
  have hleft : (∫ x in B.carrier, a x * jet u γ x * coordinateDerivativeList [i] (fun y => φ y) x) =
      ∫ x in B.carrier, jet u γ x * (a x * coordinateDerivativeList [i] (fun y => φ y) x) := by
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  have hright : (∫ x in B.carrier,
      (coordinateDerivativeList [i] a x * jet u γ x + a x * jet u (γ + unitCount i) x) * φ x) =
      (∫ x in B.carrier, jet u γ x * (coordinateDerivativeList [i] a x * φ x)) +
        (∫ x in B.carrier, jet u (γ + unitCount i) x * (a x * φ x)) := by
    rw [← integral_add (localTest_integrable (local_partial_smooth ha i) φ _)
      (localTest_integrable ha φ _)]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  change _ = -1 * (∫ x in B.carrier, jet u (γ + unitCount i) x * (a x * φ x)) at hw
  rw [hleft, hright]
  linear_combination hw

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

def WeakProductRule {n : ℕ} (B : LocalBall n) (k : ℕ) : Prop :=
  ∀ (u : IntegerSobolev B k) (γ : Counts n) (r : ℕ) (α : MultiIndex n r),
    (∑ i, (γ + counts α) i) ≤ k →
    ∀ (a : Space n → ℂ), ContDiffOn ℝ (⊤ : ℕ∞) a B.carrier →
    ∀ (φ : TestFunction B.toOpens ℂ ⊤),
    (∫ x in B.carrier, a x * jet u γ x * coordinateDerivative α (fun y => φ y) x) =
      (-1 : ℂ) ^ α.degree *
        (∫ x in B.carrier,
          (∑ β ∈ Finset.univ.filter (fun β : MultiIndex n r =>
              ∀ i, counts β i ≤ counts α i),
            (multiChoose α β : ℂ) * coefficientJet (counts β) a x *
              jet u (γ + counts α - counts β) x) * φ x)

theorem weak_product_rule_zero_degree {n k r : ℕ} {B : LocalBall n}
    (u : IntegerSobolev B k) (γ : Counts n) (α : MultiIndex n r)
    (hα : α.degree = 0) (a : Space n → ℂ)
    (φ : TestFunction B.toOpens ℂ ⊤) :
    (∫ x in B.carrier, a x * jet u γ x * coordinateDerivative α (fun y => φ y) x) =
      (-1 : ℂ) ^ α.degree *
        (∫ x in B.carrier,
          (∑ β ∈ Finset.univ.filter (fun β : MultiIndex n r =>
              ∀ i, counts β i ≤ counts α i),
            (multiChoose α β : ℂ) * coefficientJet (counts β) a x *
              jet u (γ + counts α - counts β) x) * φ x) := by
  have hz : counts α = 0 := by
    funext i
    have hi : counts α i ≤ ∑ j, counts α j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (counts α j)) (Finset.mem_univ i)
    change counts α i = 0
    change (∑ j, counts α j) = 0 at hα
    omega
  have hidx : α = KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex n r :=
    counts_injective (hz.trans counts_zero.symm)
  subst α
  classical
  have hb : Finset.univ.filter (fun β : MultiIndex n r =>
      ∀ i, counts β i ≤ counts (KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex n r) i) =
      {KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex n r} := below_zero
  rw [hb]
  simp only [Finset.sum_singleton, zero_degree, pow_zero, one_mul,
    multiChoose, counts_zero, Pi.zero_apply, Nat.choose_zero_right, Finset.prod_const_one,
    Nat.cast_one, coefficientJet_zero, add_zero, sub_zero]
  have hd : coordinateDerivative (KPContLocalEnergy.SobolevEnergyEstimates.Raw.zeroIndex n r)
      (fun y => φ y) = fun y => φ y := by
    change coefficientJet (0 : Counts n) (fun y => φ y) = fun y => φ y
    exact coefficientJet_zero _
  have hs : γ - 0 = γ := by funext i; exact Nat.sub_zero _
  rw [hd, hs]

theorem coordinateDerivativeList_smooth_on {n : ℕ} {B : LocalBall n}
    (l : List (Fin n)) {a : Space n → ℂ}
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a B.carrier) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coordinateDerivativeList l a) B.carrier := by
  induction l with
  | nil => exact ha
  | cons i l ih => exact local_partial_smooth ih i

theorem coordinateDerivativeList_congr_on {n : ℕ} {B : LocalBall n}
    (l : List (Fin n)) {a b : Space n → ℂ} (hab : Set.EqOn a b B.carrier) :
    Set.EqOn (coordinateDerivativeList l a) (coordinateDerivativeList l b) B.carrier := by
  induction l with
  | nil => exact hab
  | cons i l ih =>
      intro x hx
      change fderiv ℝ (coordinateDerivativeList l a) x (EuclideanSpace.single i 1) =
        fderiv ℝ (coordinateDerivativeList l b) x (EuclideanSpace.single i 1)
      have he : coordinateDerivativeList l a =ᶠ[𝓝 x] coordinateDerivativeList l b :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx) ih
      rw [he.fderiv_eq]

theorem coordinateDerivativeList_perm_on {n : ℕ} {B : LocalBall n}
    {l k : List (Fin n)} (hp : l.Perm k) {a : Space n → ℂ}
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a B.carrier) :
    Set.EqOn (coordinateDerivativeList l a) (coordinateDerivativeList k a) B.carrier := by
  induction hp with
  | nil => intro x hx; rfl
  | cons i hp ih => exact coordinateDerivativeList_congr_on [i] ih
  | swap i j l =>
      have hs := coordinateDerivativeList_smooth_on l ha
      intro x hx
      simp only [coordinateDerivativeList]
      have ht := (hs x hx).contDiffAt (Metric.isOpen_ball.mem_nhds hx)
      have hd : DifferentiableAt ℝ (fderiv ℝ (coordinateDerivativeList l a)) x :=
        (ht.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiableAt (by norm_num)
      simpa [fderiv_clm_apply hd (differentiableAt_const _)] using
        (ht.isSymmSndFDerivAt (by simp)).eq
          (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  | trans hp hq ih ij => exact ih.trans ij

theorem coefficientJet_smooth_on {n : ℕ} {B : LocalBall n}
    (γ : Counts n) {a : Space n → ℂ}
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a B.carrier) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coefficientJet γ a) B.carrier :=
  coordinateDerivativeList_smooth_on _ ha

theorem jet_localTest_integrable {n : ℕ} {B : LocalBall n}
    {a : Space n → ℂ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a B.carrier)
    (φ : TestFunction B.toOpens ℂ ⊤) (v : BallL2 B) :
    Integrable (fun x => a x * v x * φ x) (volume.restrict B.carrier) := by
  simpa only [mul_assoc, mul_comm (a _) (v _)] using localTest_integrable ha φ v

theorem smooth_jet_test_integrable {n k : ℕ} {B : LocalBall n}
    (u : IntegerSobolev B k) (γ : Counts n) {a : Space n → ℂ}
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a B.carrier)
    (φ : TestFunction B.toOpens ℂ ⊤) :
    Integrable (fun x => a x * jet u γ x * φ x) (volume.restrict B.carrier) := by
  simpa only [mul_assoc, mul_comm (a _) (jet u γ _)] using
    localTest_integrable ha φ (jet u γ)

def coordinateDerivativeTest {n r : ℕ} {B : LocalBall n}
    (α : MultiIndex n r) (φ : TestFunction B.toOpens ℂ ⊤) :
    TestFunction B.toOpens ℂ ⊤ := derivativeTest α φ

@[simp] theorem coordinateDerivativeTest_apply {n r : ℕ} {B : LocalBall n}
    (α : MultiIndex n r) (φ : TestFunction B.toOpens ℂ ⊤) (x : Space n) :
    coordinateDerivativeTest α φ x = coordinateDerivative α (fun y => φ y) x := rfl

def conjugateTest {n : ℕ} {B : LocalBall n} (φ : TestFunction B.toOpens ℂ ⊤) :
    TestFunction B.toOpens ℂ ⊤ := by
  have hs : tsupport (fun x => star (φ x)) = tsupport (fun x => φ x) := by
    unfold tsupport
    congr 1
    ext x
    simp
  exact ⟨fun x => star (φ x), (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp φ.contDiff,
    by change IsCompact _; rw [hs]; exact φ.hasCompactSupport,
    hs ▸ φ.tsupport_subset⟩

@[simp] theorem conjugateTest_apply {n : ℕ} {B : LocalBall n}
    (φ : TestFunction B.toOpens ℂ ⊤) (x : Space n) : conjugateTest φ x = star (φ x) := rfl

theorem coordinateDerivative_comm_first {n r : ℕ} (α : MultiIndex n r)
    (i : Fin n) {f : Space n → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    coordinateDerivative α (coordinateDerivativeList [i] f) =
      coordinateDerivativeList [i] (coordinateDerivative α f) := by
  simp only [coordinateDerivative, ← list_append]
  exact list_perm List.perm_append_comm hf

def directionCounts {n : ℕ} (l : List (Fin n)) : Counts n := fun i => l.count i

@[simp] theorem directionCounts_nil {n : ℕ} : directionCounts ([] : List (Fin n)) = 0 := rfl

theorem directionCounts_cons {n : ℕ} (i : Fin n) (l : List (Fin n)) :
    directionCounts (i :: l) = unitCount i + directionCounts l := by
  classical
  funext j
  simp only [directionCounts, List.count_cons, Pi.add_apply, unitCount]
  by_cases h : j = i
  · subst j; simp only [beq_self_eq_true, ite_true]; omega
  · simp only [h, if_false, beq_iff_eq, Ne.symm h, ite_false, add_zero, zero_add]

theorem directionCounts_directions {n r : ℕ} (α : MultiIndex n r) :
    directionCounts α.directions = counts α := by
  funext i
  exact directions_count α i

private theorem coefficientDirections_counts {n : ℕ} (γ : Counts n) (i : Fin n) :
    ((List.finRange n).flatMap (fun j => List.replicate (γ j) j)).count i = γ i := by
  rw [List.count_flatMap, ← List.sum_toFinset _ (List.nodup_finRange n)]
  simp [Function.comp_def, List.count_replicate]

theorem coefficientJet_eq_list_on {n : ℕ} {B : LocalBall n}
    (l : List (Fin n)) {a : Space n → ℂ}
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a B.carrier) :
    Set.EqOn (coefficientJet (directionCounts l) a) (coordinateDerivativeList l a) B.carrier := by
  apply coordinateDerivativeList_perm_on _ ha
  apply List.perm_iff_count.mpr
  intro i
  rw [coefficientDirections_counts]
  rfl

theorem coefficientJet_add_unit_on {n : ℕ} {B : LocalBall n}
    (γ : Counts n) (i : Fin n) {a : Space n → ℂ}
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a B.carrier) :
    Set.EqOn (coefficientJet (γ + unitCount i) a)
      (coordinateDerivativeList [i] (coefficientJet γ a)) B.carrier := by
  simp only [coefficientJet, ← list_append, List.singleton_append]
  apply coordinateDerivativeList_perm_on _ ha
  apply List.perm_iff_count.mpr
  intro j
  rw [coefficientDirections_counts, List.count_cons, coefficientDirections_counts]
  simp only [Pi.add_apply, unitCount, beq_iff_eq]
  by_cases h : j = i
  · subst j; simp
  · simp [h, Ne.symm h]

theorem coefficientJet_partial_on {n : ℕ} {B : LocalBall n}
    (γ : Counts n) (i : Fin n) {a : Space n → ℂ}
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a B.carrier) :
    Set.EqOn (coefficientJet γ (coordinateDerivativeList [i] a))
      (coefficientJet (γ + unitCount i) a) B.carrier := by
  rw [coefficientJet, ← list_append]
  apply coordinateDerivativeList_perm_on _ ha
  apply List.perm_iff_count.mpr
  intro j
  rw [List.count_append, coefficientDirections_counts, coefficientDirections_counts]
  simp only [List.count_cons, List.count_nil, zero_add, Pi.add_apply, unitCount, beq_iff_eq]
  by_cases h : j = i
  · subst j; simp
  · simp [h, Ne.symm h]

def productExpansion {n k : ℕ} {B : LocalBall n} (u : IntegerSobolev B k) :
    List (Fin n) → (Space n → ℂ) → Counts n → Space n → ℂ
  | [], a, γ => fun x => a x * jet u γ x
  | i :: l, a, γ => fun x =>
      productExpansion u l (coordinateDerivativeList [i] a) γ x +
        productExpansion u l a (γ + unitCount i) x

theorem productExpansion_integrable {n k : ℕ} {B : LocalBall n}
    (u : IntegerSobolev B k) (l : List (Fin n)) (γ : Counts n)
    {a : Space n → ℂ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a B.carrier)
    (φ : TestFunction B.toOpens ℂ ⊤) :
    Integrable (fun x => productExpansion u l a γ x * φ x) (volume.restrict B.carrier) := by
  induction l generalizing a γ with
  | nil =>
      simpa only [productExpansion, mul_assoc, mul_comm (a _) (jet u γ _)] using
        localTest_integrable ha φ (jet u γ)
  | cons i l ih =>
      simp only [productExpansion, add_mul]
      exact (ih γ (local_partial_smooth ha i)).add (ih (γ + unitCount i) ha)

theorem weak_product_rule_list {n k : ℕ} {B : LocalBall n}
    (u : IntegerSobolev B k) (l : List (Fin n)) (γ : Counts n)
    (hγ : (∑ j, (γ + directionCounts l) j) ≤ k)
    {a : Space n → ℂ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a B.carrier)
    (φ : TestFunction B.toOpens ℂ ⊤) :
    (∫ x in B.carrier, a x * jet u γ x * coordinateDerivativeList l (fun y => φ y) x) =
      (-1 : ℂ) ^ l.length * (∫ x in B.carrier, productExpansion u l a γ x * φ x) := by
  induction l generalizing a γ φ with
  | nil => simp only [coordinateDerivativeList, productExpansion, List.length_nil, pow_zero, one_mul]
  | cons i l ih =>
      have hbase : (∑ j, (γ + unitCount i) j) ≤ k := by
        apply le_trans (Finset.sum_le_sum (fun j _ => ?_)) hγ
        rw [directionCounts_cons]
        change γ j + unitCount i j ≤ γ j + (unitCount i j + directionCounts l j)
        omega
      have hleft : (∑ j, (γ + directionCounts l) j) ≤ k := by
        apply le_trans (Finset.sum_le_sum (fun j _ => ?_)) hγ
        rw [directionCounts_cons]
        change γ j + directionCounts l j ≤ γ j + (unitCount i j + directionCounts l j)
        omega
      have hright : (∑ j, (γ + unitCount i + directionCounts l) j) ≤ k := by
        simpa only [directionCounts_cons, add_assoc] using hγ
      let ψ : TestFunction B.toOpens ℂ ⊤ :=
        ⟨coordinateDerivativeList l (fun y => φ y), list_smooth l φ.contDiff,
          φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (list_tsupport_subset l _),
          (list_tsupport_subset l _).trans φ.tsupport_subset⟩
      have hfirst := weak_product_rule_first u γ i hbase ha ψ
      have hl := ih γ hleft (local_partial_smooth ha i) φ
      have hr := ih (γ + unitCount i) hright ha φ
      have he : (∫ x in B.carrier,
          (coordinateDerivativeList [i] a x * jet u γ x + a x * jet u (γ + unitCount i) x) * ψ x) =
          (∫ x in B.carrier, coordinateDerivativeList [i] a x * jet u γ x *
            coordinateDerivativeList l (fun y => φ y) x) +
          (∫ x in B.carrier, a x * jet u (γ + unitCount i) x *
            coordinateDerivativeList l (fun y => φ y) x) := by
        rw [show (fun x => (coordinateDerivativeList [i] a x * jet u γ x +
          a x * jet u (γ + unitCount i) x) * ψ x) =
            (fun x => coordinateDerivativeList [i] a x * jet u γ x * ψ x +
              a x * jet u (γ + unitCount i) x * ψ x) by funext x; ring]
        apply integral_add
        · simpa only [mul_assoc, mul_comm (coordinateDerivativeList [i] a _) (jet u γ _)] using
            localTest_integrable (local_partial_smooth ha i) ψ (jet u γ)
        · simpa only [mul_assoc, mul_comm (a _) (jet u (γ + unitCount i) _)] using
            localTest_integrable ha ψ (jet u (γ + unitCount i))
      have hout : (∫ x in B.carrier, productExpansion u (i :: l) a γ x * φ x) =
          (∫ x in B.carrier, productExpansion u l (coordinateDerivativeList [i] a) γ x * φ x) +
          (∫ x in B.carrier, productExpansion u l a (γ + unitCount i) x * φ x) := by
        simp only [productExpansion, add_mul]
        exact integral_add (productExpansion_integrable u l γ (local_partial_smooth ha i) φ)
          (productExpansion_integrable u l (γ + unitCount i) ha φ)
      change (∫ x in B.carrier, a x * jet u γ x * coordinateDerivativeList (i :: l) (fun y => φ y) x) = _ at hfirst
      rw [he, hl, hr] at hfirst
      rw [hout, List.length_cons, pow_succ]
      linear_combination hfirst

theorem weak_product_rule_uncollected {n k r : ℕ} {B : LocalBall n}
    (u : IntegerSobolev B k) (γ : Counts n) (α : MultiIndex n r)
    (hγ : (∑ j, (γ + counts α) j) ≤ k)
    {a : Space n → ℂ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a B.carrier)
    (φ : TestFunction B.toOpens ℂ ⊤) :
    (∫ x in B.carrier, a x * jet u γ x * coordinateDerivative α (fun y => φ y) x) =
      (-1 : ℂ) ^ α.degree *
        (∫ x in B.carrier, productExpansion u α.directions a γ x * φ x) := by
  have hlen : α.directions.length = α.degree := by
    simp only [MultiIndex.directions, MultiIndex.degree, List.length_flatMap, List.map_map,
      List.length_replicate, Function.comp_def]
    simp [List.finRange, List.map_ofFn, List.sum_ofFn]
  simpa only [directionCounts_directions, hlen, coordinateDerivative] using
    weak_product_rule_list u α.directions γ (directionCounts_directions α ▸ hγ) ha φ

def countsChoose {n : ℕ} (δ β : Counts n) : ℕ := ∏ i, Nat.choose (δ i) (β i)

theorem countsChoose_eq_multiChoose {n r : ℕ} (α β : MultiIndex n r) :
    countsChoose (counts α) (counts β) = multiChoose α β := rfl

theorem countsChoose_zero_right {n : ℕ} (δ : Counts n) : countsChoose δ 0 = 1 := by
  simp [countsChoose]

theorem countsChoose_eq_zero {n : ℕ} {δ β : Counts n} (h : ¬ ∀ i, β i ≤ δ i) :
    countsChoose δ β = 0 := by
  classical
  obtain ⟨i, hi⟩ := not_forall.mp h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact Nat.choose_eq_zero_of_lt (by omega)

theorem countsChoose_add_unit {n : ℕ} (δ β : Counts n) (i : Fin n) (hi : 0 < β i) :
    countsChoose (δ + unitCount i) β =
      countsChoose δ (β - unitCount i) + countsChoose δ β := by
  classical
  unfold countsChoose
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => Nat.choose (δ j) ((β - unitCount i) j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => Nat.choose (δ j) (β j)) (Finset.mem_univ i)]
  have h₁ : (∏ j ∈ Finset.univ.erase i, Nat.choose ((δ + unitCount i) j) (β j)) =
      ∏ j ∈ Finset.univ.erase i, Nat.choose (δ j) (β j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [unitCount, hji]
  have h₂ : (∏ j ∈ Finset.univ.erase i, Nat.choose (δ j) ((β - unitCount i) j)) =
      ∏ j ∈ Finset.univ.erase i, Nat.choose (δ j) (β j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [unitCount, hji]
  rw [h₁, h₂]
  simp only [Pi.add_apply, Pi.sub_apply, unitCount, if_pos rfl, ite_true]
  rw [Nat.choose_succ_left _ _ hi, add_mul]

theorem countsChoose_add_unit_zero {n : ℕ} (δ β : Counts n) (i : Fin n) (hi : β i = 0) :
    countsChoose (δ + unitCount i) β = countsChoose δ β := by
  classical
  apply Finset.prod_congr rfl
  intro j hj
  by_cases hji : j = i
  · subst j
    simp [hi, unitCount]
  · simp [unitCount, hji]

def countsBox {n : ℕ} (δ : Counts n) : Finset (Counts n) :=
  Fintype.piFinset (fun i => Finset.range (δ i + 1))

@[simp] theorem mem_countsBox {n : ℕ} (δ β : Counts n) :
    β ∈ countsBox δ ↔ ∀ i, β i ≤ δ i := by
  simp [countsBox, Nat.lt_succ_iff]

theorem sum_below_countsBox {n r : ℕ} (α : MultiIndex n r) (f : Counts n → ℂ) :
    (∑ β ∈ Finset.univ.filter (fun β : MultiIndex n r => ∀ i, counts β i ≤ counts α i),
      f (counts β)) = ∑ β ∈ countsBox (counts α), f β := by
  classical
  apply Finset.sum_bij (fun β _ => counts β)
  · intro β hβ
    exact (mem_countsBox _ _).mpr (Finset.mem_filter.mp hβ).2
  · intro β hβ β' hβ' he
    exact counts_injective he
  · intro β hβ
    have hb := (mem_countsBox _ _).mp hβ
    have hd : (∑ i, β i) ≤ r :=
      (Finset.sum_le_sum (fun i _ => hb i)).trans α.property
    exact ⟨indexOfCounts β hd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
  · intro β hβ
    rfl

theorem countsBox_shift {n : ℕ} (δ : Counts n) (i : Fin n) (f : Counts n → ℂ) :
    (∑ β ∈ countsBox δ, f (β + unitCount i)) =
      ∑ β ∈ (countsBox (δ + unitCount i)).filter (fun β => 0 < β i), f β := by
  classical
  apply Finset.sum_bij (fun β _ => β + unitCount i)
  · intro β hβ
    have hb := (mem_countsBox _ _).mp hβ
    apply Finset.mem_filter.mpr
    constructor
    · apply (mem_countsBox _ _).mpr
      intro j
      exact Nat.add_le_add_right (hb j) _
    · simp [unitCount]
  · intro β hβ β' hβ' he
    funext j
    have hj := congrFun he j
    exact Nat.add_right_cancel hj
  · intro β hβ
    have hb := (mem_countsBox _ _).mp (Finset.mem_filter.mp hβ).1
    have hi := (Finset.mem_filter.mp hβ).2
    have hd : β - unitCount i ∈ countsBox δ := by
      apply (mem_countsBox _ _).mpr
      intro j
      have hj := hb j
      by_cases hji : j = i
      · subst j
        simp only [Pi.sub_apply, Pi.add_apply, unitCount, ite_true] at hj ⊢
        omega
      · simpa [unitCount, hji] using hj
    refine ⟨β - unitCount i, hd, ?_⟩
    funext j
    by_cases hji : j = i
    · subst j
      simp only [Pi.sub_apply, Pi.add_apply, unitCount, ite_true]
      omega
    · simp [unitCount, hji]

  · intro β hβ
    rfl

theorem countsBox_pascal {n : ℕ} (δ : Counts n) (i : Fin n) (f : Counts n → ℂ) :
    (∑ β ∈ countsBox (δ + unitCount i), (countsChoose (δ + unitCount i) β : ℂ) * f β) =
      (∑ β ∈ countsBox δ, (countsChoose δ β : ℂ) * f β) +
      (∑ β ∈ countsBox δ, (countsChoose δ β : ℂ) * f (β + unitCount i)) := by
  classical
  have hs : countsBox δ ⊆ countsBox (δ + unitCount i) := by
    intro β hβ
    exact (mem_countsBox _ _).mpr (fun j => le_trans ((mem_countsBox _ _).mp hβ j) (Nat.le_add_right _ _))
  have hmain : (∑ β ∈ countsBox δ, (countsChoose δ β : ℂ) * f β) =
      ∑ β ∈ countsBox (δ + unitCount i), (countsChoose δ β : ℂ) * f β := by
    apply Finset.sum_subset hs
    intro β hβ hnot
    have hz : countsChoose δ β = 0 := countsChoose_eq_zero (by simpa only [mem_countsBox] using hnot)
    simp [hz]
  have hshift : (∑ β ∈ countsBox δ, (countsChoose δ β : ℂ) * f (β + unitCount i)) =
      ∑ β ∈ (countsBox (δ + unitCount i)).filter (fun β => 0 < β i),
        (countsChoose δ (β - unitCount i) : ℂ) * f β := by
    have he (β : Counts n) : β + unitCount i - unitCount i = β := by
      funext j
      exact Nat.add_sub_cancel _ _
    simpa only [he] using countsBox_shift δ i (fun β => (countsChoose δ (β - unitCount i) : ℂ) * f β)
  rw [hmain, hshift, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro β hβ
  by_cases hi : 0 < β i
  · rw [if_pos hi, countsChoose_add_unit δ β i hi, Nat.cast_add]
    ring
  · rw [if_neg hi, countsChoose_add_unit_zero δ β i (by omega), add_zero]

theorem productExpansion_countsBox {n k : ℕ} {B : LocalBall n}
    (u : IntegerSobolev B k) (l : List (Fin n)) (γ : Counts n) {a : Space n → ℂ}
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a B.carrier) (x : Space n) (hx : x ∈ B.carrier) :
    productExpansion u l a γ x =
      ∑ β ∈ countsBox (directionCounts l), (countsChoose (directionCounts l) β : ℂ) *
        coefficientJet β a x * jet u (γ + directionCounts l - β) x := by
  classical
  induction l generalizing a γ with
  | nil =>
    have hz : countsBox (0 : Counts n) = {0} := by
      ext β
      simp only [mem_countsBox, Pi.zero_apply, Nat.le_zero, Finset.mem_singleton]
      exact ⟨fun h => funext h, fun h j => congrFun h j⟩
    simp only [directionCounts_nil, hz, Finset.sum_singleton, countsChoose_zero_right,
      Nat.cast_one, one_mul, coefficientJet_zero, add_zero, sub_zero, productExpansion]
    have he : γ - 0 = γ := by funext j; exact Nat.sub_zero _
    rw [he]
  | cons i l ih =>
    let δ := directionCounts l
    have hp : ContDiffOn ℝ (⊤ : ℕ∞) (coordinateDerivativeList [i] a) B.carrier :=
      coordinateDerivativeList_smooth_on [i] ha
    simp only [productExpansion]
    rw [ih γ hp, ih (γ + unitCount i) ha, directionCounts_cons]
    have hd : unitCount i + directionCounts l = δ + unitCount i := add_comm _ _
    rw [hd]
    rw [show (∑ β ∈ countsBox (δ + unitCount i), (countsChoose (δ + unitCount i) β : ℂ) *
      coefficientJet β a x * jet u (γ + (δ + unitCount i) - β) x) =
      ∑ β ∈ countsBox (δ + unitCount i), (countsChoose (δ + unitCount i) β : ℂ) *
        (coefficientJet β a x * jet u (γ + (δ + unitCount i) - β) x) by
          apply Finset.sum_congr rfl; intro β hβ; ring]
    rw [countsBox_pascal]
    rw [add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro β hβ
      have he : γ + unitCount i + directionCounts l - β = γ + (δ + unitCount i) - β := by
        funext j
        change γ j + unitCount i j + δ j - β j = γ j + (δ j + unitCount i j) - β j
        omega
      rw [he]
      ring
    · apply Finset.sum_congr rfl
      intro β hβ
      have he : γ + directionCounts l - β = γ + (δ + unitCount i) - (β + unitCount i) := by
        funext j
        change γ j + δ j - β j = γ j + (δ j + unitCount i j) - (β j + unitCount i j)
        omega
      rw [he, coefficientJet_partial_on β i ha hx]
      ring

theorem weak_product_rule {n k : ℕ} (B : LocalBall n) : WeakProductRule B k := by
  classical
  intro u γ r α hγ a ha φ
  rw [weak_product_rule_uncollected u γ α hγ ha φ]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  rw [productExpansion_countsBox u α.directions γ ha x hx,
    directionCounts_directions]
  simp only [← countsChoose_eq_multiChoose]
  rw [sum_below_countsBox α (fun β => (countsChoose (counts α) β : ℂ) *
    coefficientJet β a x * jet u (γ + counts α - β) x)]

end DedekindZetaZeroFree.WeakJets.Raw

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Sobolev.WeakDerivatives.CutoffZeroExtension
section






noncomputable section

namespace DedekindZetaZeroFree.KPLocalCubeSobolevJets.Interior

open MeasureTheory KPContLocalNorm TopologicalSpace

structure GlobalWeakSobolev (n k : ℕ) where
  derivatives : MultiIndex n k → Lp ℂ 2 (volume : Measure (Space n))
  weak_derivatives : ∀ (α : MultiIndex n k)
    (φ : TestFunction (⊤ : Opens (Space n)) ℂ ⊤),
    (∫ x, derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x *
      coordinateDerivative α (fun y => φ y) x) =
      (-1 : ℂ) ^ α.degree * (∫ x, derivatives α x * φ x)

open WeakJets.Raw Filter
open scoped Topology

private theorem list_smooth {n : ℕ} (l : List (Fin n)) {a : Space n → ℂ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) :
    ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivativeList l a) := by
  induction l with
  | nil => exact ha
  | cons i l ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private theorem list_support {n : ℕ} (l : List (Fin n)) (a : Space n → ℂ) :
    tsupport (coordinateDerivativeList l a) ⊆ tsupport a := by
  induction l with
  | nil => exact Set.Subset.rfl
  | cons i l ih => exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans ih

private theorem list_congr {n : ℕ} (l : List (Fin n)) {a b : Space n → ℂ}
    {x : Space n} (hab : a =ᶠ[𝓝 x] b) :
    coordinateDerivativeList l a =ᶠ[𝓝 x] coordinateDerivativeList l b := by
  induction l with
  | nil => exact hab
  | cons i l ih =>
    exact (ih.fderiv (𝕜 := ℝ)).mono fun _ h =>
      congrArg (fun f : Space n →L[ℝ] ℂ => f (EuclideanSpace.single i 1)) h

private theorem jet_norm_le {n k : ℕ} {B : LocalBall n}
    (u : IntegerSobolev B k) (γ : Counts n) : ‖jet u γ‖ ≤ u.sobolevNorm := by
  unfold jet
  split_ifs with hγ
  · apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (fun α _ => sq_nonneg ‖u.derivatives α‖) (Finset.mem_univ _)
  · simp only [norm_zero]
    exact Real.sqrt_nonneg _

 def extendedExpansion {n k : ℕ} {B : LocalBall n}
    (u : IntegerSobolev B k) (l : List (Fin n)) (a : Space n → ℂ) (γ : Counts n) :
    Space n → ℂ := B.carrier.indicator (productExpansion u l a γ)

private theorem expansion_zero_off {n k : ℕ} {B : LocalBall n}
    (u : IntegerSobolev B k) (l : List (Fin n)) (a : Space n → ℂ) (γ : Counts n)
    {x : Space n} (hx : x ∉ tsupport a) : productExpansion u l a γ x = 0 := by
  induction l generalizing a γ with
  | nil => simp [productExpansion, image_eq_zero_of_notMem_tsupport hx]
  | cons i l ih =>
    simp only [productExpansion, ih _ _ hx, ih _ _ (fun h => hx (list_support [i] a h)), add_zero]

private theorem expansion_bound {n : ℕ} (B : LocalBall n) (l : List (Fin n))
    (a : Space n → ℂ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hs : HasCompactSupport a) :
    ∃ C : ℝ, 0 < C ∧ ∀ k (u : IntegerSobolev B k) (γ : Counts n),
      ∃ h : MemLp (extendedExpansion u l a γ) 2 volume,
        ‖h.toLp (extendedExpansion u l a γ)‖ ≤ C * u.sobolevNorm := by
  induction l generalizing a with
  | nil =>
    obtain ⟨C, hC⟩ := ha.continuous.bounded_above_of_compact_support hs
    refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
    intro k u γ
    let z := B.carrier.indicator (fun x => jet u γ x)
    have hz : MemLp z 2 volume :=
      (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet).2 (Lp.memLp _)
    have he : extendedExpansion u [] a γ = fun x => a x * z x := by
      funext x
      by_cases hx : x ∈ B.carrier <;> simp [extendedExpansion, productExpansion, z, hx]
    have hm : AEStronglyMeasurable (extendedExpansion u [] a γ) volume := by
      rw [he]
      exact ha.continuous.aestronglyMeasurable.mul hz.aestronglyMeasurable
    have hb : ∀ᵐ x ∂volume, ‖extendedExpansion u [] a γ x‖ ≤ max C 1 * ‖z x‖ := by
      filter_upwards [] with x
      rw [he, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hC x).trans (le_max_left _ _)) (norm_nonneg _)
    let h := hz.of_le_mul hm hb
    refine ⟨h, ?_⟩
    have hnz : ‖hz.toLp z‖ = ‖jet u γ‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      exact congrArg ENNReal.toReal (eLpNorm_indicator_eq_eLpNorm_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet)
    have hn := Lp.norm_le_mul_norm_of_ae_le_mul
      (f := h.toLp _) (g := hz.toLp z) (c := max C 1) (by
        filter_upwards [h.coeFn_toLp, hz.coeFn_toLp, hb] with x hx hy hb
        simpa only [hx, hy] using hb)
    rw [hnz] at hn
    exact hn.trans (mul_le_mul_of_nonneg_left (jet_norm_le u γ) (le_max_of_le_right zero_le_one))
  | cons i l ih =>
    obtain ⟨C, hC, HC⟩ := ih (coordinateDerivativeList [i] a) (list_smooth [i] ha)
      (hs.of_isClosed_subset (isClosed_tsupport _) (list_support [i] a))
    obtain ⟨D, hD, HD⟩ := ih a ha hs
    refine ⟨C + D, add_pos hC hD, ?_⟩
    intro k u γ
    obtain ⟨h₁, H₁⟩ := HC k u γ
    obtain ⟨h₂, H₂⟩ := HD k u (γ + unitCount i)
    have he : extendedExpansion u (i :: l) a γ =
        extendedExpansion u l (coordinateDerivativeList [i] a) γ +
          extendedExpansion u l a (γ + unitCount i) := by
      funext x
      by_cases hx : x ∈ B.carrier <;> simp [extendedExpansion, productExpansion, hx]
    have h : MemLp (extendedExpansion u (i :: l) a γ) 2 volume := by
      rw [he]
      exact h₁.add h₂
    refine ⟨h, ?_⟩
    have heLp : h.toLp _ = h₁.toLp _ + h₂.toLp _ := by
      apply Lp.ext
      filter_upwards [h.coeFn_toLp, h₁.coeFn_toLp, h₂.coeFn_toLp, Lp.coeFn_add (h₁.toLp _) (h₂.toLp _)] with x hx h₁x h₂x hax
      rw [hx, hax]
      change _ = h₁.toLp _ x + h₂.toLp _ x
      rw [h₁x, h₂x, he]
      rfl
    rw [heLp]
    calc
      _ ≤ ‖h₁.toLp _‖ + ‖h₂.toLp _‖ := norm_add_le _ _
      _ ≤ C * u.sobolevNorm + D * u.sobolevNorm := add_le_add H₁ H₂
      _ = _ := (add_mul _ _ _).symm

private theorem localize_test {n : ℕ} (B : LocalBall n) (K : Set (Space n))
    (hK : IsClosed K) (hKB : K ⊆ B.carrier)
    (φ : TestFunction (⊤ : Opens (Space n)) ℂ ⊤) :
    ∃ ψ : TestFunction B.toOpens ℂ ⊤, ∀ x ∈ K,
      (fun y => ψ y) =ᶠ[𝓝 x] (fun y => φ y) := by
  obtain ⟨r, ⟨hr, hrB⟩, hKr⟩ := exists_pos_lt_subset_ball B.radius_pos hK hKB
  let η : ContDiffBump B.center :=
    ⟨r, (r + B.radius) / 2, hr, by linarith⟩
  let ψ : TestFunction B.toOpens ℂ ⊤ :=
    ⟨fun x => (η x : ℂ) * φ x,
      (Complex.ofRealCLM.contDiff.comp η.contDiff).mul φ.contDiff,
      φ.hasCompactSupport.mul_left, by
        apply (tsupport_mul_subset_left).trans
        have he : tsupport (fun x => (η x : ℂ)) = tsupport (fun x => η x) := by
          unfold tsupport
          congr 1
          ext x
          simp
        rw [he, η.tsupport_eq]
        exact Metric.closedBall_subset_ball (by change (r + B.radius) / 2 < B.radius; linarith)⟩
  refine ⟨ψ, ?_⟩
  intro x hx
  have hη := η.eventuallyEq_one_of_mem_ball (hKr hx)
  filter_upwards [hη] with y hy
  change (η y : ℂ) * φ y = φ y
  simp [hy]

private theorem extended_weak_rule {n k : ℕ} {B : LocalBall n}
    (u : IntegerSobolev B k) (α : MultiIndex n k)
    (a : Space n → ℂ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hsub : tsupport a ⊆ B.carrier)
    (φ : TestFunction (⊤ : Opens (Space n)) ℂ ⊤) :
    (∫ x, extendedExpansion u [] a 0 x * coordinateDerivative α (fun y => φ y) x) =
      (-1 : ℂ) ^ α.degree * (∫ x, extendedExpansion u α.directions a 0 x * φ x) := by
  obtain ⟨ψ, hψ⟩ := localize_test B (tsupport a) (isClosed_tsupport _) hsub φ
  have hleft : (fun x => extendedExpansion u [] a 0 x * coordinateDerivative α (fun y => φ y) x) =
      B.carrier.indicator (fun x => a x * jet u 0 x * coordinateDerivative α (fun y => ψ y) x) := by
    funext x
    by_cases hxB : x ∈ B.carrier
    · simp only [extendedExpansion, Set.indicator_of_mem hxB, productExpansion]
      by_cases hx : x ∈ tsupport a
      · exact congrArg (fun z => a x * jet u 0 x * z)
          ((list_congr α.directions (hψ x hx)).self_of_nhds).symm
      · simp [image_eq_zero_of_notMem_tsupport hx]
    · simp [extendedExpansion, hxB]
  have hright : (fun x => extendedExpansion u α.directions a 0 x * φ x) =
      B.carrier.indicator (fun x => productExpansion u α.directions a 0 x * ψ x) := by
    funext x
    by_cases hxB : x ∈ B.carrier
    · simp only [extendedExpansion, Set.indicator_of_mem hxB]
      by_cases hx : x ∈ tsupport a
      · exact congrArg (fun z => productExpansion u α.directions a 0 x * z)
          ((hψ x hx).self_of_nhds).symm
      · rw [expansion_zero_off u α.directions a 0 hx, zero_mul, zero_mul]
    · simp [extendedExpansion, hxB]
  rw [hleft, hright]
  simp only [integral_indicator (show MeasurableSet B.carrier from Metric.isOpen_ball.measurableSet)]
  exact weak_product_rule_uncollected u 0 α (by simpa [counts] using α.property) ha.contDiffOn ψ

theorem cutoff_global_weak_sobolev {n : ℕ} (B : LocalBall n) (k : ℕ)
    (χ : Space n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hs : HasCompactSupport χ) (hsub : tsupport χ ⊆ B.carrier) :
    ∃ L : ℝ, 0 < L ∧ ∀ u : IntegerSobolev B k,
      ∃ g : GlobalWeakSobolev n k,
        ((fun x => g.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x)
          =ᵐ[volume] B.carrier.indicator
            (fun x => χ x • u.derivatives
              (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x)) ∧
        (∀ α : MultiIndex n k, ∀ᵐ x ∂volume,
          x ∉ tsupport χ → g.derivatives α x = 0) ∧
        Real.sqrt (∑ α : MultiIndex n k, ‖g.derivatives α‖ ^ 2) ≤
          L * u.sobolevNorm := by
  classical
  let a : Space n → ℂ := fun x => (χ x : ℂ)
  have ha : ContDiff ℝ (⊤ : ℕ∞) a := Complex.ofRealCLM.contDiff.comp hχ
  have hsa : tsupport a = tsupport χ := by
    unfold tsupport
    congr 1
    ext x
    simp [a]
  have hca : HasCompactSupport a := by
    change IsCompact (tsupport a)
    rw [hsa]
    exact hs
  have hba : tsupport a ⊆ B.carrier := hsa ▸ hsub
  have hC : ∀ α : MultiIndex n k, ∃ C : ℝ, 0 < C ∧
      ∀ u : IntegerSobolev B k, ∃ h : MemLp (extendedExpansion u α.directions a 0) 2 volume,
        ‖h.toLp (extendedExpansion u α.directions a 0)‖ ≤ C * u.sobolevNorm := by
    intro α
    obtain ⟨C, hC, HC⟩ := expansion_bound B α.directions a ha hca
    exact ⟨C, hC, fun u => HC k u 0⟩
  choose C hC HC using hC
  let L : ℝ := 1 + ∑ α, C α
  have hsumC : 0 ≤ ∑ α, C α := Finset.sum_nonneg fun α _ => (hC α).le
  refine ⟨L, by dsimp [L]; linarith, ?_⟩
  intro u
  have HU := fun α => HC α u
  choose hm hnorm using HU
  let d : MultiIndex n k → Lp ℂ 2 (volume : Measure (Space n)) :=
    fun α => (hm α).toLp (extendedExpansion u α.directions a 0)
  have hd : ∀ α : MultiIndex n k,
      (fun x => d α x) =ᵐ[volume] extendedExpansion u α.directions a 0 :=
    fun α => (hm α).coeFn_toLp
  let z : MultiIndex n k := ⟨fun _ => 0, by simp⟩
  have hz : z.directions = [] := by simp [z, MultiIndex.directions]
  have hd0 : (fun x => d z x) =ᵐ[volume] extendedExpansion u [] a 0 := by
    simpa only [hz] using hd z
  let g : GlobalWeakSobolev n k :=
    ⟨d, by
      intro α φ
      have hl : (∫ x, d z x * coordinateDerivative α (fun y => φ y) x) =
          ∫ x, extendedExpansion u [] a 0 x * coordinateDerivative α (fun y => φ y) x := by
        apply integral_congr_ae
        filter_upwards [hd0] with x hx
        rw [hx]
      have hr : (∫ x, d α x * φ x) = ∫ x, extendedExpansion u α.directions a 0 x * φ x := by
        apply integral_congr_ae
        filter_upwards [hd α] with x hx
        rw [hx]
      exact hl.trans ((extended_weak_rule u α a ha hba φ).trans
        (congrArg (fun w => (-1 : ℂ) ^ α.degree * w) hr.symm))⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · change (fun x => d z x) =ᵐ[volume] _
    have he : extendedExpansion u [] a 0 = B.carrier.indicator
        (fun x => χ x • u.derivatives z x) := by
      funext x
      simp only [extendedExpansion, productExpansion, jet_zero]
      by_cases hx : x ∈ B.carrier
      · simp only [Set.indicator_of_mem hx]
        rfl
      · simp [hx]
    exact hd0.trans (ae_of_all _ (congrFun he))
  · intro α
    filter_upwards [hd α] with x hx hχx
    change d α x = 0
    rw [hx]
    have hax : x ∉ tsupport a := hsa ▸ hχx
    by_cases hxB : x ∈ B.carrier
    · simp only [extendedExpansion, Set.indicator_of_mem hxB]
      exact expansion_zero_off u α.directions a 0 hax
    · simp [extendedExpansion, hxB]
  · change Real.sqrt (∑ α, ‖d α‖ ^ 2) ≤ L * u.sobolevNorm
    have hn : 0 ≤ u.sobolevNorm := Real.sqrt_nonneg _
    have hsum : (∑ α, ‖d α‖) ≤ (∑ α, C α) * u.sobolevNorm := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun α _ => hnorm α
    calc
      Real.sqrt (∑ α, ‖d α‖ ^ 2) ≤ ∑ α, ‖d α‖ :=
        Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg (fun α _ => norm_nonneg _),
          Finset.sum_sq_le_sq_sum_of_nonneg (fun α _ => norm_nonneg _)⟩
      _ ≤ (∑ α, C α) * u.sobolevNorm := hsum
      _ ≤ L * u.sobolevNorm := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) hn

end DedekindZetaZeroFree.KPLocalCubeSobolevJets.Interior

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Sobolev.Approximation.CompactMollificationBounds
section







noncomputable section

set_option maxHeartbeats 1500000

namespace DedekindZetaZeroFree.KPLocalCubeSobolevJets.Interior

open MeasureTheory KPContLocalNorm
open scoped Convolution

theorem exists_box_for_compact_thickening {n : ℕ} (K : Set (Space n)) (hK : IsCompact K) :
    ∃ lower upper : Fin n → ℝ, (∀ i, lower i < upper i) ∧
      Metric.cthickening 1 K ⊆ {x | ∀ i, lower i < x i ∧ x i < upper i} := by
  have hc : IsCompact (Metric.cthickening 1 K) := hK.cthickening
  have hlow (i : Fin n) : BddBelow ((fun x : Space n => x i) '' Metric.cthickening 1 K) :=
    hc.bddBelow_image (by fun_prop)
  have hupp (i : Fin n) : BddAbove ((fun x : Space n => x i) '' Metric.cthickening 1 K) :=
    hc.bddAbove_image (by fun_prop)
  choose l hl using hlow
  choose u hu using hupp
  refine ⟨fun i => min (l i) (u i) - 1, fun i => max (l i) (u i) + 1, ?_, ?_⟩
  · intro i
    have : min (l i) (u i) ≤ max (l i) (u i) := min_le_max
    dsimp only
    linarith
  · intro x hx i
    have hlx := hl i (Set.mem_image_of_mem (fun x : Space n => x i) hx)
    have hux := hu i (Set.mem_image_of_mem (fun x : Space n => x i) hx)
    have hmin := min_le_left (l i) (u i)
    have hmax := le_max_right (l i) (u i)
    constructor <;> dsimp only <;> linarith

theorem norm_averaged_translateL2_le {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (Space n))) (φ : ContDiffBump (0 : Space n)) :
    ‖∫ t, φ.normed volume t • KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.translateL2 f t‖ ≤ ‖f‖ := by
  calc
    _ ≤ ∫ t, ‖φ.normed volume t • KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.translateL2 f t‖ := norm_integral_le_integral_norm _
    _ = ∫ t, φ.normed volume t * ‖f‖ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by
        dsimp only
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed t), KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.translateL2_norm]
    _ = ‖f‖ := by rw [integral_mul_const, φ.integral_normed, one_mul]

theorem convolution_integral_norm_sq_le {n : ℕ}
    (g : Space n → ℂ) (hg : MemLp g 2 volume) (hg1 : Integrable g volume)
    (φ : ContDiffBump (0 : Space n)) :
    (∫ x, ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x‖ ^ 2) ≤
      ‖hg.toLp g‖ ^ 2 := by
  let a : Lp ℂ 2 (volume : Measure (Space n)) :=
    ∫ t, φ.normed volume t • KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.translateL2 (hg.toLp g) t
  have hae := KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.averaged_translateL2_ae g hg hg1 φ
  have heq : (∫ x, ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x‖ ^ 2) = ‖a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    rw [hx]
  rw [heq]
  exact pow_le_pow_left₀ (norm_nonneg a) (norm_averaged_translateL2_le _ φ) 2

private theorem smooth_coordinateDerivativeList {n : ℕ} (l : List (Fin n))
    {φ : Space n → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivativeList l φ) := by
  induction l with
  | nil => exact hφ
  | cons i l ih =>
      exact (ih.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

private theorem compactSupport_coordinateDerivativeList {n : ℕ} (l : List (Fin n))
    {f : Space n → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (coordinateDerivativeList l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
      exact ih.of_isClosed_subset isClosed_closure
        ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)) : _)

private theorem coordinateDerivativeList_convolution_smooth_left {n : ℕ}
    (φ : Space n → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (g : Space n → ℂ)
    (hg : LocallyIntegrable g volume) (l : List (Fin n)) (x : Space n) :
    coordinateDerivativeList l
      (φ ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g) x =
      ((coordinateDerivativeList l φ)
        ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g) x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
      have hi (y : Space n) := ih y
      have hD := smooth_coordinateDerivativeList l hφ
      have hC := compactSupport_coordinateDerivativeList l hc
      change (fderiv ℝ (coordinateDerivativeList l (φ ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g)) x)
        (EuclideanSpace.single i 1) = _
      rw [show (coordinateDerivativeList l (φ ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g)) =
        ((coordinateDerivativeList l φ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g) from funext hi]
      rw [(hC.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℂ)
        (hD.of_le (by simp)) hg x).fderiv]
      unfold convolution
      have h_int := (hC.fderiv ℝ).convolutionExists_left
        (ContinuousLinearMap.precompL (Space n) (ContinuousLinearMap.mul ℝ ℂ))
        (hD.fderiv_right (m := (1 : ℕ∞)) (by simp)).continuous hg x
      rw [ContinuousLinearMap.integral_apply h_int]
      simp only [ContinuousLinearMap.precompL_apply, coordinateDerivativeList]
private theorem coordinateDerivativeList_reflection {n : ℕ}
    (φ : Space n → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (l : List (Fin n)) (x y : Space n) :
    coordinateDerivativeList l (fun z => φ (x-z)) y =
      (-1 : ℂ) ^ l.length * coordinateDerivativeList l φ (x-y) := by
  induction l generalizing y with
  | nil => simp [coordinateDerivativeList]
  | cons i l ih =>
      have hd := smooth_coordinateDerivativeList l hφ
      have hcomp := ((hd.differentiable (by simp)).differentiableAt.hasFDerivAt).comp y
        ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
      have heq : coordinateDerivativeList l (fun z => φ (x-z)) =
        fun z => (-1 : ℂ)^l.length * coordinateDerivativeList l φ (x-z) := funext ih
      change fderiv ℝ (coordinateDerivativeList l (fun z => φ (x-z))) y
        (EuclideanSpace.single i 1) = _
      rw [heq]
      have hd' := (hcomp.const_mul ((-1 : ℂ)^l.length)).fderiv
      dsimp only [Function.comp_def, Pi.sub_apply, id_eq] at hd'
      rw [hd']
      simp [coordinateDerivativeList, pow_succ, mul_neg, mul_assoc]

private theorem multiIndex_directions_length {n k : ℕ} (α : MultiIndex n k) :
    α.directions.length = α.degree := by
  simp only [MultiIndex.directions, MultiIndex.degree, List.length_flatMap, List.map_map,
    List.length_replicate, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

theorem global_weak_coordinateDerivative_convolution {n k : ℕ}
    (g : GlobalWeakSobolev n k) (φ : Space n → ℂ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (α : MultiIndex n k) (x : Space n) :
    coordinateDerivative α
      (φ ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
        (fun y => g.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k) y)) x =
      (φ ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
        (fun y => g.derivatives α y)) x := by
  let ψ : TestFunction (⊤ : TopologicalSpace.Opens (Space n)) ℂ ⊤ :=
    ⟨fun z => φ (x-z), hφ.comp (contDiff_const.sub contDiff_id),
      (by simpa [Function.comp_def] using (hc.comp_homeomorph
        ((Homeomorph.subRight x).trans (Homeomorph.neg (Space n))))), by simp⟩
  have heq := g.weak_derivatives α ψ
  have hψ : (fun z => ψ z) = (fun z => φ (x-z)) := rfl
  rw [hψ] at heq
  simp only [coordinateDerivative] at heq ⊢
  simp_rw [coordinateDerivativeList_reflection φ hφ] at heq
  rw [multiIndex_directions_length α] at heq
  simp_rw [mul_left_comm _ ((-1 : ℂ)^α.degree)] at heq
  rw [integral_const_mul] at heq
  have hcancel : (-1 : ℂ)^α.degree ≠ 0 := pow_ne_zero _ (by norm_num)
  have heq' := mul_left_cancel₀ hcancel heq
  rw [coordinateDerivativeList_convolution_smooth_left φ hφ hc _
    ((Lp.memLp _).locallyIntegrable (by norm_num))]
  rw [convolution_eq_swap, convolution_eq_swap]
  simpa only [ContinuousLinearMap.mul_apply', ψ, TestFunction.coe_mk, mul_comm] using heq'

def unitBump (n : ℕ) : ContDiffBump (0 : Space n) := ⟨1/2, 1, by norm_num, by norm_num⟩
def radiusBump (n : ℕ) (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : Space n) :=
  ⟨r/2, r, by positivity, by linarith⟩

theorem radiusBump_eq_scaled {n : ℕ} (r : ℝ) (hr : 0 < r) (x : Space n) :
    radiusBump n r hr x = unitBump n (r⁻¹ • x) := by
  rw [ContDiffBump.apply, ContDiffBump.apply]
  change (someContDiffBumpBase (Space n)).toFun (r / (r / 2)) ((r / 2)⁻¹ • (x - 0)) =
    (someContDiffBumpBase (Space n)).toFun (1 / (1 / 2)) ((1 / 2)⁻¹ • (r⁻¹ • x - 0))
  rw [sub_zero, sub_zero, smul_smul]
  have h₁ : r / (r / 2) = (1 : ℝ) / (1 / 2) := by field_simp
  have h₂ : (r / 2)⁻¹ = (1 / 2 : ℝ)⁻¹ * r⁻¹ := by field_simp
  rw [h₁, h₂]

theorem radiusBump_integral {n : ℕ} (r : ℝ) (hr : 0 < r) :
    (∫ x, radiusBump n r hr x) = r^n * (∫ x, unitBump n x) := by
  simp_rw [radiusBump_eq_scaled]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume _ hr.le]
  simp [finrank_euclideanSpace, smul_eq_mul]

theorem mollify_eq_radiusBump_convolution {n : ℕ} (r : ℝ) (hr : 0 < r)
    (h : Space n → ℂ) (x : Space n) :
    (∫ y, ((unitBump n).normed volume y : ℂ) * h (x - r • y)) =
    ((radiusBump n r hr).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x := by
  have heq := Measure.integral_comp_smul_of_nonneg volume
    (fun z => ((radiusBump n r hr).normed volume z : ℂ) * h (x-z)) r (hR := hr.le)
  have hscale (y : Space n) : (radiusBump n r hr).normed volume (r • y) =
      (r^n)⁻¹ * (unitBump n).normed volume y := by
    rw [ContDiffBump.normed_def, radiusBump_eq_scaled, inv_smul_smul₀ hr.ne', radiusBump_integral,
      ContDiffBump.normed_def]
    field_simp
  simp_rw [hscale, Complex.ofReal_mul, mul_assoc] at heq
  rw [integral_const_mul] at heq
  rw [← Complex.real_smul] at heq
  have hrn : (r^n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hr.ne')
  simp only [Space, finrank_euclideanSpace, Fintype.card_fin] at heq
  have heq' := (smul_right_injective ℂ hrn) heq
  simpa only [convolution_def, ContinuousLinearMap.lsmul_apply, Complex.real_smul] using heq'

private theorem complex_convolution_eq_real {n : ℕ} (φ : Space n → ℝ) (h : Space n → ℂ) :
    ((fun y => (φ y : ℂ)) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] h) =
      (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) := by
  ext x
  simp only [convolution_def, ContinuousLinearMap.mul_apply', ContinuousLinearMap.lsmul_apply, Complex.real_smul]

private theorem weak_derivative_real_convolution {n k : ℕ} (g : GlobalWeakSobolev n k)
    (φ : Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (α : MultiIndex n k) :
    coordinateDerivative α
      (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y => g.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k) y)) =
      (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y => g.derivatives α y)) := by
  ext x
  have heq := global_weak_coordinateDerivative_convolution g (fun y => (φ y : ℂ))
    (Complex.ofRealCLM.contDiff.comp hφ)
    (show HasCompactSupport (fun y => (φ y : ℂ)) from hc.comp_left (g := Complex.ofReal) rfl) α x
  simpa only [complex_convolution_eq_real] using heq

private theorem compact_representative {n : ℕ} (f : Lp ℂ 2 (volume : Measure (Space n)))
    {K : Set (Space n)} (hK : IsCompact K) (hf : ∀ᵐ x ∂volume, x ∉ K → f x = 0) :
    K.indicator (fun x => f x) =ᵐ[volume] (fun x => f x) := by
  filter_upwards [hf] with x hx
  by_cases h : x ∈ K <;> simp [h, hx]

private theorem compact_lp_integrable {n : ℕ} (f : Lp ℂ 2 (volume : Measure (Space n)))
    {K : Set (Space n)} (hK : IsCompact K) (hf : ∀ᵐ x ∂volume, x ∉ K → f x = 0) :
    Integrable (fun x => f x) volume := by
  have he := compact_representative f hK hf
  apply Integrable.congr _ he
  apply (integrableOn_iff_integrable_of_support_subset Set.support_indicator_subset).mp
  exact ((Lp.memLp f).locallyIntegrable (by norm_num)).integrableOn_isCompact hK |>.indicator hK.measurableSet

private theorem lp_toLp_norm {n : ℕ} (f : Lp ℂ 2 (volume : Measure (Space n))) :
    ‖(Lp.memLp f).toLp (fun x => f x)‖ = ‖f‖ := by
  congr 1
  exact Lp.toLp_coeFn f (Lp.memLp f)

private theorem compact_ae_convolution_tsupport {n : ℕ}
    (φ : ContDiffBump (0 : Space n))
    (f : Lp ℂ 2 (volume : Measure (Space n)))
    {K : Set (Space n)} (hK : IsCompact K) (hf : ∀ᵐ x ∂volume, x ∉ K → f x = 0) :
    tsupport (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun x => f x)) ⊆
      Metric.cthickening φ.rOut K := by
  have he := compact_representative f hK hf
  rw [← convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ)
    (Filter.Eventually.of_forall fun y => (rfl : φ.normed volume y = φ.normed volume y)) he]
  exact KPContLocalEnergy.SobolevEnergyEstimates.CompactApproximation.convolution_tsupport_subset_thickening φ hK
    (closure_minimal Set.support_indicator_subset hK.isClosed) le_rfl

def mollify {n : ℕ} (φ : Space n → ℝ) (δ : ℝ)
    (h : Space n → ℂ) (t : ℕ) (x : Space n) : ℂ :=
  ∫ y, (φ y : ℂ) * h (x - (δ / (t + 1 : ℕ)) • y)

theorem compact_weak_mollification_on_box {n : ℕ} (hn : 0 < n)
    (k : ℕ) (K : Set (Space n)) (hK : IsCompact K) :
    ∃ (lower upper : Fin n → ℝ), (∀ i, lower i < upper i) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∃ φ : Space n → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
        tsupport φ ⊆ Metric.closedBall 0 1 ∧
        (∀ y, 0 ≤ φ y) ∧ (∫ y, φ y) = 1 ∧
        ∀ (g : GlobalWeakSobolev n k),
          (∀ α : MultiIndex n k, ∀ᵐ x ∂volume,
            x ∉ K → g.derivatives α x = 0) →
          ∀ t : ℕ,
            let w := mollify φ δ
              (fun x => g.derivatives
                (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x) t
            ContDiff ℝ (⊤ : ℕ∞) w ∧ HasCompactSupport w ∧
              tsupport w ⊆ {x | ∀ i, lower i < x i ∧ x i < upper i} ∧
              Real.sqrt (∑ β : MultiIndex n k,
                ∫ y, ‖coordinateDerivative β w y‖ ^ 2) ≤
                Real.sqrt (∑ β : MultiIndex n k, ‖g.derivatives β‖ ^ 2) := by
  obtain ⟨lower, upper, hbox, hcontain⟩ := exists_box_for_compact_thickening K hK
  let b := unitBump n
  refine ⟨lower, upper, hbox, 1, by norm_num, b.normed volume,
    b.contDiff_normed, b.hasCompactSupport_normed, ?_, b.nonneg_normed, b.integral_normed, ?_⟩
  · rw [b.tsupport_normed_eq]
    exact Set.Subset.rfl
  · intro g hg t
    let r : ℝ := 1 / (t + 1 : ℕ)
    have hr : 0 < r := by dsimp [r]; positivity
    have hr1 : r ≤ 1 := by dsimp [r]; exact div_le_self (by norm_num) (by norm_cast; omega)
    let a := radiusBump n r hr
    let f : Lp ℂ 2 (volume : Measure (Space n)) :=
      g.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k)
    have hw : mollify (b.normed volume) 1 (fun x => f x) t =
      (a.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun x => f x)) := by
      ext x
      exact mollify_eq_radiusBump_convolution r hr _ x
    change ContDiff ℝ (⊤ : ℕ∞) (mollify _ _ _ _) ∧ _
    rw [hw]
    refine ⟨a.hasCompactSupport_normed.contDiff_convolution_left _ a.contDiff_normed
      ((Lp.memLp f).locallyIntegrable (by norm_num)), ?_, ?_, ?_⟩
    · have hs := compact_ae_convolution_tsupport a f hK (hg _)
      exact (hK.cthickening (r := r)).of_isClosed_subset isClosed_closure hs
    · exact (compact_ae_convolution_tsupport a f hK (hg _)).trans
        ((Metric.cthickening_mono hr1 K).trans hcontain)
    · apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro β hβ
      rw [weak_derivative_real_convolution g _ a.contDiff_normed a.hasCompactSupport_normed β]
      have hb := convolution_integral_norm_sq_le (fun x => g.derivatives β x)
        (Lp.memLp _) (compact_lp_integrable _ hK (hg β)) a
      simpa only [lp_toLp_norm] using hb

end DedekindZetaZeroFree.KPLocalCubeSobolevJets.Interior

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Sobolev.Embedding.InteriorJetBounds
section








section

noncomputable section

namespace DedekindZetaZeroFree.KPLocalCubeSobolevJets.Interior

open MeasureTheory KPContLocalNorm Filter Topology
open scoped Convolution

theorem mollify_tendsto_of_continuous {n : ℕ} (f : Space n → ℂ) (hf : Continuous f)
    (φ : Space n → ℝ) (hφ : Continuous φ) (hs : HasCompactSupport φ)
    (hunit : (∫ y, φ y) = 1) (δ : ℝ) (x : Space n) :
    Tendsto (fun t : ℕ => mollify φ δ f t x)
      atTop (nhds (f x)) := by
  have hc : Continuous (fun c : ℝ => ∫ y, (φ y : ℂ) * f (x - c • y)) := by
    rw [← continuousOn_univ]
    apply continuousOn_integral_of_compact_support hs.isCompact
    · exact (by fun_prop : Continuous (fun p : ℝ × Space n => (φ p.2 : ℂ) * f (x - p.1 • p.2))).continuousOn
    · intro c y _ hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  have ht : Tendsto (fun t : ℕ => δ / (t + 1 : ℕ)) atTop (nhds (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hz : (∫ y, (φ y : ℂ) * f (x - (0 : ℝ) • y)) = f x := by
    simp only [zero_smul, sub_zero]
    rw [integral_mul_const, integral_complex_ofReal, hunit]
    simp
  simpa only [mollify, hz, Function.comp_def] using
    hc.continuousAt.tendsto.comp ht

theorem mollify_eq_of_ae {n : ℕ} (U : Set (Space n)) (hU : MeasurableSet U)
    (h f : Space n → ℂ) (hh : h =ᵐ[volume.restrict U] f)
    (φ : Space n → ℝ) (δ : ℝ) (t : ℕ) (hc : δ / (t + 1 : ℕ) ≠ 0)
    (x : Space n) (hsub : ∀ y ∈ tsupport φ, x - (δ / (t + 1 : ℕ)) • y ∈ U) :
    mollify φ δ h t x = mollify φ δ f t x := by
  have hq : QuasiMeasurePreserving (fun y : Space n => x - (δ / (t + 1 : ℕ)) • y)
      volume volume := by
    simpa only [Function.comp_def, sub_eq_add_neg, neg_smul] using
      (measurePreserving_add_left volume x).quasiMeasurePreserving.comp
        ((Measure.quasiMeasurePreserving_smul volume (neg_ne_zero.mpr hc)))
  have he := hq.ae ((ae_restrict_iff' hU).mp hh)
  apply integral_congr_ae
  filter_upwards [he] with y hy
  by_cases hs : y ∈ tsupport φ
  · rw [hy (hsub y hs)]
  · simp [image_eq_zero_of_notMem_tsupport hs]

private theorem coordinateDerivativeList_germ {n : ℕ} (l : List (Fin n))
    {f g : Space n → ℂ} {x : Space n} (hfg : f =ᶠ[nhds x] g) :
    coordinateDerivativeList l f =ᶠ[nhds x] coordinateDerivativeList l g := by
  induction l with
  | nil => exact hfg
  | cons i l ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    exact congrArg (fun L => L (EuclideanSpace.single i 1)) hy

theorem mollify_germ_of_ae {n : ℕ} (U : Set (Space n)) (hU : IsOpen U)
    (h f : Space n → ℂ) (hh : h =ᵐ[volume.restrict U] f)
    (φ : Space n → ℝ) (hs : HasCompactSupport φ) (δ : ℝ) (hδ : 0 < δ)
    (x : Space n) (hx : x ∈ U) :
    ∀ᶠ t : ℕ in atTop, mollify φ δ h t =ᶠ[nhds x] mollify φ δ f t := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨R, hR, hbound⟩ := hs.isCompact.isBounded.subset_closedBall_lt 0 (0 : Space n)
  have ht : Tendsto (fun t : ℕ => δ / (t + 1 : ℕ)) atTop (nhds (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have he := (ht.norm.mul_const R).eventually (gt_mem_nhds (show ‖(0 : ℝ)‖ * R < r / 2 by simpa using half_pos hr))
  filter_upwards [he] with t ht
  filter_upwards [Metric.ball_mem_nhds x (half_pos hr)] with z hz
  apply mollify_eq_of_ae U hU.measurableSet h f hh φ δ t
    (div_ne_zero hδ.ne' (by positivity)) z
  intro y hy
  apply hball
  rw [Metric.mem_ball]
  have hb : ‖(δ / (t + 1 : ℕ)) • y‖ < r / 2 := by
    rw [norm_smul]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) ht
    simpa [Metric.mem_closedBall, dist_eq_norm] using hbound hy
  calc
    dist (z - (δ / (t + 1 : ℕ)) • y) x ≤
        dist (z - (δ / (t + 1 : ℕ)) • y) z + dist z x := dist_triangle _ _ _
    _ < r / 2 + r / 2 := by
      apply add_lt_add _ (Metric.mem_ball.mp hz)
      simpa [dist_eq_norm] using hb
    _ = r := add_halves r

theorem mollify_coordinateDerivative_eq_of_ae {n m : ℕ} (U : Set (Space n)) (hU : IsOpen U)
    (h f : Space n → ℂ) (hh : h =ᵐ[volume.restrict U] f)
    (φ : Space n → ℝ) (hs : HasCompactSupport φ) (δ : ℝ) (hδ : 0 < δ)
    (α : MultiIndex n m) (x : Space n) (hx : x ∈ U) :
    ∀ᶠ t : ℕ in atTop,
      coordinateDerivative α (mollify φ δ h t) x = coordinateDerivative α (mollify φ δ f t) x := by
  filter_upwards [mollify_germ_of_ae U hU h f hh φ hs δ hδ x hx] with t ht
  exact (coordinateDerivativeList_germ α.directions ht).eq_of_nhds

theorem exists_compact_finite_order_extension_germ {n m : ℕ} (U : Set (Space n)) (hU : IsOpen U)
    (f : Space n → ℂ) (hf : ContDiffOn ℝ m f U) (x : Space n) (hx : x ∈ U) :
    ∃ g : Space n → ℂ, ContDiff ℝ m g ∧ HasCompactSupport g ∧ f =ᶠ[nhds x] g := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let χ : ContDiffBump x := ⟨r / 4, r / 2, by linarith, by linarith⟩
  let g : Space n → ℂ := fun y => χ y • f y
  have hsub : tsupport (fun y => χ y) ⊆ U := by
    rw [χ.tsupport_eq]
    intro y hy
    exact hball ((Metric.mem_closedBall.mp hy).trans_lt (by dsimp [χ]; linarith))
  refine ⟨g, ?_, χ.hasCompactSupport.smul_right, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport (fun z => χ z)
    · exact ((χ.contDiff.of_le (show (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by exact_mod_cast le_top)).contDiffAt.smul
        (hf.contDiffAt (hU.mem_nhds (hsub hy))))
    · have hz : g =ᶠ[nhds y] (fun _ => 0) := by
        filter_upwards [isClosed_tsupport (fun z => χ z) |>.isOpen_compl.mem_nhds hy] with z hz
        dsimp [g]
        rw [image_eq_zero_of_notMem_tsupport hz]
        simp
      exact contDiffAt_const.congr_of_eventuallyEq hz
  · filter_upwards [χ.eventuallyEq_one] with y hy
    dsimp [g]
    rw [hy]
    simp

private theorem mollify_eq_scaled_convolution {n : ℕ} (φ : Space n → ℝ) (f : Space n → ℂ)
    (δ : ℝ) (t : ℕ) (hc : δ / (t + 1 : ℕ) ≠ 0) :
    mollify φ δ f t = fun x => |((δ / (t + 1 : ℕ)) ^ Module.finrank ℝ (Space n))⁻¹| •
      ((fun y => φ ((δ / (t + 1 : ℕ))⁻¹ • y)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) x := by
  funext x
  let c := δ / (t + 1 : ℕ)
  have he := Measure.integral_comp_smul (volume : Measure (Space n))
    (fun z => (φ (c⁻¹ • z) : ℂ) * f (x - z)) c
  have hi : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
  simp only [smul_smul, hi, one_smul] at he
  simpa only [mollify, c, convolution_def, ContinuousLinearMap.lsmul_apply, Complex.real_smul] using he
private theorem coordinateDerivativeList_contDiff_global {n : ℕ} (l : List (Fin n)) (q : ℕ) {f : Space n → ℂ}
    (hf : ContDiff ℝ (q + l.length : ℕ) f) :
    ContDiff ℝ q (coordinateDerivativeList l f) := by
  induction l generalizing q with
  | nil => simpa [coordinateDerivativeList] using hf
  | cons i l ih =>
    have h' : ContDiff ℝ (q + 1 : ℕ) (coordinateDerivativeList l f) := by
      apply ih
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hf
    apply h'.fderiv_right ?_ |>.clm_apply contDiff_const
    simp only [Nat.cast_add, Nat.cast_one]
    exact le_rfl
private theorem coordinateDerivativeList_compact_global {n : ℕ} (l : List (Fin n)) {f : Space n → ℂ}
    (hf : HasCompactSupport f) : HasCompactSupport (coordinateDerivativeList l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact ih.fderiv_apply ℝ _
private theorem coordinateDerivativeList_convolution_global {n : ℕ} (l : List (Fin n)) {f : Space n → ℂ}
    (hf : ContDiff ℝ (l.length : ℕ) f) (hs : HasCompactSupport f)
    (φ : Space n → ℝ) (hφ : Continuous φ) :
    coordinateDerivativeList l (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) =
      φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (coordinateDerivativeList l f) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hf' : ContDiff ℝ (l.length : ℕ) f := hf.of_le (by simp)
    rw [coordinateDerivativeList, ih hf']
    funext x
    have hcd : ContDiff ℝ (1 : ℕ) (coordinateDerivativeList l f) := by
      apply coordinateDerivativeList_contDiff_global l 1
      convert hf using 1 <;> simp [List.length_cons, Nat.add_comm]
    rw [(coordinateDerivativeList_compact_global l hs |>.hasFDerivAt_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ) hφ.locallyIntegrable (by simpa using hcd) x).fderiv]
    rw [convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) hφ.locallyIntegrable
      (coordinateDerivativeList_compact_global l hs |>.fderiv ℝ) (hcd.continuous_fderiv (by simp))]
    rfl
private theorem coordinateDerivativeList_real_smul {n : ℕ} (l : List (Fin n)) (c : ℝ) (f : Space n → ℂ) :
    coordinateDerivativeList l (fun y => c • f y) = fun y => c • coordinateDerivativeList l f y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [coordinateDerivativeList, ih]
    funext x
    simpa only [Pi.smul_def, Pi.smul_apply, ContinuousLinearMap.smul_apply] using
      congrArg (fun L : Space n →L[ℝ] ℂ => L (EuclideanSpace.single i 1))
        (congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := coordinateDerivativeList l f) c) x)

theorem coordinateDerivativeList_mollify_global {n : ℕ} (l : List (Fin n)) {f : Space n → ℂ}
    (hf : ContDiff ℝ (l.length : ℕ) f) (hs : HasCompactSupport f)
    (φ : Space n → ℝ) (hφ : Continuous φ) (δ : ℝ) (t : ℕ)
    (hc : δ / (t + 1 : ℕ) ≠ 0) :
    coordinateDerivativeList l (mollify φ δ f t) = mollify φ δ (coordinateDerivativeList l f) t := by
  rw [mollify_eq_scaled_convolution φ f δ t hc, coordinateDerivativeList_real_smul,
    coordinateDerivativeList_convolution_global l hf hs _ (by fun_prop), mollify_eq_scaled_convolution φ _ δ t hc]

theorem mollify_finite_jet_tendsto {n m : ℕ} (U : Set (Space n))
    (hU : IsOpen U) (f : Space n → ℂ) (hf : ContDiffOn ℝ m f U)
    (h : Lp ℂ 2 (volume : Measure (Space n)))
    (hh : (fun x => h x) =ᵐ[volume.restrict U] f)
    (φ : Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hs : HasCompactSupport φ) (hunit : (∫ y, φ y) = 1)
    (δ : ℝ) (hδ : 0 < δ) (α : MultiIndex n m) (x : Space n) (hx : x ∈ U) :
    Filter.Tendsto (fun t => coordinateDerivative α (mollify φ δ (fun y => h y) t) x)
      Filter.atTop (nhds (coordinateDerivative α f x)) := by
  obtain ⟨g, hg, hgs, hfg⟩ := exists_compact_finite_order_extension_germ U hU f hf x hx
  obtain ⟨r, hr, heq⟩ := Metric.eventually_nhds_iff.mp hfg
  have hfg' : f =ᵐ[volume.restrict (Metric.ball x r)] g := by
    apply (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr
    exact Filter.Eventually.of_forall (fun y hy => heq (Metric.mem_ball.mp hy))
  have hhg : (fun y => h y) =ᵐ[volume.restrict (U ∩ Metric.ball x r)] g := by
    have hhr := ae_restrict_of_ae_restrict_of_subset (Set.inter_subset_left : U ∩ Metric.ball x r ⊆ U) hh
    have hfr := ae_restrict_of_ae_restrict_of_subset (Set.inter_subset_right : U ∩ Metric.ball x r ⊆ Metric.ball x r) hfg'
    filter_upwards [hhr, hfr] with y hy hy'
    exact hy.trans hy'
  have hlen : α.directions.length ≤ m := by
    have he : α.directions.length = α.degree := by
      simp [MultiIndex.directions, MultiIndex.degree, List.length_flatMap,
        List.finRange, List.sum_ofFn, Function.comp_def]
    rw [he]
    exact α.property
  have hgl : ContDiff ℝ (α.directions.length : ℕ) g := hg.of_le (by exact_mod_cast hlen)
  have hc : Continuous (coordinateDerivative α g) := by
    exact (coordinateDerivativeList_contDiff_global α.directions 0 (by simpa using hgl)).continuous
  have ht := mollify_tendsto_of_continuous (coordinateDerivative α g) hc φ hφ.continuous hs hunit δ x
  have hj : coordinateDerivative α f x = coordinateDerivative α g x :=
    (coordinateDerivativeList_germ α.directions hfg).eq_of_nhds
  have he := mollify_coordinateDerivative_eq_of_ae (U ∩ Metric.ball x r)
    (hU.inter Metric.isOpen_ball) (fun y => h y) g hhg φ hs δ hδ α x
    ⟨hx, Metric.mem_ball_self hr⟩
  have he' : (fun t => coordinateDerivative α (mollify φ δ (fun y => h y) t) x) =ᶠ[atTop]
      (fun t => mollify φ δ (coordinateDerivative α g) t x) := by
    filter_upwards [he] with t ht
    rw [ht]
    exact congrFun (coordinateDerivativeList_mollify_global α.directions hgl hgs φ hφ.continuous δ t
      (div_ne_zero hδ.ne' (by positivity))) x
  simpa only [hj] using ht.congr' he'.symm

end DedekindZetaZeroFree.KPLocalCubeSobolevJets.Interior

end

end

section

noncomputable section

namespace DedekindZetaZeroFree.KPLocalCubeSobolevJets

open MeasureTheory KPContLocalNorm
open scoped ContDiff

 theorem coordinateDerivativeList_contDiffOn_finite {n : ℕ}
    {U : Set (Space n)} (hU : IsOpen U) (l : List (Fin n)) (q : ℕ)
    {f : Space n → ℂ} (hf : ContDiffOn ℝ (q + l.length) f U) :
    ContDiffOn ℝ q (coordinateDerivativeList l f) U := by
  induction l generalizing q with
  | nil => simpa [coordinateDerivativeList] using hf
  | cons i l ih =>
    have ht : ContDiffOn ℝ ((q + 1) + l.length) f U := by
      convert hf using 1 <;> simp [add_assoc, add_comm, add_left_comm]
    have hd := (ih (q + 1) ht).fderiv_of_isOpen hU (m := (q : ℕ∞ω)) (by simp)
    exact hd.clm_apply contDiffOn_const

 theorem multiIndex_directions_length {n k : ℕ} (α : MultiIndex n k) :
    α.directions.length = α.degree := by
  simp [MultiIndex.directions, MultiIndex.degree, List.length_flatMap,
    List.finRange, List.sum_ofFn, Function.comp_def]

 theorem coordinateDerivative_continuousOn_finite {n m : ℕ}
    {U : Set (Space n)} (hU : IsOpen U) {f : Space n → ℂ}
    (hf : ContDiffOn ℝ m f U) (α : MultiIndex n m) :
    ContinuousOn (coordinateDerivative α f) U := by
  have hlen : α.directions.length ≤ m := by
    rw [multiIndex_directions_length]
    exact α.property
  have hle : (0 : ℕ∞ω) + (α.directions.length : ℕ∞ω) ≤ (m : ℕ∞ω) := by
    simpa using (ENat.coe_le_coe.mpr hlen)
  have hd := coordinateDerivativeList_contDiffOn_finite hU α.directions 0
    (hf.of_le hle)
  exact hd.continuousOn

def finiteCompactJet {n m : ℕ} (B : LocalBall n) (K : Set (Space n))
    (hK : K ⊆ B.carrier) (f : Space n → ℂ)
    (hf : ContDiffOn ℝ m f B.carrier) : CompactJets K m :=
  fun α => ⟨fun x => coordinateDerivative α f x,
    ((coordinateDerivative_continuousOn_finite Metric.isOpen_ball hf α).mono hK).restrict⟩

@[simp] theorem finiteCompactJet_apply {n m : ℕ} (B : LocalBall n)
    (K : Set (Space n)) (hK : K ⊆ B.carrier) (f : Space n → ℂ)
    (hf : ContDiffOn ℝ m f B.carrier) (α : MultiIndex n m) (x : K) :
    finiteCompactJet B K hK f hf α x = coordinateDerivative α f x := rfl

theorem jetMaxNorm_le_iff {n m : ℕ} {K : Set (Space n)} (hK : IsCompact K)
    (j : CompactJets K m) {R : ℝ} (hR : 0 ≤ R) :
    jetMaxNorm hK j ≤ R ↔ ∀ α : MultiIndex n m, ∀ x : K, ‖j α x‖ ≤ R := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  change ‖j‖ ≤ R ↔ _
  rw [pi_norm_le_iff_of_nonneg hR]
  exact forall_congr' (fun α => ContinuousMap.norm_le (j α) hR)

theorem finite_order_representative_interior_jet_exists {n : ℕ}
    (A B : LocalBall n)
    (hAB : Metric.closedBall A.center A.radius ⊆ B.carrier) (m : ℕ)
    (f : Space n → ℂ) (hf : ContDiffOn ℝ m f B.carrier) :
    ∃ j : CompactJets (Metric.closedBall A.center A.radius) m,
      ∀ α : MultiIndex n m, ∀ x : Metric.closedBall A.center A.radius,
        j α x = coordinateDerivative α f x := by
  exact ⟨finiteCompactJet B _ hAB f hf, fun _ _ => rfl⟩

theorem coordinateDerivativeList_eventuallyEq {n : ℕ} (l : List (Fin n))
    {f g : Space n → ℂ} {x : Space n} (hfg : f =ᶠ[nhds x] g) :
    coordinateDerivativeList l f =ᶠ[nhds x] coordinateDerivativeList l g := by
  induction l with
  | nil => exact hfg
  | cons i l ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    exact congrArg (fun L => L (EuclideanSpace.single i 1)) hy

theorem coordinateDerivative_eqOn_of_ae_representatives {n k m : ℕ}
    (B : LocalBall n) (u : IntegerSobolev B k) (f g : Space n → ℂ)
    (hf : ContinuousOn f B.carrier) (hg : ContinuousOn g B.carrier)
    (hfu : f =ᵐ[volume.restrict B.carrier]
      (fun x => u.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x))
    (hgu : g =ᵐ[volume.restrict B.carrier]
      (fun x => u.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x))
    (α : MultiIndex n m) :
    Set.EqOn (coordinateDerivative α f) (coordinateDerivative α g) B.carrier := by
  have hfg := Measure.eqOn_open_of_ae_eq (hfu.trans hgu.symm)
    (show IsOpen B.carrier from Metric.isOpen_ball) hf hg
  intro x hx
  have hnear : f =ᶠ[nhds x] g := by
    filter_upwards [(show IsOpen B.carrier from Metric.isOpen_ball).mem_nhds hx] with y hy
    exact hfg hy
  exact (coordinateDerivativeList_eventuallyEq α.directions hnear).eq_of_nhds

theorem exists_smooth_interior_cutoff {n : ℕ} (A B : LocalBall n)
    (hAB : Metric.closedBall A.center A.radius ⊆ B.carrier) :
    ∃ χ : Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ B.carrier ∧ Set.range χ ⊆ Set.Icc 0 1 ∧
      ∀ x ∈ Metric.closedBall A.center A.radius, χ =ᶠ[nhds x] (fun _ => 1) := by
  let K := Metric.closedBall A.center A.radius
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨δ, hδ, hδB⟩ := hK.exists_cthickening_subset_open Metric.isOpen_ball hAB
  have hsub : Metric.cthickening (δ / 2) K ⊆ Metric.thickening δ K :=
    Metric.cthickening_subset_thickening' hδ (by linarith) K
  obtain ⟨χ, hχ, hrange, hsupp, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      Metric.isOpen_thickening Metric.isClosed_cthickening hsub
  have hχsub : tsupport χ ⊆ Metric.cthickening δ K := by
    rw [tsupport, hsupp]
    exact Metric.closure_thickening_subset_cthickening δ K
  refine ⟨χ, hχ, hK.cthickening.of_isClosed_subset (isClosed_tsupport χ) hχsub,
    hχsub.trans hδB, hrange, ?_⟩
  intro x hx
  have hx' : x ∈ Metric.thickening (δ / 2) K :=
    Metric.self_subset_thickening (by linarith) K hx
  filter_upwards [Metric.isOpen_thickening.mem_nhds hx'] with y hy
  exact (hone y).mp (Metric.thickening_subset_cthickening (δ / 2) K hy)

theorem smooth_compact_coordinateDerivative {n k : ℕ} (α : MultiIndex n k)
    (w : Space n → ℂ) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hs : HasCompactSupport w) :
    ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative α w) ∧
      HasCompactSupport (coordinateDerivative α w) := by
  have h : ∀ l : List (Fin n),
      ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivativeList l w) ∧
        HasCompactSupport (coordinateDerivativeList l w) := by
    intro l
    induction l with
    | nil => exact ⟨hw, hs⟩
    | cons i l ih =>
      refine ⟨?_, ?_⟩
      · exact ih.1.fderiv_right (by simp) |>.clm_apply contDiff_const
      · exact ih.2.fderiv_apply ℝ _
  exact h α.directions

theorem compact_support_pointwise_jet_bound {n : ℕ} (hn : 0 < n)
    (lower upper : Fin n → ℝ) (hbox : ∀ i, lower i < upper i) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Space n → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) w → HasCompactSupport w →
      tsupport w ⊆ {x | ∀ i, lower i < x i ∧ x i < upper i} →
      ∀ (α : MultiIndex n m) (x : Space n),
        ‖coordinateDerivative α w x‖ ≤
          C * Real.sqrt (∑ β : MultiIndex n (m + n),
            ∫ y, ‖coordinateDerivative β w y‖ ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := full_mixed_integral_le_sobolev hn lower upper hbox m
  refine ⟨C, hC, ?_⟩
  intro w hw hs hsub α x
  obtain ⟨hd, hdcomp⟩ := smooth_compact_coordinateDerivative α w hw hs
  exact (norm_le_integral_full_mixed_derivative hn _ hd hdcomp x).trans
    (hbound w hw hs hsub α)

theorem finite_order_jet_bound_of_smooth_approximation {n : ℕ}
    (A B : LocalBall n)
    (hAB : Metric.closedBall A.center A.radius ⊆ B.carrier) (m : ℕ)
    (lower upper : Fin n → ℝ) (hbox : ∀ i, lower i < upper i) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Space n → ℂ)
      (hf : ContDiffOn ℝ m f B.carrier) (R : ℝ), 0 ≤ R →
      ∀ (w : ℕ → Space n → ℂ),
        (∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t)) →
        (∀ t, HasCompactSupport (w t)) →
        (∀ t, tsupport (w t) ⊆
          {x | ∀ i, lower i < x i ∧ x i < upper i}) →
        (∀ t, Real.sqrt (∑ β : MultiIndex n (m + n),
          ∫ y, ‖coordinateDerivative β (w t) y‖ ^ 2) ≤ R) →
        (∀ (α : MultiIndex n m) (x : Metric.closedBall A.center A.radius),
          Filter.Tendsto (fun t => coordinateDerivative α (w t) x)
            Filter.atTop (nhds (coordinateDerivative α f x))) →
        ∃ j : CompactJets (Metric.closedBall A.center A.radius) m,
          (∀ α : MultiIndex n m, ∀ x : Metric.closedBall A.center A.radius,
            j α x = coordinateDerivative α f x) ∧
          jetMaxNorm (isCompact_closedBall A.center A.radius) j ≤ C * R := by
  obtain ⟨C, hC, hbound⟩ := compact_support_pointwise_jet_bound
    A.dimension_pos lower upper hbox m
  refine ⟨C, hC, ?_⟩
  intro f hf R hR w hw hs hsub hnorm hlim
  refine ⟨finiteCompactJet B _ hAB f hf, (fun _ _ => rfl), ?_⟩
  apply (jetMaxNorm_le_iff (isCompact_closedBall A.center A.radius) _
    (mul_nonneg hC.le hR)).mpr
  intro α x
  exact le_of_tendsto' (hlim α x).norm (fun t =>
    (hbound (w t) (hw t) (hs t) (hsub t) α x).trans
      (mul_le_mul_of_nonneg_left (hnorm t) hC.le))

theorem coordinateDerivativeList_zero {n : ℕ} (l : List (Fin n)) :
    coordinateDerivativeList l (fun _ : Space n => (0 : ℂ)) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [coordinateDerivativeList, ih]

theorem sobolevNorm_zero_derivative {n k : ℕ} {B : LocalBall n}
    (u : IntegerSobolev B k) (hu : u.sobolevNorm = 0) (α : MultiIndex n k) :
    u.derivatives α = 0 := by
  have hs : u.normSq = 0 := by rw [← u.sobolevNorm_sq, hu]; simp
  have hα : ‖u.derivatives α‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun β _ => sq_nonneg ‖u.derivatives β‖)).mp hs α
      (Finset.mem_univ α)
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (u.derivatives α)])

theorem finite_order_representative_zero_norm {n : ℕ}
    (A B : LocalBall n)
    (hAB : Metric.closedBall A.center A.radius ⊆ B.carrier) (m : ℕ)
    (u : IntegerSobolev B (m + n)) (hu : u.sobolevNorm = 0)
    (f : Space n → ℂ) (hf : ContDiffOn ℝ m f B.carrier)
    (hfu : f =ᵐ[volume.restrict B.carrier]
      (fun x => u.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n (m+n)) x)) :
    ∃ j : CompactJets (Metric.closedBall A.center A.radius) m,
      (∀ α : MultiIndex n m, ∀ x : Metric.closedBall A.center A.radius,
        j α x = coordinateDerivative α f x) ∧
      jetMaxNorm (isCompact_closedBall A.center A.radius) j = 0 := by
  have hzero : (fun _ : Space n => (0 : ℂ)) =ᵐ[volume.restrict B.carrier]
      (fun x => u.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n (m+n)) x) := by
    rw [sobolevNorm_zero_derivative u hu]
    exact (Lp.coeFn_zero ℂ 2 (volume.restrict B.carrier)).symm
  have hd := coordinateDerivative_eqOn_of_ae_representatives (m := m) B u f (fun _ => 0)
    hf.continuousOn continuousOn_const hfu hzero
  refine ⟨finiteCompactJet B _ hAB f hf, (fun _ _ => rfl), ?_⟩
  apply le_antisymm
  · apply (jetMaxNorm_le_iff (isCompact_closedBall A.center A.radius) _ le_rfl).mpr
    intro α x
    rw [finiteCompactJet_apply, hd α (hAB x.property)]
    simp [coordinateDerivative, coordinateDerivativeList_zero]
  · exact norm_nonneg _

theorem finite_order_representative_interior_jet_bound_of_approximation {n : ℕ}
    (A B : LocalBall n)
    (hAB : Metric.closedBall A.center A.radius ⊆ B.carrier) (m : ℕ)
    (lower upper : Fin n → ℝ) (hbox : ∀ i, lower i < upper i)
    (D : ℝ) (hD : 0 < D)
    (happrox : ∀ (u : IntegerSobolev B (m + n)) (f : Space n → ℂ),
      ContDiffOn ℝ m f B.carrier →
      (f =ᵐ[volume.restrict B.carrier]
        (fun x => u.derivatives
          (⟨fun _ => 0, by simp⟩ : MultiIndex n (m + n)) x)) →
      ∃ w : ℕ → Space n → ℂ,
        (∀ t, ContDiff ℝ (⊤ : ℕ∞) (w t)) ∧
        (∀ t, HasCompactSupport (w t)) ∧
        (∀ t, tsupport (w t) ⊆
          {x | ∀ i, lower i < x i ∧ x i < upper i}) ∧
        (∀ t, Real.sqrt (∑ β : MultiIndex n (m + n),
          ∫ y, ‖coordinateDerivative β (w t) y‖ ^ 2) ≤ D * u.sobolevNorm) ∧
        (∀ (α : MultiIndex n m) (x : Metric.closedBall A.center A.radius),
          Filter.Tendsto (fun t => coordinateDerivative α (w t) x)
            Filter.atTop (nhds (coordinateDerivative α f x)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : IntegerSobolev B (m + n)) (f : Space n → ℂ),
      ContDiffOn ℝ m f B.carrier →
      (f =ᵐ[volume.restrict B.carrier]
        (fun x => u.derivatives
          (⟨fun _ => 0, by simp⟩ : MultiIndex n (m + n)) x)) →
      ∃ j : CompactJets (Metric.closedBall A.center A.radius) m,
        (∀ α : MultiIndex n m, ∀ x : Metric.closedBall A.center A.radius,
          j α x = coordinateDerivative α f x) ∧
        jetMaxNorm (isCompact_closedBall A.center A.radius) j ≤ C * u.sobolevNorm := by
  obtain ⟨C, hC, hbound⟩ := finite_order_jet_bound_of_smooth_approximation
    A B hAB m lower upper hbox
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  intro u f hf hfu
  obtain ⟨w, hw, hs, hsub, hnorm, hlim⟩ := happrox u f hf hfu
  simpa only [mul_assoc] using hbound f hf (D * u.sobolevNorm)
    (mul_nonneg hD.le (Real.sqrt_nonneg _)) w hw hs hsub hnorm hlim

theorem finite_order_representative_interior_jet_bound {n : ℕ}
    (A B : LocalBall n)
    (hAB : Metric.closedBall A.center A.radius ⊆ B.carrier) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : IntegerSobolev B (m + n)) (f : Space n → ℂ),
      ContDiffOn ℝ m f B.carrier →
      (f =ᵐ[volume.restrict B.carrier]
        (fun x => u.derivatives
          (⟨fun _ => 0, by simp⟩ : MultiIndex n (m + n)) x)) →
      ∃ j : CompactJets (Metric.closedBall A.center A.radius) m,
        (∀ α : MultiIndex n m, ∀ x : Metric.closedBall A.center A.radius,
          j α x = coordinateDerivative α f x) ∧
        jetMaxNorm (isCompact_closedBall A.center A.radius) j ≤ C * u.sobolevNorm := by
  obtain ⟨χ, hχ, hsχ, hχB, _, hone⟩ := exists_smooth_interior_cutoff A B hAB
  obtain ⟨L, hL, hloc⟩ := Interior.cutoff_global_weak_sobolev B (m + n) χ hχ hsχ hχB
  obtain ⟨lower, upper, hbox, δ, hδ, φ, hφ, hsφ, _, _, hunit, hmoll⟩ :=
    Interior.compact_weak_mollification_on_box A.dimension_pos (m + n)
      (tsupport χ) hsχ
  obtain ⟨C, hC, htransfer⟩ :=
    finite_order_jet_bound_of_smooth_approximation A B hAB m lower upper hbox
  refine ⟨C * L, mul_pos hC hL, ?_⟩
  intro u f hf hfu
  obtain ⟨g, hzero, hsupport, hnorm⟩ := hloc u
  let w := fun t => Interior.mollify φ δ
    (fun x => g.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n (m + n)) x) t
  have hwt := hmoll g hsupport
  have hlim : ∀ (α : MultiIndex n m) (x : Metric.closedBall A.center A.radius),
      Filter.Tendsto (fun t => coordinateDerivative α (w t) x)
        Filter.atTop (nhds (coordinateDerivative α f x)) := by
    intro α x
    obtain ⟨V, hVχ, hV, hxV⟩ := eventually_nhds_iff.mp (hone x x.property)
    let U := V ∩ B.carrier
    have hU : IsOpen U := hV.inter Metric.isOpen_ball
    have hUB : U ⊆ B.carrier := Set.inter_subset_right
    have hxU : (x : Space n) ∈ U := ⟨hxV, hAB x.property⟩
    have heq : (fun y => g.derivatives
        (⟨fun _ => 0, by simp⟩ : MultiIndex n (m + n)) y)
        =ᵐ[volume.restrict U] f := by
      filter_upwards [ae_restrict_of_ae hzero,
        ae_restrict_of_ae_restrict_of_subset hUB hfu,
        ae_restrict_mem hU.measurableSet] with y hgy hfy hy
      rw [hgy, Set.indicator_of_mem (hUB hy), hVχ y hy.1, one_smul, ← hfy]
    exact Interior.mollify_finite_jet_tendsto U hU f (hf.mono hUB)
      (g.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n (m + n)))
      heq φ hφ hsφ hunit δ hδ α x hxU
  have hR : 0 ≤ L * u.sobolevNorm := mul_nonneg hL.le (Real.sqrt_nonneg _)
  obtain ⟨j, hj, hbound⟩ := htransfer f hf (L * u.sobolevNorm) hR w
    (fun t => (hwt t).1) (fun t => (hwt t).2.1) (fun t => (hwt t).2.2.1)
    (fun t => (hwt t).2.2.2.trans hnorm) hlim
  exact ⟨j, hj, by simpa only [mul_assoc] using hbound⟩

end DedekindZetaZeroFree.KPLocalCubeSobolevJets

end

end

end
