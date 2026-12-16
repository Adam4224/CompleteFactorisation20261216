-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Analysis.SmoothFunctions.CompactOpenHolomorphyAndMeromorphy
section






noncomputable section

namespace DedekindZetaZeroFree.KPContLocalNorm

open MeasureTheory Filter Topology TopologicalSpace

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

structure LocalBall (n : ℕ) where
  dimension_pos : 0 < n
  center : Space n
  radius : ℝ
  radius_pos : 0 < radius

def LocalBall.carrier {n : ℕ} (B : LocalBall n) : Set (Space n) :=
  Metric.ball B.center B.radius

def LocalBall.toOpens {n : ℕ} (B : LocalBall n) : Opens (Space n) :=
  ⟨B.carrier, Metric.isOpen_ball⟩

abbrev MultiIndex (n k : ℕ) :=
  {α : Fin n → Fin (k + 1) // (∑ i, (α i).val) ≤ k}

def MultiIndex.degree {n k : ℕ} (α : MultiIndex n k) : ℕ :=
  ∑ i, (α.val i).val

def MultiIndex.directions {n k : ℕ} (α : MultiIndex n k) : List (Fin n) :=
  (List.finRange n).flatMap (fun i => List.replicate (α.val i).val i)

def coordinateDerivativeList {n : ℕ} : List (Fin n) → (Space n → ℂ) →
    (Space n → ℂ)
  | [], u => u
  | i :: is, u => fun x =>
      fderiv ℝ (coordinateDerivativeList is u) x (EuclideanSpace.single i 1)

def coordinateDerivative {n k : ℕ} (α : MultiIndex n k)
    (u : Space n → ℂ) : Space n → ℂ :=
  coordinateDerivativeList α.directions u

abbrev BallL2 {n : ℕ} (B : LocalBall n) :=
  Lp ℂ 2 (volume.restrict B.carrier)

def IsWeakDerivative {n k : ℕ} (B : LocalBall n) (α : MultiIndex n k)
    (u v : BallL2 B) : Prop :=
  ∀ φ : TestFunction B.toOpens ℂ ⊤,
    (∫ x in B.carrier, u x * coordinateDerivative α (fun y => φ y) x) =
      (-1 : ℂ) ^ α.degree * (∫ x in B.carrier, v x * φ x)

structure IntegerSobolev {n : ℕ} (B : LocalBall n) (k : ℕ) where
  derivatives : MultiIndex n k → BallL2 B
  weak_derivatives : ∀ α : MultiIndex n k,
    IsWeakDerivative B α (derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k))
      (derivatives α)

def IntegerSobolev.normSq {n : ℕ} {B : LocalBall n} {k : ℕ}
    (u : IntegerSobolev B k) : ℝ :=
  ∑ α : MultiIndex n k, ‖u.derivatives α‖ ^ 2

def IntegerSobolev.sobolevNorm {n : ℕ} {B : LocalBall n} {k : ℕ}
    (u : IntegerSobolev B k) : ℝ :=
  Real.sqrt u.normSq

theorem IntegerSobolev.sobolevNorm_sq {n : ℕ} {B : LocalBall n} {k : ℕ}
    (u : IntegerSobolev B k) : u.sobolevNorm ^ 2 = u.normSq := by
  exact Real.sq_sqrt (Finset.sum_nonneg fun α _ => sq_nonneg _)

theorem IntegerSobolev.sobolevNorm_sq_eq_integral {n : ℕ}
    {B : LocalBall n} {k : ℕ} (u : IntegerSobolev B k) :
    u.sobolevNorm ^ 2 =
      ∑ α : MultiIndex n k,
        ∫ x in B.carrier, ‖u.derivatives α x‖ ^ (2 : ℕ) := by
  rw [u.sobolevNorm_sq]
  unfold IntegerSobolev.normSq
  apply Finset.sum_congr rfl
  intro α _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem list_smooth {n : ℕ} (B : LocalBall n)
    (u : Space n → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u B.carrier)
    (l : List (Fin n)) : ContDiffOn ℝ (⊤ : ℕ∞) (coordinateDerivativeList l u) B.carrier := by
  induction l with
  | nil => exact hu
  | cons i is ih =>
    exact (ih.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const

private theorem list_global_smooth {n : ℕ} (u : Space n → ℂ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (l : List (Fin n)) :
    ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivativeList l u) := by
  induction l with
  | nil => exact hu
  | cons i is ih =>
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private theorem list_support {n : ℕ} (u : Space n → ℂ) (l : List (Fin n)) :
    tsupport (coordinateDerivativeList l u) ⊆ tsupport u := by
  induction l with
  | nil => exact Set.Subset.rfl
  | cons i is ih =>
    exact (tsupport_fderiv_apply_subset ℝ _).trans ih

private theorem list_swap {n : ℕ} (B : LocalBall n) (u : Space n → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u B.carrier) (i j : Fin n) (l : List (Fin n)) :
    Set.EqOn (coordinateDerivativeList (i :: j :: l) u)
      (coordinateDerivativeList (j :: i :: l) u) B.carrier := by
  intro x hx
  have hs := (list_smooth B u hu l).contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  have hd : DifferentiableAt ℝ (fderiv ℝ (coordinateDerivativeList l u)) x :=
    (hs.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
  simp only [coordinateDerivativeList, fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_const_apply, ContinuousLinearMap.comp_zero, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.zero_apply, zero_add]
  exact (hs.isSymmSndFDerivAt (by simp)).eq _ _

private theorem list_perm {n : ℕ} (B : LocalBall n) (u : Space n → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u B.carrier) {l m : List (Fin n)} (h : l.Perm m) :
    Set.EqOn (coordinateDerivativeList l u) (coordinateDerivativeList m u) B.carrier := by
  induction h with
  | nil => intro x hx; rfl
  | cons i h ih =>
    intro x hx
    have hh : coordinateDerivativeList _ u =ᶠ[𝓝 x] coordinateDerivativeList _ u :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx) ih
    exact congrArg (fun A => A (EuclideanSpace.single i 1)) (hh.fderiv_eq (𝕜 := ℝ))
  | swap i j l => exact list_swap B u hu j i l
  | trans h h' ih ih' => exact ih.trans ih'

private theorem compact_product_integrable {n : ℕ} (B : LocalBall n) (u g : Space n → ℂ)
    (hu : ContinuousOn u B.carrier) (hg : Continuous g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ B.carrier) : Integrable (fun x => u x * g x) volume := by
  have hp : Continuous (fun x => u x * g x) :=
    (hu.mul hg.continuousOn).continuous_of_tsupport_subset Metric.isOpen_ball
      (tsupport_mul_subset_right.trans hs)
  exact hp.integrable_of_hasCompactSupport hc.mul_left

private theorem first_ibp {n : ℕ} (B : LocalBall n) (u g : Space n → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u B.carrier)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ B.carrier) (i : Fin n) :
    (∫ x in B.carrier, u x * coordinateDerivativeList [i] g x) =
      -(∫ x in B.carrier, coordinateDerivativeList [i] u x * g x) := by
  have hdc : HasCompactSupport (coordinateDerivativeList [i] g) :=
    hc.fderiv_apply ℝ _
  have hds : tsupport (coordinateDerivativeList [i] g) ⊆ B.carrier :=
    (list_support g [i]).trans hs
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Space n))) (v := EuclideanSpace.single i 1)
    (compact_product_integrable B _ g (list_smooth B u hu [i]).continuousOn hg.continuous hc hs)
    (compact_product_integrable B u _ hu.continuousOn (list_global_smooth g hg [i]).continuous hdc hds)
    (compact_product_integrable B u g hu.continuousOn hg.continuous hc hs)
    (fun x hx => (hu.contDiffAt (Metric.isOpen_ball.mem_nhds (hs hx))).differentiableAt (by simp))
    (fun x _ => (hg.differentiable (by simp)).differentiableAt)
  have hl : (∫ x in B.carrier, u x * coordinateDerivativeList [i] g x) =
      ∫ x, u x * coordinateDerivativeList [i] g x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz := image_eq_zero_of_notMem_tsupport (fun hh => hx (hds hh))
    simp [hz]
  have hr : (∫ x in B.carrier, coordinateDerivativeList [i] u x * g x) =
      ∫ x, coordinateDerivativeList [i] u x * g x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz := image_eq_zero_of_notMem_tsupport (fun hh => hx (hs hh))
    simp [hz]
  rw [hl, hr]
  exact h

private theorem list_append {n : ℕ} (l m : List (Fin n)) (u : Space n → ℂ) :
    coordinateDerivativeList (l ++ m) u =
      coordinateDerivativeList l (coordinateDerivativeList m u) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append, coordinateDerivativeList, ih]

private theorem list_ibp {n : ℕ} (B : LocalBall n) (u g : Space n → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u B.carrier)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ B.carrier) (l : List (Fin n)) :
    (∫ x in B.carrier, u x * coordinateDerivativeList l g x) =
      (-1 : ℂ) ^ l.length * (∫ x in B.carrier, coordinateDerivativeList l u x * g x) := by
  induction l generalizing u with
  | nil => simp [coordinateDerivativeList]
  | cons i l ih =>
    have hglc : HasCompactSupport (coordinateDerivativeList l g) :=
      hc.of_isClosed_subset (isClosed_tsupport _) (list_support g l)
    have hgls := (list_support g l).trans hs
    have h1 := first_ibp B u (coordinateDerivativeList l g) hu
      (list_global_smooth g hg l) hglc hgls i
    change (∫ x in B.carrier, u x * coordinateDerivativeList [i] (coordinateDerivativeList l g) x) = _
    rw [h1, ih _ (list_smooth B u hu [i])]
    have heq : Set.EqOn (coordinateDerivativeList l (coordinateDerivativeList [i] u))
        (coordinateDerivativeList (i :: l) u) B.carrier := by
      rw [← list_append]
      exact list_perm B u hu (List.perm_append_comm.trans (by simp))
    have hint : (∫ x in B.carrier, coordinateDerivativeList l (coordinateDerivativeList [i] u) x * g x) =
        ∫ x in B.carrier, coordinateDerivativeList (i :: l) u x * g x := by
      apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
      intro x hx
      exact congrArg (fun z : ℂ => z * g x) (heq hx)
    rw [hint, List.length_cons, pow_succ]
    ring

private theorem directions_length {n k : ℕ} (α : MultiIndex n k) :
    α.directions.length = α.degree := by
  simp [MultiIndex.directions, MultiIndex.degree, List.length_flatMap,
    ← List.ofFn_eq_map, List.sum_ofFn]

theorem smooth_has_integerSobolev_data {n k : ℕ} (B : LocalBall n)
    (u : Space n → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u B.carrier)
    (hL2 : ∀ α : MultiIndex n k,
      MemLp (coordinateDerivative α u) 2 (volume.restrict B.carrier)) :
    ∃ v : IntegerSobolev B k,
      ∀ α : MultiIndex n k,
        v.derivatives α = (hL2 α).toLp (coordinateDerivative α u) := by
  let d : MultiIndex n k → BallL2 B := fun α => (hL2 α).toLp (coordinateDerivative α u)
  have hw : ∀ α : MultiIndex n k,
      IsWeakDerivative B α (d (⟨fun _ => 0, by simp⟩ : MultiIndex n k)) (d α) := by
    intro α φ
    have hzero : coordinateDerivative (⟨fun _ => 0, by simp⟩ : MultiIndex n k) u = u := by
      have hnil : ∀ l : List (Fin n), l.flatMap (fun _ => ([] : List (Fin n))) = [] := by
        intro l
        induction l with
        | nil => rfl
        | cons i l ih => simpa using ih
      simp [coordinateDerivative, MultiIndex.directions, coordinateDerivativeList, hnil]
    have h0 : (fun x => d (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x) =ᵐ[volume.restrict B.carrier] u := by
      simpa only [d, hzero] using (hL2 (⟨fun _ => 0, by simp⟩ : MultiIndex n k)).coeFn_toLp
    have hα : (fun x => d α x) =ᵐ[volume.restrict B.carrier] coordinateDerivative α u :=
      (hL2 α).coeFn_toLp
    have hl : (∫ x in B.carrier, d (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x *
        coordinateDerivative α (fun y => φ y) x) =
        ∫ x in B.carrier, u x * coordinateDerivative α (fun y => φ y) x := by
      apply integral_congr_ae
      filter_upwards [h0] with x hx
      rw [hx]
    have hr : (∫ x in B.carrier, d α x * φ x) =
        ∫ x in B.carrier, coordinateDerivative α u x * φ x := by
      apply integral_congr_ae
      filter_upwards [hα] with x hx
      rw [hx]
    rw [hl, hr]
    simpa only [coordinateDerivative, directions_length] using
      list_ibp B u (fun y => φ y) hu φ.contDiff φ.hasCompactSupport φ.tsupport_subset α.directions
  exact ⟨⟨d, hw⟩, fun _ => rfl⟩

abbrev CompactJets {n : ℕ} (K : Set (Space n)) (m : ℕ) :=
  MultiIndex n m → ContinuousMap K ℂ

 theorem coordinateDerivativeList_smooth {n : ℕ} (B : LocalBall n)
    (u : Space n → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u B.carrier)
    (l : List (Fin n)) : ContDiffOn ℝ (⊤ : ℕ∞) (coordinateDerivativeList l u) B.carrier := by
  induction l with
  | nil => exact hu
  | cons i is ih =>
    exact (ih.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const

def compactJet {n m : ℕ} (B : LocalBall n) (K : Set (Space n))
    (hK : K ⊆ B.carrier) (u : Space n → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u B.carrier) : CompactJets K m := by
  intro α
  exact ⟨fun x => coordinateDerivative α u x,
    ((coordinateDerivativeList_smooth B u hu α.directions).continuousOn.mono hK).restrict⟩

def jetMaxNorm {n m : ℕ} {K : Set (Space n)} (hcompact : IsCompact K)
    (j : CompactJets K m) : ℝ := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hcompact
  exact ‖j‖

def compactJetSeminorm {n : ℕ} (m : ℕ) (B : LocalBall n) (K : Set (Space n))
    (hcompact : IsCompact K) (hK : K ⊆ B.carrier) (u : Space n → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u B.carrier) : ℝ :=
  jetMaxNorm hcompact (compactJet (m := m) B K hK u hu)

def SmoothPowerSeriesOn {n : ℕ} (B : LocalBall n) (z₀ : ℂ) (ρ : ℝ)
    (coeff : ℕ → Space n → ℂ) (f : ℂ → Space n → ℂ) : Prop :=
  (∀ q, ContDiffOn ℝ (⊤ : ℕ∞) (coeff q) B.carrier) ∧
  (∀ z ∈ Metric.ball z₀ ρ, ContDiffOn ℝ (⊤ : ℕ∞) (f z) B.carrier) ∧
  ∀ (K : Set (Space n)), IsCompact K → K ⊆ B.carrier →
    ∀ m : ℕ, ∀ r : ℝ, 0 ≤ r → r < ρ → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ M ≥ N, ∀ z ∈ Metric.closedBall z₀ r,
        ∀ α : MultiIndex n m, ∀ x : K,
          ‖coordinateDerivative α
              (fun y => (∑ q ∈ Finset.range M, (z - z₀) ^ q * coeff q y) - f z y) x‖ < ε

def SmoothCompactOpenHolomorphicOn {n : ℕ} (B : LocalBall n)
    (f : ℂ → Space n → ℂ) (U : Set ℂ) : Prop :=
  ∀ z₀ ∈ U, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball z₀ ρ ⊆ U ∧
    ∃ coeff : ℕ → Space n → ℂ, SmoothPowerSeriesOn B z₀ ρ coeff f

end DedekindZetaZeroFree.KPContLocalNorm

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.EllipticEquations.DivergenceForm.WeakSolutions
section






noncomputable section

namespace DedekindZetaZeroFree.KPContLocalEnergy.SobolevEnergyEstimates.Raw

open MeasureTheory
open KPContLocalNorm

def zeroIndex (n k : ℕ) : MultiIndex n k := ⟨fun _ => 0, by simp⟩

def firstIndex {n : ℕ} (i : Fin n) : MultiIndex n 1 :=
  ⟨fun j => if j = i then 1 else 0, by
    simp only [apply_ite Fin.val, Fin.val_one, Fin.val_zero]
    simp⟩

def value {n k : ℕ} {B : LocalBall n} (u : IntegerSobolev B k) : BallL2 B :=
  u.derivatives (zeroIndex n k)

def gradient {n : ℕ} {B : LocalBall n} (u : IntegerSobolev B 1)
    (i : Fin n) : BallL2 B :=
  u.derivatives (firstIndex i)

structure Coefficients {n : ℕ} (B : LocalBall n) (cρ Cρ κ Λ : ℝ) where
  density : Space n → ℝ
  matrix : Space n → Matrix (Fin n) (Fin n) ℝ
  density_smooth : ContDiffOn ℝ (⊤ : ℕ∞) density B.carrier
  matrix_smooth : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => matrix x i j) B.carrier
  density_bounds : ∀ x ∈ B.carrier, cρ ≤ density x ∧ density x ≤ Cρ
  symmetric : ∀ x ∈ B.carrier, ∀ i j, matrix x i j = matrix x j i
  ellipticity : ∀ x ∈ B.carrier, ∀ ξ : Space n,
    κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, matrix x i j * ξ i * ξ j
  upper_bound : ∀ x ∈ B.carrier, ∀ ξ : Space n,
    (∑ i, ∑ j, matrix x i j * ξ i * ξ j) ≤ Λ * ‖ξ‖ ^ 2

def divergenceOperator {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : Coefficients B cρ Cρ κ Λ) (u : Space n → ℂ) : Space n → ℂ :=
  fun x => -(D.density x : ℂ)⁻¹ * ∑ i,
    fderiv ℝ (fun y => (D.density y : ℂ) *
      ∑ j, (D.matrix y i j : ℂ) * coordinateDerivativeList [j] u y) x
        (EuclideanSpace.single i 1)

def WeakEquation {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : Coefficients B cρ Cρ κ Λ) (z : ℂ)
    (u : IntegerSobolev B 1) (h : BallL2 B) : Prop :=
  ∀ φ : TestFunction B.toOpens ℂ ⊤,
    (∫ x in B.carrier, (D.density x : ℂ) *
      ∑ i, ∑ j, (D.matrix x i j : ℂ) * gradient u j x *
        star (coordinateDerivativeList [i] (fun y => φ y) x)) -
      z * (∫ x in B.carrier, (D.density x : ℂ) * value u x * star (φ x)) =
        ∫ x in B.carrier, (D.density x : ℂ) * h x * star (φ x)

def Represents {n k : ℕ} {B : LocalBall n} (u : IntegerSobolev B k)
    (f : Space n → ℂ) : Prop :=
  ∀ᵐ x ∂volume.restrict B.carrier, value u x = f x

def RepresentsClassicalDerivatives {n k : ℕ} {B : LocalBall n}
    (u : IntegerSobolev B k) (f : Space n → ℂ) : Prop :=
  ∀ α : MultiIndex n k,
    ∀ᵐ x ∂volume.restrict B.carrier, u.derivatives α x = coordinateDerivative α f x

def functionL2Norm {n : ℕ} (B : LocalBall n) (f : Space n → ℂ) : ℝ :=
  Real.sqrt (∫ x in B.carrier, ‖f x‖ ^ 2)

end DedekindZetaZeroFree.KPContLocalEnergy.SobolevEnergyEstimates.Raw

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Sobolev.Embedding.CompactMixedDerivativeBound
section






noncomputable section

namespace DedekindZetaZeroFree.KPLocalCubeSobolevJets

open MeasureTheory KPContLocalNorm

private theorem mixed_smooth {n : ℕ} (l : List (Fin n)) {f : Space n → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivativeList l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private theorem mixed_support {n : ℕ} (l : List (Fin n)) (f : Space n → ℂ) :
    tsupport (coordinateDerivativeList l f) ⊆ tsupport f := by
  induction l with
  | nil => exact Set.Subset.rfl
  | cons i l ih =>
    exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans ih

private theorem mixed_append {n : ℕ} (l k : List (Fin n)) (f : Space n → ℂ) :
    coordinateDerivativeList (l ++ k) f =
      coordinateDerivativeList l (coordinateDerivativeList k f) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append, coordinateDerivativeList, ih]

private theorem mixed_perm {n : ℕ} {l k : List (Fin n)} (hp : l.Perm k)
    {f : Space n → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    coordinateDerivativeList l f = coordinateDerivativeList k f := by
  induction hp with
  | nil => rfl
  | cons i hp ih => simp only [coordinateDerivativeList, ih]
  | swap i j l =>
    have hs := mixed_smooth l hf
    funext x
    simp only [coordinateDerivativeList]
    have hd : Differentiable ℝ (fderiv ℝ (coordinateDerivativeList l f)) :=
      (hs.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable (by norm_num)
    simpa [fderiv_clm_apply (hd x) (differentiableAt_const _)] using
      (hs.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp)).eq
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  | trans hp hq ih ij => exact ih.trans ij

private theorem directions_count {n k : ℕ} (α : MultiIndex n k) (i : Fin n) :
    α.directions.count i = (α.val i).val := by
  rw [MultiIndex.directions, List.count_flatMap, ← List.sum_toFinset _ (List.nodup_finRange n)]
  simp [Function.comp_def, List.count_replicate]

private theorem full_mixed_index {n m : ℕ} (hn : 0 < n) (α : MultiIndex n m)
    {w : Space n → ℂ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
    ∃ β : MultiIndex n (m + n),
      coordinateDerivativeList (List.finRange n) (coordinateDerivative α w) =
        coordinateDerivative β w := by
  classical
  let β : MultiIndex n (m + n) := ⟨fun i => ⟨(α.val i).val + 1, by
    have hi := (α.val i).isLt
    omega⟩, by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
      exact Nat.add_le_add_right α.property n⟩
  refine ⟨β, ?_⟩
  rw [coordinateDerivative, ← mixed_append]
  apply mixed_perm _ hw
  apply List.perm_iff_count.mpr
  intro i
  simp only [List.count_append, List.count_finRange, directions_count]
  change 1 + (α.val i).val = (α.val i).val + 1
  omega

private theorem compact_l1_l2 {n : ℕ} {K : Set (Space n)} (hK : IsCompact K)
    {g : Space n → ℂ} (hg : Continuous g) (hsub : tsupport g ⊆ K) :
    (∫ x, ‖g x‖) ≤ Real.sqrt (volume.real K) * Real.sqrt (∫ x, ‖g x‖ ^ 2) := by
  have hs : HasCompactSupport g := hK.of_isClosed_subset (isClosed_tsupport g) hsub
  have hzero (x) (hx : x ∉ K) : g x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx' => hx (hsub hx'))
  have heq : (∫ x in K, ‖g x‖) = ∫ x, ‖g x‖ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hzero x hx])
  have heq2 : (∫ x in K, ‖g x‖ ^ 2) = ∫ x, ‖g x‖ ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hzero x hx])
  letI : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict K)
    Real.HolderConjugate.two_two
    (f := fun _ : Space n => (1 : ℝ)) (g := fun x => ‖g x‖)
    (Filter.Eventually.of_forall (fun _ => zero_le_one))
    (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    (memLp_const 1) ((hg.memLp_of_hasCompactSupport hs).norm.restrict K)
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  simpa [Real.rpow_two, heq, heq2, integral_const, measureReal_def] using hh

theorem full_mixed_integral_le_sobolev {n : ℕ} (hn : 0 < n)
    (lower upper : Fin n → ℝ) (hbox : ∀ i, lower i < upper i) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Space n → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) w → HasCompactSupport w →
      tsupport w ⊆ {x | ∀ i, lower i < x i ∧ x i < upper i} →
      ∀ α : MultiIndex n m,
        (∫ y, ‖coordinateDerivativeList (List.finRange n)
          (coordinateDerivative α w) y‖) ≤
        C * Real.sqrt (∑ β : MultiIndex n (m + n),
          ∫ y, ‖coordinateDerivative β w y‖ ^ 2) := by
  classical
  let K : Set (Space n) := {x | ∀ i, lower i ≤ x i ∧ x i ≤ upper i}
  have hK : IsCompact K := by
    let e := EuclideanSpace.equiv (Fin n) ℝ
    have hc : IsCompact {x : Fin n → ℝ | ∀ i, x i ∈ Set.Icc (lower i) (upper i)} :=
      isCompact_pi_infinite (fun _ => isCompact_Icc)
    convert hc.image e.symm.continuous using 1
    ext x
    constructor
    · intro hx
      exact ⟨e x, hx, e.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  refine ⟨Real.sqrt (volume.real K) + 1, by positivity, ?_⟩
  intro w hw hcomp hsub α
  obtain ⟨β, hβ⟩ := full_mixed_index hn α hw
  rw [hβ]
  have hd := mixed_smooth β.directions hw
  have hs : tsupport (coordinateDerivative β w) ⊆ K := by
    intro x hx
    have hx' := hsub (mixed_support β.directions w hx)
    exact fun i => ⟨(hx' i).1.le, (hx' i).2.le⟩
  have hle : (∫ y, ‖coordinateDerivative β w y‖ ^ 2) ≤
      ∑ γ : MultiIndex n (m + n), ∫ y, ‖coordinateDerivative γ w y‖ ^ 2 := by
    apply Finset.single_le_sum (f := fun γ : MultiIndex n (m + n) =>
      ∫ y, ‖coordinateDerivative γ w y‖ ^ 2) _ (Finset.mem_univ β)
    intro γ _
    exact integral_nonneg (fun _ => sq_nonneg _)
  calc
    (∫ y, ‖coordinateDerivative β w y‖) ≤
        Real.sqrt (volume.real K) * Real.sqrt (∫ y, ‖coordinateDerivative β w y‖ ^ 2) :=
      compact_l1_l2 hK hd.continuous hs
    _ ≤ (Real.sqrt (volume.real K) + 1) *
        Real.sqrt (∑ γ : MultiIndex n (m + n), ∫ y, ‖coordinateDerivative γ w y‖ ^ 2) := by
      gcongr
      linarith

end DedekindZetaZeroFree.KPLocalCubeSobolevJets

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Sobolev.Embedding.IteratedCoordinateIntegralBound
section






noncomputable section

namespace DedekindZetaZeroFree.KPLocalCubeSobolevJets

open MeasureTheory KPContLocalNorm
open scoped ENNReal

private theorem smooth_list {n : ℕ} (g : Space n → ℂ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (l : List (Fin n)) :
    ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivativeList l g) := by
  induction l with
  | nil => exact hg
  | cons i l ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const
private theorem support_list {n : ℕ} (g : Space n → ℂ)
    (hg : HasCompactSupport g) (l : List (Fin n)) :
    HasCompactSupport (coordinateDerivativeList l g) := by
  induction l with
  | nil => exact hg
  | cons i l ih => exact ih.fderiv_apply ℝ _
private theorem line_bound {n : ℕ} (g : Space n → ℂ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hs : HasCompactSupport g)
    (i : Fin n) (x : Fin n → ℝ) :
    ‖g ((EuclideanSpace.equiv (Fin n) ℝ).symm x)‖ₑ ≤
      ∫⁻ t, ‖coordinateDerivativeList [i] g
        ((EuclideanSpace.equiv (Fin n) ℝ).symm (Function.update x i t))‖ₑ := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let a : ℝ → Space n := fun t => e (Function.update x i t)
  have ha : ContDiff ℝ (⊤ : ℕ∞) a := e.contDiff.comp (contDiff_update _ x i)
  have hs' : HasCompactSupport (g ∘ a) :=
    hs.comp_isClosedEmbedding (e.toHomeomorph.isClosedEmbedding.comp (isClosedEmbedding_update x i))
  have hda (t : ℝ) : HasDerivAt a (EuclideanSpace.single i 1) t := by
    have he : (e : (Fin n → ℝ) → Space n) ∘ Function.update x i = a := rfl
    rw [← he]
    convert e.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x i t) using 1
    simpa [e] using (EuclideanSpace.toLp_single i (1 : ℝ)).symm
  have heq (t : ℝ) : deriv (g ∘ a) t =
      coordinateDerivativeList [i] g (a t) := by
    exact ((hg.differentiable (by simp) (a t)).hasFDerivAt.comp_hasDerivAt t (hda t)).deriv
  have hb := HasCompactSupport.enorm_le_lintegral_Ici_deriv
    ((hg.comp ha).of_le (by simp)) hs' (x i)
  have hx : a (x i) = e x := by simp [a]
  rw [Function.comp_apply, hx] at hb
  exact hb.trans ((lintegral_mono' Measure.restrict_le_self
    (fun t => le_of_eq (congrArg (fun z : ℂ => ‖z‖ₑ) (heq t)))))
private theorem marginal_bound {n : ℕ} (l : List (Fin n)) (hl : l.Nodup)
    (g : Space n → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hs : HasCompactSupport g) (x : Fin n → ℝ) :
    ‖g ((EuclideanSpace.equiv (Fin n) ℝ).symm x)‖ₑ ≤
      (∫⋯∫⁻_l.toFinset,
        (fun y : Fin n → ℝ => ‖coordinateDerivativeList l g
          ((EuclideanSpace.equiv (Fin n) ℝ).symm y)‖ₑ)) x := by
  induction l generalizing g x with
  | nil =>
      simp [coordinateDerivativeList]
  | cons i l ih =>
      have hi : i ∉ l.toFinset := by simpa using (List.nodup_cons.mp hl).1
      have hl' : l.Nodup := hl.tail
      have h0 := ih hl' g hg hs x
      let f : (Fin n → ℝ) → ℝ≥0∞ := fun y =>
        ‖coordinateDerivativeList (i :: l) g
          ((EuclideanSpace.equiv (Fin n) ℝ).symm y)‖ₑ
      have hf : Measurable f := by
        exact ((smooth_list g hg (i :: l)).continuous.comp
          (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous).enorm.measurable
      have h1 :
        (∫⋯∫⁻_l.toFinset, (fun y : Fin n → ℝ =>
          ‖coordinateDerivativeList l g
            ((EuclideanSpace.equiv (Fin n) ℝ).symm y)‖ₑ)) x ≤
        (∫⋯∫⁻_l.toFinset, (fun y : Fin n → ℝ =>
          ∫⁻ t, f (Function.update y i t))) x := by
        apply lmarginal_mono
        intro y
        simpa only [f, coordinateDerivativeList] using
          line_bound (coordinateDerivativeList l g) (smooth_list g hg l)
            (support_list g hs l) i y
      have h2 := lmarginal_insert' (μ := fun _ : Fin n => (volume : Measure ℝ)) f hf hi
      simpa only [List.toFinset_cons, f] using h0.trans (h1.trans_eq (congrFun h2 x).symm)
theorem norm_le_integral_full_mixed_derivative {n : ℕ} (hn : 0 < n)
    (g : Space n → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsupp : HasCompactSupport g) (x : Space n) :
    ‖g x‖ ≤ ∫ y, ‖coordinateDerivativeList (List.finRange n) g y‖ := by
  let f := coordinateDerivativeList (List.finRange n) g
  have hf : Integrable f :=
    (smooth_list g hg _).continuous.integrable_of_hasCompactSupport
      (support_list g hsupp _)
  have hb := marginal_bound (List.finRange n) (List.nodup_finRange n) g hg hsupp
    ((EuclideanSpace.equiv (Fin n) ℝ) x)
  have hl : (List.finRange n).toFinset = Finset.univ := by
    ext i
    simp
  rw [hl, lmarginal_univ] at hb
  have hm := (PiLp.volume_preserving_toLp (Fin n)).lintegral_comp_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    (fun y => ‖f y‖ₑ)
  have hb' : ‖g x‖ₑ ≤ ∫⁻ y : Space n, ‖f y‖ₑ := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply, ← volume_pi] using hb.trans_eq hm
  have hnorm : (∫⁻ y : Space n, ‖f y‖ₑ).toReal = ∫ y : Space n, ‖f y‖ := by
    simpa only [← ofReal_norm] using
      (integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall (fun y => norm_nonneg (f y))) hf.norm.aestronglyMeasurable).symm
  have h := ENNReal.toReal_mono hf.hasFiniteIntegral.ne hb'
  rw [hnorm] at h
  simpa only [enorm_eq_nnnorm, ENNReal.coe_toReal, coe_nnnorm, f] using h

end DedekindZetaZeroFree.KPLocalCubeSobolevJets

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.SmoothFunctions.CompactInteriorCutoffs
section






noncomputable section

namespace DedekindZetaZeroFree.KPCompactInteriorH1

open KPContLocalNorm
open Set Filter Topology MeasureTheory

theorem exists_smooth_cutoff {n : ℕ} (hn : 0 < n)
    (U K : Set (Space n)) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (η : Space n → ℝ) (N : Set (Space n)),
      IsOpen N ∧ K ⊆ N ∧ N ⊆ U ∧
      ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ tsupport η ⊆ U ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ N, η x = 1) ∧
      (∀ (j : Fin n) (x : Space n), x ∈ N →
        fderiv ℝ η x (EuclideanSpace.single j 1) = 0) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space n,
        ‖η x‖ ≤ C ∧ ∀ j : Fin n,
          ‖fderiv ℝ η x (EuclideanSpace.single j 1)‖ ≤ C) := by
  classical

  have hball : ∀ x : K, ∃ e : ℝ, 0 < e ∧ Metric.closedBall (x : Space n) (2 * e) ⊆ U := by
    intro x
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds (hKU x.2))
    exact ⟨δ / 4, by linarith,
      (Metric.closedBall_subset_ball (by linarith)).trans hδU⟩
  choose e he_pos heU using hball

  have hcover : K ⊆ ⋃ x : K, Metric.ball (x : Space n) (e x) := by
    intro x hx
    exact mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (he_pos ⟨x, hx⟩)⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball (x : Space n) (e x))
    (fun _ => Metric.isOpen_ball) hcover

  let bump : ∀ x : K, ContDiffBump (x : Space n) := fun x =>
    { rIn := e x, rOut := 2 * e x, rIn_pos := he_pos x, rIn_lt_rOut := by linarith [he_pos x] }
  let N : Set (Space n) := ⋃ x ∈ t, Metric.ball (x : Space n) (e x)
  let η : Space n → ℝ := fun y => 1 - ∏ x ∈ t, (1 - bump x y)
  have hNopen : IsOpen N := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hηone : ∀ y ∈ N, η y = 1 := by
    intro y hy
    rcases mem_iUnion₂.1 hy with ⟨x, hxt, hyx⟩
    have h1 : bump x y = 1 :=
      (bump x).one_of_mem_closedBall (Metric.mem_closedBall.2 (Metric.mem_ball.1 hyx).le)
    have hz : (∏ z ∈ t, (1 - bump z y)) = 0 := Finset.prod_eq_zero hxt (by rw [h1, sub_self])
    simp only [η, hz, sub_zero]
  have hbumpcont : ∀ x : K, ContDiff ℝ (⊤ : ℕ∞) (fun y => bump x y) := fun x => (bump x).contDiff
  have hcontdiff : ContDiff ℝ (⊤ : ℕ∞) η := by
    have hprod : ContDiff ℝ (⊤ : ℕ∞) (fun y => ∏ x ∈ t, (1 - bump x y)) := by
      have hfun : (fun y => ∏ x ∈ t, (1 - bump x y)) =
          (∏ x ∈ t, fun y => 1 - bump x y) := by
        funext y
        rw [Finset.prod_apply]
      rw [hfun]
      refine Finset.induction_on t ?_ ?_
      · have : (∏ x ∈ (∅ : Finset K), (fun y => 1 - bump x y)) = (1 : Space n → ℝ) := by simp
        rw [this]
        exact contDiff_const
      · intro a s has ih
        rw [Finset.prod_insert has]
        exact (contDiff_const.sub (hbumpcont a)).mul ih
    simpa only [η] using contDiff_const.sub hprod

  have hsupp : Function.support η ⊆ ⋃ x ∈ t, tsupport (bump x) := by
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hcon
    refine hy ?_
    have hb0 : ∀ x ∈ t, bump x y = 0 := by
      intro x hxt
      by_contra hne
      exact hcon (mem_iUnion₂.2 ⟨x, hxt, subset_tsupport _ (Function.mem_support.2 hne)⟩)
    simp only [η]
    have : (∏ x ∈ t, (1 - bump x y)) = 1 :=
      Finset.prod_eq_one fun x hx => by rw [hb0 x hx, sub_zero]
    rw [this, sub_self]
  have hSclosed : IsClosed (⋃ x ∈ t, tsupport (bump x)) :=
    t.finite_toSet.isClosed_biUnion fun _ _ => isClosed_tsupport _
  have hSsub : (⋃ x ∈ t, tsupport (bump x)) ⊆ U := by
    intro y hy
    rcases mem_iUnion₂.1 hy with ⟨x, _, hyx⟩
    rw [ContDiffBump.tsupport_eq] at hyx
    exact heU x hyx
  have hcpt : HasCompactSupport η :=
    IsCompact.of_isClosed_subset
      (t.isCompact_biUnion fun x _ => (bump x).hasCompactSupport)
      (isClosed_tsupport η)
      ((closure_mono hsupp).trans (le_of_eq hSclosed.closure_eq))
  have htsubU : tsupport η ⊆ U :=
    (closure_mono hsupp).trans (by rw [hSclosed.closure_eq]; exact hSsub)
  have h01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1 := by
    intro y
    have hle : (∏ x ∈ t, (1 - bump x y)) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => by have := (bump i).le_one (x := y); linarith)
        (fun i _ => by have := (bump i).nonneg (x := y); linarith)
    have hnn : 0 ≤ ∏ x ∈ t, (1 - bump x y) :=
      Finset.prod_nonneg fun i _ => by have := (bump i).le_one (x := y); linarith
    simp only [η]
    exact ⟨by linarith, by linarith⟩
  have hderiv0 : ∀ (j : Fin n) (y : Space n), y ∈ N →
      fderiv ℝ η y (EuclideanSpace.single j 1) = 0 := by
    intro j y hy
    have heq : η =ᶠ[𝓝 y] Function.const (Space n) (1 : ℝ) := by
      filter_upwards [hNopen.mem_nhds hy] with z hz using hηone z hz
    rw [heq.fderiv_eq, fderiv_const]
    simp

  have hderivcont : Continuous (fun x : Space n => fderiv ℝ η x) :=
    hcontdiff.continuous_fderiv (by simp)
  obtain ⟨C2, hC2⟩ := (hcpt.fderiv ℝ).isCompact.exists_bound_of_continuousOn
    hderivcont.continuousOn
  have hC2' : ∀ x : Space n, ‖fderiv ℝ η x‖ ≤ max C2 0 := by
    intro x
    by_cases hx : x ∈ tsupport (fun x : Space n => fderiv ℝ η x)
    · exact (hC2 x hx).trans (le_max_left _ _)
    · have : fderiv ℝ η x = 0 := by
        by_contra hne
        exact hx (subset_tsupport _ (Function.mem_support.2 hne))
      rw [this]; simp
  refine ⟨η, N, hNopen, ht, ?_, hcontdiff, hcpt, htsubU, h01, hηone, hderiv0, ?_⟩
  · intro y hy
    rcases mem_iUnion₂.1 hy with ⟨x, _, hyx⟩
    exact heU x (Metric.mem_closedBall.2 (by
      have := Metric.mem_ball.1 hyx
      linarith [he_pos x, this]))
  · refine ⟨max 1 (max C2 0), le_trans (le_max_right C2 0) (le_max_right 1 _), fun x => ⟨?_, fun j => ?_⟩⟩
    · rw [Real.norm_eq_abs, abs_of_nonneg (h01 x).1]
      exact (h01 x).2.trans (le_max_left _ _)
    · calc ‖fderiv ℝ η x (EuclideanSpace.single j 1)‖
          ≤ ‖fderiv ℝ η x‖ * ‖EuclideanSpace.single j 1‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ η x‖ := by
            rw [PiLp.norm_single, norm_one, mul_one]
        _ ≤ max C2 0 := hC2' x
        _ ≤ max 1 (max C2 0) := le_max_right _ _

end DedekindZetaZeroFree.KPCompactInteriorH1

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.LineBundles.ContinuousCovariance
section






noncomputable section
namespace DedekindZetaZeroFree.KPContActualLocalSolutionFamily.CoefficientRestriction
open MeasureTheory KPContLocalNorm

theorem continuous_covariance_of_ae {n : ℕ} (A : LocalBall n)
    (τ : Space n → Space n) (hτ : Continuous τ)
    (hτμ : QuasiMeasurePreserving τ volume volume)
    (q f : Space n → ℂ) (hf : ContinuousOn f A.carrier)
    (hrep : f =ᵐ[volume.restrict A.carrier] q) (χ : ℂ)
    (hcov : ∀ᵐ p ∂volume.restrict (A.carrier ∩ τ ⁻¹' A.carrier),
      q (τ p) = χ * q p) :
    ∀ p ∈ A.carrier ∩ τ ⁻¹' A.carrier, f (τ p) = χ * f p := by
  have hball : IsOpen A.carrier := Metric.isOpen_ball
  have hU : IsOpen (A.carrier ∩ τ ⁻¹' A.carrier) := hball.inter (hball.preimage hτ)
  have hmaps : Set.MapsTo τ (A.carrier ∩ τ ⁻¹' A.carrier) A.carrier := fun _ hx => hx.2

  have h1 : f =ᵐ[volume.restrict (A.carrier ∩ τ ⁻¹' A.carrier)] q :=
    ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hrep
  have hqmp : QuasiMeasurePreserving τ
      (volume.restrict (A.carrier ∩ τ ⁻¹' A.carrier)) (volume.restrict A.carrier) :=
    hτμ.restrict hmaps
  have h3 : f ∘ τ =ᵐ[volume.restrict (A.carrier ∩ τ ⁻¹' A.carrier)] q ∘ τ :=
    hqmp.ae_eq_comp hrep
  have h4 : (fun p => f (τ p)) =ᵐ[volume.restrict (A.carrier ∩ τ ⁻¹' A.carrier)]
      (fun p => χ * f p) :=
    (h3.trans hcov).trans h1.mul_left.symm

  have hcont1 : ContinuousOn (fun p => f (τ p)) (A.carrier ∩ τ ⁻¹' A.carrier) :=
    hf.comp hτ.continuousOn hmaps
  have hcont2 : ContinuousOn (fun p => χ * f p) (A.carrier ∩ τ ⁻¹' A.carrier) :=
    continuousOn_const.mul (hf.mono Set.inter_subset_left)
  exact fun p hp => Measure.eqOn_open_of_ae_eq h4 hU hcont1 hcont2 hp

end DedekindZetaZeroFree.KPContActualLocalSolutionFamily.CoefficientRestriction

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Sobolev.Approximation.CompactInteriorH1Density
section






noncomputable section

namespace DedekindZetaZeroFree.KPContLocalEnergy.SobolevEnergyEstimates

open MeasureTheory KPContLocalNorm Raw Filter Topology

namespace CompactApproximation

open scoped Convolution Pointwise

def compactZeroExtension {n : ℕ} {B : LocalBall n} (K : Set (Space n))
    (f : BallL2 B) : Space n → ℂ := K.indicator (fun x => f x)

theorem compactZeroExtension_memLp {n : ℕ} {B : LocalBall n}
    {K : Set (Space n)} (hK : IsCompact K) (hKB : K ⊆ B.carrier) (f : BallL2 B) :
    MemLp (compactZeroExtension K f) 2 volume := by
  apply (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2
  exact (Lp.memLp f).mono_measure (Measure.restrict_mono hKB le_rfl)

theorem compactZeroExtension_ae {n : ℕ} {B : LocalBall n}
    {K : Set (Space n)} (f : BallL2 B)
    (hf : ∀ᵐ x ∂volume.restrict B.carrier, x ∉ K → f x = 0) :
    compactZeroExtension K f =ᵐ[volume.restrict B.carrier] fun x => f x := by
  filter_upwards [hf] with x hx
  by_cases h : x ∈ K
  · simp [compactZeroExtension, h]
  · simp [compactZeroExtension, h, hx h]

theorem compactZeroExtension_tsupport {n : ℕ} {B : LocalBall n}
    {K : Set (Space n)} (hK : IsCompact K) (f : BallL2 B) :
    tsupport (compactZeroExtension K f) ⊆ K := by
  exact closure_minimal Set.support_indicator_subset hK.isClosed

theorem compactZeroExtension_hasCompactSupport {n : ℕ} {B : LocalBall n}
    {K : Set (Space n)} (hK : IsCompact K) (f : BallL2 B) :
    HasCompactSupport (compactZeroExtension K f) :=
  hK.of_isClosed_subset isClosed_closure (compactZeroExtension_tsupport hK f)

theorem convolution_tsupport_subset_thickening {n : ℕ}
    (φ : ContDiffBump (0 : Space n)) {g : Space n → ℂ}
    {K : Set (Space n)} (hK : IsCompact K) (hg : tsupport g ⊆ K)
    {δ : ℝ} (hδ : φ.rOut ≤ δ) :
    tsupport (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ⊆
      Metric.cthickening δ K := by
  apply closure_minimal _ Metric.isClosed_cthickening
  intro x hx
  have hs := support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hx
  rcases Set.mem_add.mp hs with ⟨a, ha, b, hb, rfl⟩
  have ha' : ‖a‖ ≤ δ := by
    rw [φ.support_normed_eq, Metric.mem_ball, dist_zero_right] at ha
    exact ha.le.trans hδ
  apply Metric.mem_cthickening_of_dist_le (a + b) b δ K (hg (subset_closure hb))
  simpa [dist_eq_norm] using ha'

def mollifiedTest {n : ℕ} {B : LocalBall n} {K : Set (Space n)}
    (hK : IsCompact K) (hKB : K ⊆ B.carrier) (f : BallL2 B)
    (φ : ContDiffBump (0 : Space n)) {δ : ℝ} (hδ : φ.rOut ≤ δ)
    (hδB : Metric.cthickening δ K ⊆ B.carrier) : TestFunction B.toOpens ℂ ⊤ := by
  let g := compactZeroExtension K f
  refine ⟨φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g, ?_, ?_, ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      ((compactZeroExtension_memLp hK hKB f).locallyIntegrable (by norm_num))
  · exact φ.hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      (compactZeroExtension_hasCompactSupport hK f)
  · exact (convolution_tsupport_subset_thickening φ hK
      (compactZeroExtension_tsupport hK f) hδ).trans hδB

theorem integral_norm_sq_sub_eq {n : ℕ} (B : LocalBall n)
    (g : Space n → ℂ) (hg : MemLp g 2 (volume.restrict B.carrier))
    (f : BallL2 B) :
    (∫ x in B.carrier, ‖g x - f x‖ ^ 2) = ‖hg.toLp g - f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hg.toLp g) f, hg.coeFn_toLp] with x hx hgx
  simp only [Pi.sub_apply] at hx
  rw [hx, hgx]

theorem integral_norm_sq_sub_tendsto {n : ℕ} (B : LocalBall n)
    (g : ℕ → Space n → ℂ) (hg : ∀ m, MemLp (g m) 2 (volume.restrict B.carrier))
    (f : BallL2 B) (h : Tendsto (fun m => (hg m).toLp (g m)) atTop (𝓝 f)) :
    Tendsto (fun m => ∫ x in B.carrier, ‖g m x - f x‖ ^ 2) atTop (𝓝 0) := by
  simp_rw [integral_norm_sq_sub_eq B _ (hg _) f]
  simpa using (h.sub (tendsto_const_nhds (x := f))).norm.pow 2

def shrinkingBump {n : ℕ} (δ : ℝ) (hδ : 0 < δ) (m : ℕ) :
    ContDiffBump (0 : Space n) :=
  ⟨(δ / (m + 1 : ℝ)) / 2, δ / (m + 1 : ℝ),
    half_pos (div_pos hδ (by positivity)),
    half_lt_self (div_pos hδ (by positivity))⟩

theorem shrinkingBump_rOut_le {n : ℕ} (δ : ℝ) (hδ : 0 < δ) (m : ℕ) :
    (shrinkingBump (n := n) δ hδ m).rOut ≤ δ := by
  change δ / (m + 1 : ℝ) ≤ δ
  exact div_le_self hδ.le (by have := Nat.cast_nonneg (α := ℝ) m; linarith)

theorem shrinkingBump_rOut_tendsto {n : ℕ} (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun m => (shrinkingBump (n := n) δ hδ m).rOut) atTop (𝓝 0) := by
  change Tendsto (fun m : ℕ => δ / (m + 1 : ℝ)) atTop (𝓝 0)
  exact (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).const_div_atTop δ

theorem exists_mollifiedTest_ae_tendsto {n : ℕ} (B : LocalBall n)
    (f : BallL2 B) (K : Set (Space n)) (hK : IsCompact K) (hKB : K ⊆ B.carrier)
    (hf : ∀ᵐ x ∂volume.restrict B.carrier, x ∉ K → f x = 0) :
    ∃ ψ : ℕ → TestFunction B.toOpens ℂ ⊤,
      ∀ᵐ x ∂volume.restrict B.carrier,
        Tendsto (fun m => ψ m x) atTop (𝓝 (f x)) := by
  obtain ⟨δ, hδ, hδB⟩ := hK.exists_cthickening_subset_open Metric.isOpen_ball hKB
  let ψ : ℕ → TestFunction B.toOpens ℂ ⊤ := fun m =>
    mollifiedTest hK hKB f (shrinkingBump δ hδ m)
      (shrinkingBump_rOut_le δ hδ m) hδB
  refine ⟨ψ, ?_⟩
  have hc := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : Measure (Space n))) (φ := shrinkingBump δ hδ)
    (K := 2) (shrinkingBump_rOut_tendsto δ hδ)
    (Eventually.of_forall (fun m => by
      change δ / (m + 1 : ℝ) ≤ 2 * (δ / (m + 1 : ℝ) / 2)
      linarith)) ((compactZeroExtension_memLp hK hKB f).locallyIntegrable (by norm_num))
  filter_upwards [ae_restrict_of_ae hc, compactZeroExtension_ae f hf] with x hx heq
  change Tendsto (fun m =>
    (ContDiffBump.normed (shrinkingBump δ hδ m) volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] compactZeroExtension K f) x)
    atTop (𝓝 (f x))
  rw [heq] at hx
  exact hx

def translateL2 {n : ℕ} (f : Lp ℂ 2 (volume : Measure (Space n))) (t : Space n) :
    Lp ℂ 2 (volume : Measure (Space n)) :=
  Lp.compMeasurePreserving (fun x => x - t) (measurePreserving_sub_right volume t) f

 theorem translateL2_continuous {n : ℕ} (f : Lp ℂ 2 (volume : Measure (Space n))) :
    Continuous (translateL2 f) := by
  let g : Space n → C(Space n, Space n) := fun t => ⟨fun x => x - t, by fun_prop⟩
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : Space n × Space n => p.2 - p.1)
    fun_prop
  exact continuous_const.compMeasurePreservingLp hg
    (fun t => measurePreserving_sub_right volume t) (by norm_num)

@[simp] theorem translateL2_zero {n : ℕ} (f : Lp ℂ 2 (volume : Measure (Space n))) :
    translateL2 f 0 = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume (0 : Space n))] with x hx
  simpa [translateL2] using hx

 theorem translateL2_norm {n : ℕ} (f : Lp ℂ 2 (volume : Measure (Space n))) (t : Space n) :
    ‖translateL2 f t‖ = ‖f‖ := by
  exact Lp.norm_compMeasurePreserving f (measurePreserving_sub_right volume t)

 theorem averaged_translateL2_tendsto {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (Space n)))
    (φ : ℕ → ContDiffBump (0 : Space n))
    (hφ : Tendsto (fun m => (φ m).rOut) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ t, (φ m).normed volume t • translateL2 f t) atTop (𝓝 f) := by
  have h := ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := (volume : Measure (Space n))) hφ
    ((translateL2_continuous f).comp continuous_neg) (0 : Space n)
  simpa [convolution_def, ContinuousLinearMap.lsmul_apply] using h

theorem coordinateDerivativeList_singleton_mollification {n : ℕ}
    (φ : ContDiffBump (0 : Space n)) (g : Space n → ℂ)
    (hg : LocallyIntegrable g volume) (i : Fin n) (x : Space n) :
    coordinateDerivativeList [i]
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x =
      ((fun y => fderiv ℝ (φ.normed volume) y (EuclideanSpace.single i 1))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (φ.normed volume) := φ.contDiff_normed
  simp only [coordinateDerivativeList]
  rw [(φ.hasCompactSupport_normed.hasFDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (hs.of_le (by simp)) hg x).fderiv]
  unfold convolution
  have hi := (φ.hasCompactSupport_normed.fderiv ℝ).convolutionExists_left
    (ContinuousLinearMap.precompL (Space n) (ContinuousLinearMap.lsmul ℝ ℝ))
    (hs.fderiv_right (m := (1 : ℕ∞)) (by simp)).continuous hg x
  rw [ContinuousLinearMap.integral_apply hi]
  simp only [ContinuousLinearMap.precompL_apply]

theorem bounded_continuous_mollification_integral_tendsto {n : ℕ} (B : LocalBall n)
    (g : Space n → ℂ) (hg : Continuous g) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x, ‖g x‖ ≤ C) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun m => ∫ x in B.carrier,
      ‖(ContDiffBump.normed (shrinkingBump δ hδ m) volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x‖ ^ 2)
      atTop (𝓝 0) := by
  let c := fun m => ContDiffBump.normed (shrinkingBump (n := n) δ hδ m) volume
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hc : ∀ m, Continuous (c m) := fun m =>
    (shrinkingBump δ hδ m).hasCompactSupport_normed.continuous_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ((shrinkingBump δ hδ m).contDiff_normed (n := (⊤ : ℕ∞))).continuous
      hg.locallyIntegrable
  have hf : ∀ x, Tendsto (fun m => c m x) atTop (𝓝 (g x)) := fun x =>
    ContDiffBump.convolution_tendsto_right_of_continuous
      (μ := (volume : Measure (Space n)))
      (shrinkingBump_rOut_tendsto δ hδ) hg x
  have hcbound : ∀ m x, ‖c m x - g x‖ ≤ 2 * C := by
    intro m x
    rw [← dist_eq_norm]
    apply (shrinkingBump δ hδ m).dist_normed_convolution_le hg.aestronglyMeasurable
    intro y hy
    calc dist (g y) (g x) ≤ ‖g y‖ + ‖g x‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 * C := by linarith [hbound y, hbound x]
  have hm : volume B.carrier < ⊤ :=
    (Metric.isBounded_ball (x := B.center) (r := B.radius)).measure_lt_top
  letI : IsFiniteMeasure (volume.restrict B.carrier) := ⟨by simpa using hm⟩
  have ht := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict B.carrier) (f := fun _ => (0 : ℝ))
    (fun _ => (2 * C) ^ 2)
    (fun m => (((hc m).sub hg).norm.pow 2).aestronglyMeasurable)
    (integrable_const _) (fun m => Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hcbound m x) 2))
    (Eventually.of_forall (fun x => by
      simpa using ((hf x).sub (tendsto_const_nhds (x := g x))).norm.pow 2))
  simpa only [integral_zero, Pi.sub_apply, Pi.pow_apply, Function.comp_apply] using ht
private theorem derivative_support {n : ℕ} (l : List (Fin n)) (f : Space n → ℂ) :
    tsupport (coordinateDerivativeList l f) ⊆ tsupport f := by
  induction l with
  | nil => exact Set.Subset.rfl
  | cons i l ih =>
      exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans ih

theorem weak_derivatives_zero_off_compact {n : ℕ} (B : LocalBall n)
    (w : IntegerSobolev B 1) (K : Set (Space n)) (hK : IsCompact K)
    (hw : ∀ᵐ x ∂volume.restrict B.carrier, x ∉ K → value w x = 0)
    (α : MultiIndex n 1) :
    ∀ᵐ x ∂volume.restrict B.carrier, x ∉ K → w.derivatives α x = 0 := by
  have hopen : IsOpen (B.carrier \ K) := Metric.isOpen_ball.sdiff hK.isClosed
  have h := hopen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (μ := volume.restrict B.carrier) (f := fun x => w.derivatives α x)
    (((Lp.memLp (w.derivatives α)).locallyIntegrable (by norm_num)).locallyIntegrableOn _)
  have heq : ∀ g : Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      tsupport g ⊆ B.carrier \ K →
      (∫ x in B.carrier, g x • w.derivatives α x) = 0 := by
    intro g hg hgc hgs
    have hcast : ContDiff ℝ (⊤ : ℕ∞) (fun x => (g x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hg
    have hsupp : tsupport (fun x => (g x : ℂ)) = tsupport g := by
      unfold tsupport
      congr 1
      ext x
      simp
    let ψ : TestFunction B.toOpens ℂ ⊤ :=
      ⟨fun x => (g x : ℂ), hcast, by change IsCompact _; rw [hsupp]; exact hgc, fun x hx => (hgs (hsupp ▸ hx)).1⟩
    have hweak := w.weak_derivatives α ψ
    have hleft : (∫ x in B.carrier,
        value w x * coordinateDerivative α (fun y => ψ y) x) = 0 := by
      apply integral_eq_zero_of_ae
      change ∀ᵐ x ∂volume.restrict B.carrier, _ = 0
      filter_upwards [hw] with x hx
      by_cases hxK : x ∈ K
      · have hxnot : x ∉ tsupport (coordinateDerivative α (fun y => ψ y)) := by
          intro hh
          have hh' := hgs (hsupp ▸ derivative_support α.directions (fun y => ψ y) hh)
          exact hh'.2 hxK
        rw [image_eq_zero_of_notMem_tsupport hxnot, mul_zero]
      · rw [hx hxK, zero_mul]
    change (∫ x in B.carrier, value w x * coordinateDerivative α (fun y => ψ y) x) =
      (-1 : ℂ) ^ α.degree * (∫ x in B.carrier, w.derivatives α x * (g x : ℂ)) at hweak
    rw [hleft] at hweak
    have hr : (∫ x in B.carrier, w.derivatives α x * (g x : ℂ)) = 0 :=
      (mul_eq_zero.mp hweak.symm).resolve_left (pow_ne_zero _ (by norm_num))
    simpa only [Complex.real_smul, mul_comm] using hr
  have ha := h heq
  filter_upwards [ha, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hxB
  exact fun hxK => hx ⟨hxB, hxK⟩
private theorem coordinateDerivativeList_congr_nhds {n : ℕ} (l : List (Fin n))
    {f g : Space n → ℂ} {x : Space n} (h : f =ᶠ[𝓝 x] g) :
    coordinateDerivativeList l f =ᶠ[𝓝 x] coordinateDerivativeList l g := by
  induction l with
  | nil => exact h
  | cons i l ih =>
      filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
      exact congrArg (fun L => L (EuclideanSpace.single i 1)) hy

private theorem integral_compactZeroExtension_mul {n : ℕ} {B : LocalBall n}
    {K : Set (Space n)} (hK : IsCompact K) (hKB : K ⊆ B.carrier)
    (f : BallL2 B) (hf : ∀ᵐ x ∂volume.restrict B.carrier, x ∉ K → f x = 0)
    (g : Space n → ℂ) :
    (∫ x, compactZeroExtension K f x * g x) = ∫ x in B.carrier, f x * g x := by
  have hglobal : (∫ x, compactZeroExtension K f x * g x) =
      ∫ x in B.carrier, compactZeroExtension K f x * g x := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hxK : x ∉ K := fun h => hx (hKB h)
    simp [compactZeroExtension, hxK]
  rw [hglobal]
  apply integral_congr_ae
  filter_upwards [compactZeroExtension_ae f hf] with x hx
  rw [hx]

theorem compactZeroExtension_weak_identity {n : ℕ} (B : LocalBall n)
    (w : IntegerSobolev B 1) (K : Set (Space n)) (hK : IsCompact K)
    (hKB : K ⊆ B.carrier)
    (hw : ∀ᵐ x ∂volume.restrict B.carrier, x ∉ K → value w x = 0)
    (α : MultiIndex n 1) (φ : Space n → ℂ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    (∫ x, compactZeroExtension K (value w) x * coordinateDerivative α φ x) =
      (-1 : ℂ) ^ α.degree *
        (∫ x, compactZeroExtension K (w.derivatives α) x * φ x) := by
  obtain ⟨r, hr, hKr⟩ := exists_pos_lt_subset_ball B.radius_pos hK.isClosed hKB
  let χ : ContDiffBump B.center :=
    ⟨r, (r + B.radius) / 2, hr.1, by linarith [hr.2]⟩
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun x => (χ x : ℂ) * φ x) :=
    (Complex.ofRealCLM.contDiff.comp χ.contDiff).mul hφ
  have hsupp : tsupport (fun x => (χ x : ℂ) * φ x) ⊆ tsupport χ := by
    apply closure_minimal _ isClosed_closure
    intro x hx
    apply subset_closure
    simp only [Function.mem_support] at hx ⊢
    exact fun hz => hx (by simp [hz])
  have hχB : tsupport χ ⊆ B.carrier := by
    rw [χ.tsupport_eq]
    apply Metric.closedBall_subset_ball
    change (r + B.radius) / 2 < B.radius
    linarith [hr.2]
  let ψ : TestFunction B.toOpens ℂ ⊤ :=
    ⟨fun x => (χ x : ℂ) * φ x, hsmooth,
      χ.hasCompactSupport.isCompact.of_isClosed_subset isClosed_closure hsupp,
      hsupp.trans hχB⟩
  have hψ : ∀ x ∈ K, (fun y => ψ y) =ᶠ[𝓝 x] φ := by
    intro x hx
    filter_upwards [Metric.isOpen_ball.mem_nhds (hKr hx)] with y hy
    change (χ y : ℂ) * φ y = φ y
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
    simp
  rw [integral_compactZeroExtension_mul hK hKB (value w) hw,
    integral_compactZeroExtension_mul hK hKB (w.derivatives α)
      (weak_derivatives_zero_off_compact B w K hK hw α)]
  have heq := w.weak_derivatives α ψ
  change (∫ x in B.carrier, value w x * coordinateDerivative α (fun y => ψ y) x) =
    (-1 : ℂ) ^ α.degree * (∫ x in B.carrier, w.derivatives α x * ψ x) at heq
  have hleft : (∫ x in B.carrier, value w x * coordinateDerivative α φ x) =
      ∫ x in B.carrier, value w x * coordinateDerivative α (fun y => ψ y) x := by
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    by_cases hxK : x ∈ K
    · simp only [coordinateDerivative]; rw [(coordinateDerivativeList_congr_nhds α.directions (hψ x hxK)).eq_of_nhds]
    · rw [hx hxK, zero_mul, zero_mul]
  have hright : (∫ x in B.carrier, w.derivatives α x * φ x) =
      ∫ x in B.carrier, w.derivatives α x * ψ x := by
    apply integral_congr_ae
    filter_upwards [weak_derivatives_zero_off_compact B w K hK hw α] with x hx
    by_cases hxK : x ∈ K
    · rw [(hψ x hxK).eq_of_nhds]
    · rw [hx hxK, zero_mul, zero_mul]
  rw [hleft, hright]
  exact heq
theorem directions_length_h1 {n : ℕ} (α : MultiIndex n 1) : α.directions.length = α.degree := by
  simp only [MultiIndex.directions, MultiIndex.degree, List.length_flatMap, List.map_map,
    List.length_replicate, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

theorem coordinateDerivativeList_reflected_bump {n : ℕ} (φ : ContDiffBump (0 : Space n)) (x y : Space n) (i : Fin n) :
    coordinateDerivativeList [i] (fun z => (φ.normed volume (x - z) : ℂ)) y =
      -(fderiv ℝ (φ.normed volume) (x-y) (EuclideanSpace.single i 1) : ℂ) := by
  simp only [coordinateDerivativeList]
  have hd := (φ.contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))).differentiable (by simp)
  have h := Complex.ofRealCLM.hasFDerivAt.comp y
    ((hd (x-y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x))
  have he : fderiv ℝ (fun z => (φ.normed volume (x - z) : ℂ)) y =
      Complex.ofRealCLM.comp ((fderiv ℝ (φ.normed volume) (x-y)).comp
        (-ContinuousLinearMap.id ℝ (Space n))) := h.fderiv
  rw [he]
  simp
theorem coordinateDerivative_mollification {n : ℕ} (B : LocalBall n)
    (w : IntegerSobolev B 1) (K : Set (Space n)) (hK : IsCompact K)
    (hKB : K ⊆ B.carrier)
    (hw : ∀ᵐ x ∂volume.restrict B.carrier, x ∉ K → value w x = 0)
    (α : MultiIndex n 1) (φ : ContDiffBump (0 : Space n)) (x : Space n) :
    coordinateDerivative α
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        compactZeroExtension K (value w)) x =
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        compactZeroExtension K (w.derivatives α)) x := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun z => (φ.normed volume (x - z) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((φ.contDiff_normed).comp (contDiff_const.sub contDiff_id))
  have heq := compactZeroExtension_weak_identity B w K hK hKB hw α _ hs
  have hlen : α.directions.length ≤ 1 := by
    rw [directions_length_h1]; exact α.property
  obtain hnil | ⟨i, hi⟩ : α.directions = [] ∨ ∃ i, α.directions = [i] := by
    cases hl : α.directions with
    | nil => exact Or.inl rfl
    | cons i l =>
      right
      have : l = [] := by cases l <;> simp_all
      exact ⟨i, by simp [this]⟩
  · have hdeg : α.degree = 0 := by simpa [hnil] using (directions_length_h1 α).symm
    simp only [coordinateDerivative, hnil, coordinateDerivativeList, hdeg, pow_zero, one_mul] at heq ⊢
    rw [convolution_eq_swap, convolution_eq_swap]
    simpa only [ContinuousLinearMap.lsmul_apply, Complex.real_smul, mul_comm] using heq
  · have hdeg : α.degree = 1 := by simpa [hi] using (directions_length_h1 α).symm
    simp only [coordinateDerivative, hi, hdeg, pow_one] at heq ⊢
    simp_rw [coordinateDerivativeList_reflected_bump, mul_neg] at heq
    rw [integral_neg] at heq
    have hid := coordinateDerivativeList_singleton_mollification φ
      (compactZeroExtension K (value w))
      ((compactZeroExtension_memLp hK hKB (value w)).locallyIntegrable (by norm_num)) i x
    rw [hid, convolution_eq_swap, convolution_eq_swap]
    simp only [neg_one_mul] at heq
    have heq' := neg_injective heq
    simpa only [ContinuousLinearMap.lsmul_apply, Complex.real_smul, mul_comm] using heq'
theorem averaged_translateL2_integrable {n : ℕ}
    (f : Lp ℂ 2 (volume : Measure (Space n))) (φ : ContDiffBump (0 : Space n)) :
    Integrable (fun t => φ.normed volume t • translateL2 f t) volume := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (φ.contDiff_normed (n := (⊤ : ℕ∞))).continuous.smul (translateL2_continuous f)
  · exact φ.hasCompactSupport_normed.smul_right

 theorem averaged_translateL2_ae {n : ℕ} (g : Space n → ℂ) (hg : MemLp g 2 volume)
    (hg1 : Integrable g volume) (φ : ContDiffBump (0 : Space n)) :
    (∫ t, φ.normed volume t • translateL2 (hg.toLp g) t) =ᵐ[volume]
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) := by
  let f := hg.toLp g
  let a : Lp ℂ 2 (volume : Measure (Space n)) := ∫ t, φ.normed volume t • translateL2 f t
  let c := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hc : Continuous c := φ.hasCompactSupport_normed.continuous_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (φ.contDiff_normed (n := (⊤ : ℕ∞))).continuous hg1.locallyIntegrable
  apply ae_eq_of_integral_contDiff_smul_eq (Lp.memLp a |>.locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro q hq hqc
  have hqLp : MemLp (fun x => (q x : ℂ)) 2 (volume : Measure (Space n)) :=
    (Complex.continuous_ofReal.comp hq.continuous).memLp_of_hasCompactSupport
      (hqc.comp_left rfl)
  let Q := hqLp.toLp (fun x => (q x : ℂ))
  let L := (ContinuousLinearMap.mul ℂ ℂ).lpPairing (volume : Measure (Space n)) 2 2
  have hpair (v : Lp ℂ 2 (volume : Measure (Space n))) :
      L v Q = ∫ x, q x • v x := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hqLp.coeFn_toLp] with x hx
    simp [Q, hx, Complex.real_smul, mul_comm]
  have hbase := (φ.integrable_normed (μ := (volume : Measure (Space n)))).convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hg1
  obtain ⟨C, hC⟩ := (hqc.isCompact_range hq.continuous).isBounded.exists_norm_le
  have hC' (x : Space n) : ‖q x‖ ≤ C := hC _ (Set.mem_range_self x)
  have htriple : Integrable (fun p : Space n × Space n =>
      q p.1 • (φ.normed volume p.2 • g (p.1 - p.2))) (volume.prod volume) := by
    exact hbase.bdd_smul C (hq.continuous.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall (fun p => hC' p.1))
  have ht (t : Space n) : L (translateL2 f t) Q = ∫ x, q x • g (x - t) := by
    rw [hpair]
    apply integral_congr_ae
    have he := Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume t)
    have hf := (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae (hg.coeFn_toLp)
    filter_upwards [he, hf] with x hx hxg
    simp only [Function.comp_apply] at hx
    change q x • ((Lp.compMeasurePreserving (fun x => x - t) _ f) x) = _
    rw [hx]
    change q x • ((hg.toLp g) (x - t)) = _
    rw [hxg]
  rw [← hpair a]
  change L a Q = _
  rw [show L a Q = (L.flip Q) a from rfl]
  dsimp only [a]
  rw [← ContinuousLinearMap.integral_comp_comm _ (averaged_translateL2_integrable f φ)]
  simp only [ContinuousLinearMap.flip_apply]
  have hs (t : Space n) : L (φ.normed volume t • translateL2 f t) Q =
      φ.normed volume t • L (translateL2 f t) Q :=
    (L.flip Q).restrictScalars ℝ |>.map_smul _ _
  simp_rw [hs, ht, ← integral_smul]
  have hswap : Integrable (Function.uncurry fun t x =>
      φ.normed volume t • q x • g (x - t)) (volume.prod volume) := by
    convert htriple.swap using 1
    ext p
    exact smul_comm _ _ _
  rw [integral_integral_swap hswap]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [c, convolution_def, ContinuousLinearMap.lsmul_apply]
    rw [← integral_smul]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => smul_comm _ _ _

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

private theorem compactZeroExtension_integrable {n : ℕ} {B : LocalBall n}
    {K : Set (Space n)} (hK : IsCompact K) (hKB : K ⊆ B.carrier) (f : BallL2 B) :
    Integrable (compactZeroExtension K f) volume := by
  apply (integrableOn_iff_integrable_of_support_subset
    (Set.support_indicator_subset : Function.support (compactZeroExtension K f) ⊆ K)).mp
  exact ((compactZeroExtension_memLp hK hKB f).locallyIntegrable (by norm_num)).integrableOn_isCompact hK

private theorem mollification_L2 {n : ℕ} (B : LocalBall n)
    (f : BallL2 B) (K : Set (Space n)) (hK : IsCompact K) (hKB : K ⊆ B.carrier)
    (hf : ∀ᵐ x ∂volume.restrict B.carrier, x ∉ K → f x = 0)
    (φ : ℕ → ContDiffBump (0 : Space n))
    (hφ : Tendsto (fun m => (φ m).rOut) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x in B.carrier,
      ‖((φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        compactZeroExtension K f) x - f x‖ ^ 2) atTop (𝓝 0) := by
  let g := compactZeroExtension K f
  have hg := compactZeroExtension_memLp hK hKB f
  let a := fun m => ∫ t, (φ m).normed volume t • translateL2 (hg.toLp g) t
  let c := fun m => (φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hae : ∀ m, a m =ᵐ[volume] c m := fun m =>
    averaged_translateL2_ae g hg (compactZeroExtension_integrable hK hKB f) (φ m)
  have hc : ∀ m, MemLp (c m) 2 (volume.restrict B.carrier) := fun m =>
    (MemLp.ae_eq (hae m) (Lp.memLp (a m))).restrict _
  let R := LpToLpRestrictCLM (Space n) ℂ ℝ volume 2 B.carrier
  have heq : ∀ m, (hc m).toLp (c m) = R (a m) := by
    intro m
    apply Lp.ext
    filter_upwards [(hc m).coeFn_toLp,
      LpToLpRestrictCLM_coeFn ℝ B.carrier (a m), ae_restrict_of_ae (hae m)] with x hx hy hz
    exact hx.trans (hz.symm.trans hy.symm)
  have hRf : R (hg.toLp g) = f := by
    apply Lp.ext
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ B.carrier (hg.toLp g),
      ae_restrict_of_ae hg.coeFn_toLp, compactZeroExtension_ae f hf] with x hx hy hz
    exact hx.trans (hy.trans hz)
  apply integral_norm_sq_sub_tendsto B c hc f
  simp_rw [heq]
  rw [← hRf]
  exact R.continuous.tendsto _ |>.comp (averaged_translateL2_tendsto (hg.toLp g) φ hφ)

private theorem reflected_bump_derivative {n : ℕ}
    (φ : ContDiffBump (0 : Space n)) (i : Fin n) (x y : Space n) :
    coordinateDerivativeList [i] (fun t => (φ.normed volume (x - t) : ℂ)) y =
      -(fderiv ℝ (φ.normed volume) (x - y) (EuclideanSpace.single i 1) : ℂ) := by
  have hd : Differentiable ℝ (φ.normed volume) :=
    (φ.contDiff_normed (n := (⊤ : ℕ∞))).differentiable (by simp)
  simp only [coordinateDerivativeList]
  rw [show (fun t => (φ.normed volume (x - t) : ℂ)) =
    Complex.ofRealCLM ∘ (φ.normed volume) ∘ (fun t => x - t) from rfl]
  rw [fderiv_comp y Complex.ofRealCLM.differentiableAt
    ((hd (x - y)).comp y (differentiableAt_const x |>.sub differentiableAt_id)),
    fderiv_comp y (hd (x - y)) (differentiableAt_const x |>.sub differentiableAt_id)]
  simp only [ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ (φ.normed volume) (x - y) (fderiv ℝ (fun t => x - t) y
    (EuclideanSpace.single i 1)) : ℂ) = _
  rw [fderiv_const_sub]
  simp

private theorem mollification_weak_derivative {n : ℕ} (B : LocalBall n)
    (w : IntegerSobolev B 1) (K : Set (Space n)) (hK : IsCompact K)
    (hKB : K ⊆ B.carrier)
    (hw : ∀ᵐ x ∂volume.restrict B.carrier, x ∉ K → value w x = 0)
    (φ : ContDiffBump (0 : Space n)) (α : MultiIndex n 1) :
    coordinateDerivative α
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        compactZeroExtension K (value w)) =
      φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        compactZeroExtension K (w.derivatives α) := by
  rcases cases_idx α with rfl | ⟨i, rfl⟩
  · simp only [coordinateDerivative, zero_dirs, coordinateDerivativeList, value]
  · funext x
    rw [coordinateDerivative, first_dirs,
      coordinateDerivativeList_singleton_mollification φ _
        ((compactZeroExtension_memLp hK hKB (value w)).locallyIntegrable (by norm_num))]
    rw [convolution_eq_swap, convolution_eq_swap]
    have hs : ContDiff ℝ (⊤ : ℕ∞) (fun t => (φ.normed volume (x - t) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((φ.contDiff_normed).comp (contDiff_const.sub contDiff_id))
    have he := compactZeroExtension_weak_identity B w K hK hKB hw (firstIndex i) _ hs
    simp only [coordinateDerivative, first_dirs, first_degree, pow_one] at he
    simp_rw [reflected_bump_derivative, mul_neg, integral_neg] at he
    simp only [neg_one_mul] at he
    have he' := neg_injective he
    simpa only [ContinuousLinearMap.lsmul_apply, Complex.real_smul, neg_one_mul, mul_comm] using he'

end CompactApproximation

open scoped Convolution

theorem approximate_compact_integerSobolev {n : ℕ} (B : LocalBall n)
    (w : IntegerSobolev B 1) (K : Set (Space n)) (hK : IsCompact K)
    (hKB : K ⊆ B.carrier)
    (hw : ∀ᵐ x ∂volume.restrict B.carrier, x ∉ K → value w x = 0) :
    ∃ φ : ℕ → TestFunction B.toOpens ℂ ⊤,
      ∀ α : MultiIndex n 1,
        Tendsto (fun m => ∫ x in B.carrier,
          ‖coordinateDerivative α (fun y => φ m y) x - w.derivatives α x‖ ^ 2)
          atTop (𝓝 0) := by
  open CompactApproximation in
  obtain ⟨δ, hδ, hδB⟩ := hK.exists_cthickening_subset_open Metric.isOpen_ball hKB
  let ψ : ℕ → TestFunction B.toOpens ℂ ⊤ := fun m =>
    CompactApproximation.mollifiedTest hK hKB (value w)
      (CompactApproximation.shrinkingBump δ hδ m)
      (CompactApproximation.shrinkingBump_rOut_le δ hδ m) hδB
  refine ⟨ψ, fun α => ?_⟩
  have he : ∀ m, coordinateDerivative α (fun y => ψ m y) =
      (CompactApproximation.shrinkingBump δ hδ m).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          CompactApproximation.compactZeroExtension K (w.derivatives α) := fun m =>
    CompactApproximation.mollification_weak_derivative B w K hK hKB hw _ α
  simp_rw [he]
  exact CompactApproximation.mollification_L2 B (w.derivatives α) K hK hKB
    (CompactApproximation.weak_derivatives_zero_off_compact B w K hK hw α)
    (CompactApproximation.shrinkingBump δ hδ)
    (CompactApproximation.shrinkingBump_rOut_tendsto δ hδ)

end DedekindZetaZeroFree.KPContLocalEnergy.SobolevEnergyEstimates

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Sobolev.Restriction.IntegerOrderWeakDerivatives
section






noncomputable section

namespace DedekindZetaZeroFree.KPContLocalEnergy.SobolevEnergyEstimates

open MeasureTheory KPContLocalNorm Raw

private theorem coordinateDerivativeList_tsupport_subset {n : ℕ} (l : List (Fin n))
    (f : Space n → ℂ) : tsupport (coordinateDerivativeList l f) ⊆ tsupport f := by
  induction l with
  | nil => exact Set.Subset.rfl
  | cons i l ih =>
    exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans ih

 def restrictBallL2 {n : ℕ} {inner outer : LocalBall n}
    (hsub : inner.carrier ⊆ outer.carrier) (f : BallL2 outer) : BallL2 inner :=
  ((Lp.memLp f).mono_measure (Measure.restrict_mono hsub le_rfl)).toLp f

private theorem restrictBallL2_ae {n : ℕ} {inner outer : LocalBall n}
    (hsub : inner.carrier ⊆ outer.carrier) (f : BallL2 outer) :
    ∀ᵐ x ∂volume.restrict inner.carrier, restrictBallL2 hsub f x = f x :=
  MemLp.coeFn_toLp _

private theorem integral_mul_test_restrict {n : ℕ} {inner outer : LocalBall n}
    (hsub : inner.carrier ⊆ outer.carrier) (f : Space n → ℂ)
    (φ : TestFunction inner.toOpens ℂ ⊤) (l : List (Fin n)) :
    (∫ x in outer.carrier, f x * coordinateDerivativeList l (fun y => φ y) x) =
      ∫ x in inner.carrier, f x * coordinateDerivativeList l (fun y => φ y) x := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Metric.isOpen_ball.measurableSet hsub
  intro x hx
  have hnot : x ∉ tsupport (coordinateDerivativeList l (fun y => φ y)) := by
    intro hx'
    exact hx.2 (φ.tsupport_subset (coordinateDerivativeList_tsupport_subset l _ hx'))
  rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]

 theorem isWeakDerivative_restrict {n k : ℕ} {inner outer : LocalBall n}
    (hsub : inner.carrier ⊆ outer.carrier) (α : MultiIndex n k)
    (f g : BallL2 outer) (hfg : IsWeakDerivative outer α f g) :
    IsWeakDerivative inner α (restrictBallL2 hsub f) (restrictBallL2 hsub g) := by
  intro φ
  let ψ : TestFunction outer.toOpens ℂ ⊤ :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hsub⟩
  have heq := hfg ψ
  change (∫ x in inner.carrier, restrictBallL2 hsub f x * coordinateDerivative α (fun y => φ y) x) =
    (-1 : ℂ) ^ α.degree * (∫ x in inner.carrier, restrictBallL2 hsub g x * φ x)
  have hleft : (∫ x in inner.carrier, restrictBallL2 hsub f x * coordinateDerivative α (fun y => φ y) x) =
      ∫ x in inner.carrier, f x * coordinateDerivative α (fun y => φ y) x := by
    apply integral_congr_ae
    filter_upwards [restrictBallL2_ae hsub f] with x hx
    rw [hx]
  have hright : (∫ x in inner.carrier, restrictBallL2 hsub g x * φ x) =
      ∫ x in inner.carrier, g x * φ x := by
    apply integral_congr_ae
    filter_upwards [restrictBallL2_ae hsub g] with x hx
    rw [hx]
  rw [hleft, hright]
  change (∫ x in outer.carrier, f x * coordinateDerivative α (fun y => φ y) x) =
    (-1 : ℂ) ^ α.degree * (∫ x in outer.carrier, g x * φ x) at heq
  rw [coordinateDerivative, integral_mul_test_restrict hsub f φ α.directions,
    ← coordinateDerivative] at heq
  have hzero := integral_mul_test_restrict hsub g φ []
  simp only [coordinateDerivativeList] at hzero
  rw [hzero] at heq
  exact heq

 def restrictSobolev {n k : ℕ} {inner outer : LocalBall n}
    (hsub : inner.carrier ⊆ outer.carrier) (u : IntegerSobolev outer k) :
    IntegerSobolev inner k where
  derivatives α := restrictBallL2 hsub (u.derivatives α)
  weak_derivatives α := isWeakDerivative_restrict hsub α _ _ (u.weak_derivatives α)

theorem restrict_integerSobolev {n k : ℕ} (inner outer : LocalBall n)
    (hsub : inner.carrier ⊆ outer.carrier) (u : IntegerSobolev outer k) :
    ∃ v : IntegerSobolev inner k,
      (∀ α : MultiIndex n k,
        ∀ᵐ x ∂volume.restrict inner.carrier, v.derivatives α x = u.derivatives α x) ∧
      v.normSq = ∑ α : MultiIndex n k,
        ∫ x in inner.carrier, ‖u.derivatives α x‖ ^ 2 := by
  let v := restrictSobolev hsub u
  have hae : ∀ α : MultiIndex n k,
      ∀ᵐ x ∂volume.restrict inner.carrier, v.derivatives α x = u.derivatives α x :=
    fun α => restrictBallL2_ae hsub (u.derivatives α)
  refine ⟨v, hae, ?_⟩
  rw [← v.sobolevNorm_sq, v.sobolevNorm_sq_eq_integral]
  apply Finset.sum_congr rfl
  intro α _
  apply integral_congr_ae
  filter_upwards [hae α] with x hx
  rw [hx]

end DedekindZetaZeroFree.KPContLocalEnergy.SobolevEnergyEstimates

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.EllipticEquations.DivergenceForm.H1TestContinuity
section






noncomputable section

namespace DedekindZetaZeroFree.KPContLocalEnergy.SobolevEnergyEstimates

open MeasureTheory KPContLocalNorm Raw Filter Topology

private theorem norm_sq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (v : Lp ℂ 2 μ) : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
private theorem lp_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : ℕ → α → ℂ) (hf : ∀ m, MemLp (f m) 2 μ) (w : Lp ℂ 2 μ)
    (ht : Tendsto (fun m => ∫ x, ‖f m x - w x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun m => (hf m).toLp (f m)) atTop (𝓝 w) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he (m : ℕ) : ‖(hf m).toLp (f m) - w‖ ^ 2 =
      ∫ x, ‖f m x - w x‖ ^ 2 ∂μ := by
    rw [norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hf m).toLp (f m)) w, (hf m).coeFn_toLp] with x hs hf'
    simp only [Pi.sub_apply] at hs
    rw [hs, hf']
  have ht' : Tendsto (fun m => ‖(hf m).toLp (f m) - w‖ ^ 2) atTop (𝓝 0) := by
    simpa only [he] using ht
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp ht'
private theorem integral_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : ℕ → α → ℂ) (hf : ∀ m, MemLp (f m) 2 μ) (w : Lp ℂ 2 μ)
    (ht : Tendsto (fun m => ∫ x, ‖f m x - w x‖ ^ 2 ∂μ) atTop (𝓝 0))
    (g : α → ℂ) (hg : MemLp g 2 μ) :
    Tendsto (fun m => ∫ x, g x * star (f m x) ∂μ) atTop
      (𝓝 (∫ x, g x * star (w x) ∂μ)) := by
  have he (m : ℕ) : (∫ x, g x * star (f m x) ∂μ) =
      inner ℂ ((hf m).toLp (f m)) (hg.toLp g) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hf m).coeFn_toLp, hg.coeFn_toLp] with x hx hy
    simp [RCLike.inner_apply, hx, hy]
  have hw : (∫ x, g x * star (w x) ∂μ) = inner ℂ w (hg.toLp g) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    simp [RCLike.inner_apply, hx]
  simp only [he, hw]
  exact (lp_tendsto f hf w ht).inner tendsto_const_nhds
private theorem test_derivative_memLp {n : ℕ} (B : LocalBall n)
    (φ : TestFunction B.toOpens ℂ ⊤) (l : List (Fin n)) :
    MemLp (coordinateDerivativeList l (fun y => φ y)) 2 (volume.restrict B.carrier) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivativeList l (fun y => φ y)) ∧
      HasCompactSupport (coordinateDerivativeList l (fun y => φ y)) := by
    induction l with
    | nil => exact ⟨φ.contDiff, φ.hasCompactSupport⟩
    | cons i l ih =>
      refine ⟨(ih.1.fderiv_right (by simp)).clm_apply contDiff_const, ?_⟩
      exact (ih.2.fderiv ℝ).comp_left (g := fun f => f (EuclideanSpace.single i 1)) (by simp)
  exact (hs.1.continuous.memLp_of_hasCompactSupport hs.2).mono_measure Measure.restrict_le_self

private theorem first_directions {n : ℕ} (i : Fin n) : (firstIndex i).directions = [i] := by
  classical
  have aux : ∀ (l : List (Fin n)), l.Nodup → i ∈ l →
      l.flatMap (fun j => if j = i then [j] else []) = [i] := by
    intro l hn hi
    induction l with
    | nil => simp at hi
    | cons a l ih =>
      simp only [List.nodup_cons] at hn
      simp only [List.mem_cons] at hi
      by_cases h : a = i
      · subst a
        rw [List.flatMap_cons, if_pos rfl]
        have hz : l.flatMap (fun j => if j = i then [j] else []) = [] := by
          apply List.flatMap_eq_nil_iff.mpr
          intro j hj
          rw [if_neg]
          exact fun e => hn.1 (e ▸ hj)
        simp [hz]
      · rw [List.flatMap_cons, if_neg h]
        simpa using ih hn.2 (hi.resolve_left (Ne.symm h))
  unfold MultiIndex.directions firstIndex
  simp only [apply_ite Fin.val, Fin.val_one, Fin.val_zero]
  have he : (fun j : Fin n => List.replicate (if j = i then 1 else 0) j) =
      (fun j => if j = i then [j] else []) := by
    funext j
    split_ifs <;> simp
  rw [he]
  exact aux (List.finRange n) (List.nodup_finRange _) (List.mem_finRange i)

private theorem matrix_bound {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ} (D : Coefficients B cρ Cρ κ Λ)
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

private theorem density_memLp {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : Coefficients B cρ Cρ κ Λ) (hcρ : 0 < cρ) :
    MemLp (fun x => (D.density x : ℂ)) ⊤ (volume.restrict B.carrier) := by
  apply memLp_top_of_bound
    ((Complex.continuous_ofReal.comp_continuousOn D.density_smooth.continuousOn).aestronglyMeasurable
      Metric.isOpen_ball.measurableSet) Cρ
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  simp only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (le_trans hcρ.le (D.density_bounds x hx).1)]
  exact (D.density_bounds x hx).2

private theorem matrix_memLp {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : Coefficients B cρ Cρ κ Λ) (hκ : 0 < κ) (i j : Fin n) :
    MemLp (fun x => (D.matrix x i j : ℂ)) ⊤ (volume.restrict B.carrier) := by
  apply memLp_top_of_bound
    ((Complex.continuous_ofReal.comp_continuousOn (D.matrix_smooth i j).continuousOn).aestronglyMeasurable
      Metric.isOpen_ball.measurableSet) |Λ|
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  simpa using matrix_bound D hκ x hx i j

private theorem zero_directions (n k : ℕ) : (zeroIndex n k).directions = [] := by
  simp [MultiIndex.directions, zeroIndex]

theorem weakEquation_of_test_limit {n : ℕ} (B : LocalBall n)
    (cρ Cρ κ Λ : ℝ) (hcρ : 0 < cρ) (hκ : 0 < κ)
    (D : Coefficients B cρ Cρ κ Λ) (z : ℂ)
    (u : IntegerSobolev B 1) (h : BallL2 B) (heq : WeakEquation D z u h)
    (w : IntegerSobolev B 1) (φ : ℕ → TestFunction B.toOpens ℂ ⊤)
    (hφ : ∀ α : MultiIndex n 1,
      Tendsto (fun m => ∫ x in B.carrier,
        ‖coordinateDerivative α (fun y => φ m y) x - w.derivatives α x‖ ^ 2)
        atTop (𝓝 0)) :
    (∫ x in B.carrier, (D.density x : ℂ) *
      ∑ i, ∑ j, (D.matrix x i j : ℂ) * gradient u j x * star (gradient w i x)) -
      z * (∫ x in B.carrier, (D.density x : ℂ) * value u x * star (value w x)) =
        ∫ x in B.carrier, (D.density x : ℂ) * h x * star (value w x) := by
  classical
  let μ := volume.restrict B.carrier
  have hρ := density_memLp D hcρ
  have hA := matrix_memLp D hκ
  have hzero : Tendsto (fun m => ∫ x in B.carrier, ‖φ m x - value w x‖ ^ 2) atTop (𝓝 0) := by
    simpa only [coordinateDerivative, zero_directions, coordinateDerivativeList, value] using
      hφ (zeroIndex n 1)
  have hfirst (i : Fin n) : Tendsto (fun m => ∫ x in B.carrier,
      ‖coordinateDerivativeList [i] (fun y => φ m y) x - gradient w i x‖ ^ 2)
      atTop (𝓝 0) := by
    simpa only [coordinateDerivative, first_directions, Raw.gradient] using hφ (firstIndex i)
  have htests (m : ℕ) : MemLp (fun x => φ m x) 2 μ :=
    test_derivative_memLp B (φ m) []
  have hder (i : Fin n) (m : ℕ) :
      MemLp (coordinateDerivativeList [i] (fun y => φ m y)) 2 μ :=
    test_derivative_memLp B (φ m) [i]
  let g := fun (i j : Fin n) (x : Space n) =>
    (D.density x : ℂ) * (D.matrix x i j : ℂ) * gradient u j x
  have hg (i j : Fin n) : MemLp (g i j) 2 μ := by
    have ht : MemLp (fun x => (D.density x : ℂ) *
        ((D.matrix x i j : ℂ) * gradient u j x)) 2 μ :=
      hρ.mul (show MemLp (fun x => (D.matrix x i j : ℂ) * gradient u j x) 2 μ from
        (hA i j).mul (Lp.memLp (gradient u j)))
    simpa only [mul_assoc, g] using ht
  have hv : MemLp (fun x => (D.density x : ℂ) * value u x) 2 μ :=
    hρ.mul (Lp.memLp (value u))
  have hh : MemLp (fun x => (D.density x : ℂ) * h x) 2 μ := hρ.mul (Lp.memLp h)
  have hV := integral_tendsto (fun m x => φ m x) htests (value w) hzero
    (fun x => (D.density x : ℂ) * value u x) hv
  have hH := integral_tendsto (fun m x => φ m x) htests (value w) hzero
    (fun x => (D.density x : ℂ) * h x) hh
  have hG (i j : Fin n) := integral_tendsto
    (fun m => coordinateDerivativeList [i] (fun y => φ m y)) (hder i)
    (gradient w i) (hfirst i) (g i j) (hg i j)
  have hsum (v : Fin n → Space n → ℂ) (hv : ∀ i, MemLp (v i) 2 μ) :
      (∫ x in B.carrier, (D.density x : ℂ) * ∑ i, ∑ j,
        (D.matrix x i j : ℂ) * gradient u j x * star (v i x)) =
      ∑ i, ∑ j, ∫ x in B.carrier, g i j x * star (v i x) := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [integral_finsetSum]
      intro j hj
      exact (hg i j).integrable_mul (hv i).star
    · intro i hi
      exact integrable_finsetSum _ (fun j hj => (hg i j).integrable_mul (hv i).star)
  have hE : Tendsto (fun m => ∫ x in B.carrier, (D.density x : ℂ) * ∑ i, ∑ j,
      (D.matrix x i j : ℂ) * gradient u j x *
        star (coordinateDerivativeList [i] (fun y => φ m y) x)) atTop
      (𝓝 (∫ x in B.carrier, (D.density x : ℂ) * ∑ i, ∑ j,
        (D.matrix x i j : ℂ) * gradient u j x * star (gradient w i x))) := by
    simp only [hsum _ (fun i => Lp.memLp (gradient w i)),
      hsum _ (fun i => hder i _)]
    exact tendsto_finsetSum _ (fun i hi => tendsto_finsetSum _ (fun j hj => hG i j))
  exact tendsto_nhds_unique (hE.sub (tendsto_const_nhds.mul hV))
    (hH.congr (fun m => (heq (φ m)).symm))

end DedekindZetaZeroFree.KPContLocalEnergy.SobolevEnergyEstimates

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.EllipticEquations.DivergenceForm.ClassicalToWeakSolutions
section






noncomputable section

namespace DedekindZetaZeroFree.KPContLocalEnergy.SobolevEnergyEstimates

open MeasureTheory KPContLocalNorm Raw

theorem coordinateDerivativeList_contDiffOn_open {n : ℕ} {U : Set (Space n)}
    (hU : IsOpen U) {u : Space n → ℂ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U)
    (l : List (Fin n)) : ContDiffOn ℝ (⊤ : ℕ∞) (coordinateDerivativeList l u) U := by
  induction l with
  | nil => exact hu
  | cons i l ih =>
    exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

theorem coordinateDerivative_memLp_of_closedBall {n k : ℕ} (B : LocalBall n)
    {U : Set (Space n)} (hU : IsOpen U)
    (hclosed : Metric.closedBall B.center B.radius ⊆ U)
    {u : Space n → ℂ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (α : MultiIndex n k) :
    MemLp (coordinateDerivative α u) 2 (volume.restrict B.carrier) := by
  have hsub : B.carrier ⊆ Metric.closedBall B.center B.radius :=
    Metric.ball_subset_closedBall
  have hcompact : IsCompact (Metric.closedBall B.center B.radius) :=
    isCompact_closedBall _ _
  have hc := (coordinateDerivativeList_contDiffOn_open hU hu α.directions).continuousOn
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn (hc.mono hclosed)
  have hfinite : volume B.carrier < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub) hcompact.measure_lt_top
  letI : IsFiniteMeasure (volume.restrict B.carrier) :=
    isFiniteMeasure_restrict.mpr hfinite.ne
  apply MemLp.of_enorm_bound ((hc.mono (hsub.trans hclosed)).aestronglyMeasurable
    Metric.isOpen_ball.measurableSet) ENNReal.ofReal_ne_top
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  exact (ofReal_norm_eq_enorm _).symm.le.trans (ENNReal.ofReal_le_ofReal (hC x (hsub hx)))

theorem l2_norm_eq_functionL2Norm_of_ae {n : ℕ} (B : LocalBall n)
    (v : BallL2 B) (u : Space n → ℂ)
    (hvu : ∀ᵐ x ∂volume.restrict B.carrier, v x = u x) :
    ‖v‖ = functionL2Norm B u := by
  have hnorm : ‖v‖ ^ 2 = ∫ x in B.carrier, ‖u x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    apply integral_congr_ae
    filter_upwards [hvu] with x hx
    rw [hx]
  rw [functionL2Norm, ← hnorm, Real.sqrt_sq (norm_nonneg _)]

@[simp] theorem coordinateDerivative_zeroIndex {n k : ℕ} (u : Space n → ℂ) :
    coordinateDerivative (zeroIndex n k) u = u := by
  have hnil : (List.finRange n).flatMap (fun _ => ([] : List (Fin n))) = [] :=
    List.flatMap_eq_nil_iff.mpr (by simp)
  simp [coordinateDerivative, zeroIndex, MultiIndex.directions, coordinateDerivativeList, hnil]

@[simp] theorem firstIndex_directions {n : ℕ} (i : Fin n) :
    (firstIndex i).directions = [i] := by
  classical
  have h : ∀ (l : List (Fin n)), l.Nodup → i ∈ l →
      l.flatMap (fun j => if j = i then [j] else []) = [i] := by
    intro l hn hi
    induction l with
    | nil => simp at hi
    | cons j l ih =>
      simp only [List.nodup_cons] at hn
      simp only [List.mem_cons] at hi
      simp only [List.flatMap_cons]
      by_cases hj : j = i
      · subst j
        rw [if_pos rfl]
        have hz : l.flatMap (fun j => if j = i then [j] else []) = [] := by
          apply List.flatMap_eq_nil_iff.mpr
          intro j hj
          rw [if_neg (by intro he; subst j; exact hn.1 hj)]
        simp [hz]
      · rw [if_neg hj]
        simpa using ih hn.2 (hi.resolve_left (Ne.symm hj))
  rw [MultiIndex.directions]
  convert h (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i) using 1
  apply List.flatMap_congr
  intro j _
  by_cases hj : j = i <;> simp [firstIndex, hj]

def derivativeTest {n : ℕ} {B : LocalBall n}
    (φ : TestFunction B.toOpens ℂ ⊤) (i : Fin n) : TestFunction B.toOpens ℂ ⊤ :=
  TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1) φ

@[simp] theorem derivativeTest_apply {n : ℕ} {B : LocalBall n}
    (φ : TestFunction B.toOpens ℂ ⊤) (i : Fin n) (x : Space n) :
    derivativeTest φ i x = coordinateDerivativeList [i] (fun y => φ y) x := by
  rw [derivativeTest, TestFunction.lineDerivCLM_apply_of_le (by simp)]
  exact (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv

theorem integral_mul_coordinateDerivative_test {n : ℕ} (B : LocalBall n)
    {f : Space n → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f B.carrier)
    (φ : TestFunction B.toOpens ℂ ⊤) (i : Fin n) :
    (∫ x in B.carrier, f x * coordinateDerivativeList [i] (fun y => φ y) x) =
      -(∫ x in B.carrier, coordinateDerivativeList [i] f x * φ x) := by
  have hc := (coordinateDerivativeList_contDiffOn_open Metric.isOpen_ball hf [i]).continuousOn
  have hi (g : Space n → ℂ) (hg : ContinuousOn g B.carrier)
      (ψ : TestFunction B.toOpens ℂ ⊤) : Integrable (fun x => g x * ψ x) volume := by
    simpa only [ContinuousLinearMap.mul_apply', mul_comm] using
      ψ.integrable_bilin (ContinuousLinearMap.mul ℝ ℂ)
        (hg.locallyIntegrableOn Metric.isOpen_ball.measurableSet)
  have h1 := hi _ hc φ
  have h2 := hi _ hf.continuousOn (derivativeTest φ i)
  simp only [derivativeTest_apply] at h2
  have h3 := hi _ hf.continuousOn φ
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun x hx => (hf.differentiableOn (by simp)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (φ.tsupport_subset hx)))
    (fun x _ => φ.contDiff.differentiable (by simp) x)
  have hs (g : Space n → ℂ) (ψ : TestFunction B.toOpens ℂ ⊤) :
      (∫ x in B.carrier, g x * ψ x) = ∫ x, g x * ψ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp only [ψ.zero_on_compl hx, Pi.zero_apply, mul_zero]
  have hleft := hs f (derivativeTest φ i)
  simp only [derivativeTest_apply] at hleft
  rw [hleft, hs (coordinateDerivativeList [i] f) φ]
  exact he

theorem integrable_mul_test {n : ℕ} (B : LocalBall n) {g : Space n → ℂ}
    (hg : ContinuousOn g B.carrier) (ψ : TestFunction B.toOpens ℂ ⊤) :
    Integrable (fun x => g x * ψ x) volume := by
  simpa only [ContinuousLinearMap.mul_apply', mul_comm] using
    ψ.integrable_bilin (ContinuousLinearMap.mul ℝ ℂ)
      (hg.locallyIntegrableOn Metric.isOpen_ball.measurableSet)

def conjugateTest {n : ℕ} {B : LocalBall n}
    (φ : TestFunction B.toOpens ℂ ⊤) : TestFunction B.toOpens ℂ ⊤ :=
  TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap φ

@[simp] theorem conjugateTest_apply {n : ℕ} {B : LocalBall n}
    (φ : TestFunction B.toOpens ℂ ⊤) (x : Space n) :
    conjugateTest φ x = star (φ x) := rfl

@[simp] theorem coordinateDerivative_conjugateTest {n : ℕ} {B : LocalBall n}
    (φ : TestFunction B.toOpens ℂ ⊤) (i : Fin n) (x : Space n) :
    coordinateDerivativeList [i] (fun y => conjugateTest φ y) x =
      star (coordinateDerivativeList [i] (fun y => φ y) x) := by
  simp only [coordinateDerivativeList, conjugateTest_apply, fderiv_star]
  rfl

def classicalFlux {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : Coefficients B cρ Cρ κ Λ) (u : Space n → ℂ) (i : Fin n) : Space n → ℂ :=
  fun x => (D.density x : ℂ) * ∑ j, (D.matrix x i j : ℂ) *
    coordinateDerivativeList [j] u x

 theorem classicalFlux_smooth {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : Coefficients B cρ Cρ κ Λ) {u : Space n → ℂ}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u B.carrier) (i : Fin n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (classicalFlux D u i) B.carrier := by
  apply (Complex.ofRealCLM.contDiff.comp_contDiffOn D.density_smooth).mul
  apply ContDiffOn.sum
  intro j _
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (D.matrix_smooth i j)).mul
    (coordinateDerivativeList_contDiffOn_open Metric.isOpen_ball hu [j])

theorem classical_weighted_weak {n : ℕ} (B : LocalBall n)
    {cρ Cρ κ Λ : ℝ} (hcρ : 0 < cρ) (D : Coefficients B cρ Cρ κ Λ)
    (z : ℂ) {u : Space n → ℂ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u B.carrier)
    (h : BallL2 B)
    (heq : ∀ᵐ x ∂volume.restrict B.carrier, divergenceOperator D u x - z * u x = h x)
    (φ : TestFunction B.toOpens ℂ ⊤) :
    (∫ x in B.carrier, (D.density x : ℂ) *
      ∑ i, ∑ j, (D.matrix x i j : ℂ) * coordinateDerivativeList [j] u x *
        star (coordinateDerivativeList [i] (fun y => φ y) x)) -
      z * (∫ x in B.carrier, (D.density x : ℂ) * u x * star (φ x)) =
        ∫ x in B.carrier, (D.density x : ℂ) * h x * star (φ x) := by
  classical
  let ψ := conjugateTest φ
  have hf (i) := classicalFlux_smooth D hu i
  have hd (i) := coordinateDerivativeList_contDiffOn_open Metric.isOpen_ball (hf i) [i]
  have hdi (i) : IntegrableOn (fun x => coordinateDerivativeList [i] (classicalFlux D u i) x * ψ x)
      B.carrier volume := (integrable_mul_test B (hd i).continuousOn ψ).integrableOn
  have hfi (i) : IntegrableOn (fun x => classicalFlux D u i x *
      coordinateDerivativeList [i] (fun y => ψ y) x) B.carrier volume := by
    simpa only [derivativeTest_apply] using
      (integrable_mul_test B (hf i).continuousOn (derivativeTest ψ i)).integrableOn
  have hmass : IntegrableOn (fun x => (D.density x : ℂ) * u x * ψ x) B.carrier volume :=
    (integrable_mul_test B ((Complex.ofRealCLM.continuous.comp_continuousOn
      D.density_smooth.continuousOn).mul hu.continuousOn) ψ).integrableOn
  have hpoint : ∀ᵐ x ∂volume.restrict B.carrier,
      (D.density x : ℂ) * h x * ψ x =
      -(∑ i, coordinateDerivativeList [i] (classicalFlux D u i) x * ψ x) -
        z * ((D.density x : ℂ) * u x * ψ x) := by
    filter_upwards [heq, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hxb
    have hr : (D.density x : ℂ) ≠ 0 := by
      exact_mod_cast (lt_of_lt_of_le hcρ (D.density_bounds x hxb).1).ne'
    rw [← hx, divergenceOperator]
    change (D.density x : ℂ) *
      (-(D.density x : ℂ)⁻¹ * ∑ i, coordinateDerivativeList [i] (classicalFlux D u i) x - z * u x) * ψ x = _
    rw [← Finset.sum_mul]
    field_simp
    <;> ring
  have hh := integral_congr_ae hpoint
  have hsum : IntegrableOn (fun x => ∑ i, coordinateDerivativeList [i] (classicalFlux D u i) x * ψ x)
      B.carrier volume := integrable_finsetSum Finset.univ (fun i _ => hdi i)
  have hneg : IntegrableOn (fun x => -(∑ i, coordinateDerivativeList [i] (classicalFlux D u i) x * ψ x))
      B.carrier volume := hsum.neg
  rw [integral_sub hneg (hmass.const_mul z), integral_neg,
    integral_finsetSum _ (fun i _ => hdi i), integral_const_mul] at hh
  have hflux : (∫ x in B.carrier, (D.density x : ℂ) *
      ∑ i, ∑ j, (D.matrix x i j : ℂ) * coordinateDerivativeList [j] u x *
        star (coordinateDerivativeList [i] (fun y => φ y) x)) =
      -(∑ i, ∫ x in B.carrier, coordinateDerivativeList [i] (classicalFlux D u i) x * ψ x) := by
    have hp : (fun x => (D.density x : ℂ) *
        ∑ i, ∑ j, (D.matrix x i j : ℂ) * coordinateDerivativeList [j] u x *
          star (coordinateDerivativeList [i] (fun y => φ y) x)) =
        (fun x => ∑ i, classicalFlux D u i x * coordinateDerivativeList [i] (fun y => ψ y) x) := by
      funext x
      simp only [ψ, coordinateDerivative_conjugateTest, classicalFlux,
        Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [hp, integral_finsetSum _ (fun i _ => hfi i)]
    simp_rw [integral_mul_coordinateDerivative_test B (hf _) ψ]
    rw [Finset.sum_neg_distrib]
  rw [hflux]
  exact hh.symm

theorem smooth_solution_to_weak {n : ℕ} (outer : LocalBall n)
    {cρ Cρ κ Λ : ℝ} (hcρ : 0 < cρ) (D : Coefficients outer cρ Cρ κ Λ)
    (z : ℂ) (u : Space n → ℂ) (h : BallL2 outer)
    (U : Set (Space n)) (hU : IsOpen U)
    (hclosed : Metric.closedBall outer.center outer.radius ⊆ U)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U)
    (heq : ∀ᵐ x ∂volume.restrict outer.carrier,
      divergenceOperator D u x - z * u x = h x) :
    ∃ w : IntegerSobolev outer 1,
      RepresentsClassicalDerivatives w u ∧ WeakEquation D z w h ∧
      ‖value w‖ = functionL2Norm outer u := by
  have hsub : outer.carrier ⊆ U := Metric.ball_subset_closedBall.trans hclosed
  have hL2 (α : MultiIndex n 1) :=
    coordinateDerivative_memLp_of_closedBall outer hU hclosed hu α
  obtain ⟨w, hw⟩ := smooth_has_integerSobolev_data outer u (hu.mono hsub) hL2
  have hrep : RepresentsClassicalDerivatives w u := by
    intro α
    rw [hw α]
    exact (hL2 α).coeFn_toLp
  refine ⟨w, hrep, ?_, ?_⟩
  · intro φ
    have hv : ∀ᵐ x ∂volume.restrict outer.carrier, value w x = u x := by
      simpa only [value, coordinateDerivative_zeroIndex] using hrep (zeroIndex n 1)
    have hg : ∀ᵐ x ∂volume.restrict outer.carrier,
        ∀ j, gradient w j x = coordinateDerivativeList [j] u x := by
      apply ae_all_iff.mpr
      intro j
      simpa only [Raw.gradient, coordinateDerivative, firstIndex_directions] using hrep (firstIndex j)
    have henergy : (∫ x in outer.carrier, (D.density x : ℂ) *
        ∑ i, ∑ j, (D.matrix x i j : ℂ) * gradient w j x *
          star (coordinateDerivativeList [i] (fun y => φ y) x)) =
        (∫ x in outer.carrier, (D.density x : ℂ) *
        ∑ i, ∑ j, (D.matrix x i j : ℂ) * coordinateDerivativeList [j] u x *
          star (coordinateDerivativeList [i] (fun y => φ y) x)) := by
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      simp_rw [hx]
    have hmass : (∫ x in outer.carrier, (D.density x : ℂ) * value w x * star (φ x)) =
        (∫ x in outer.carrier, (D.density x : ℂ) * u x * star (φ x)) := by
      apply integral_congr_ae
      filter_upwards [hv] with x hx
      rw [hx]
    change _ - z * _ = _
    rw [henergy, hmass]
    exact classical_weighted_weak outer hcρ D z (hu.mono hsub) h heq φ
  · apply l2_norm_eq_functionL2Norm_of_ae
    simpa only [value, coordinateDerivative_zeroIndex] using hrep (zeroIndex n 1)

end DedekindZetaZeroFree.KPContLocalEnergy.SobolevEnergyEstimates

end

end
