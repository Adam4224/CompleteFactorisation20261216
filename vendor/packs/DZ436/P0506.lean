-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0493
public import DZ436.P0492
public import DZ436.P0386
public import DZ436.P0349
public import DZ436.P0503
public import DZ436.P0499
public import DZ436.P0489
public import DZ436.P0483
public import DZ436.P0468
public import DZ436.P0362
public import DZ436.P0395
public import DZ436.P0488

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Analysis.EllipticEquations.Regularity.IntegerOrderEstimateTransfer
section







section

noncomputable section

namespace DedekindZetaZeroFree.KPContLocalRegularity.SobolevIteration.Iteration

open KPContLocalNorm KPContLocalEnergy.SobolevEnergyEstimates.Raw

 def castIndex {n j k : ℕ} (hjk : j ≤ k) (α : MultiIndex n j) : MultiIndex n k :=
  ⟨fun i => Fin.castLE (Nat.succ_le_succ hjk) (α.val i), by
    have hsum : (∑ i, (Fin.castLE (Nat.succ_le_succ hjk) (α.val i)).val) =
        ∑ i, (α.val i).val :=
      Finset.sum_congr rfl fun i _ => Fin.val_castLE _ _
    rw [hsum]
    exact le_trans α.property hjk⟩

private theorem directions_castIndex {n j k : ℕ} (hjk : j ≤ k) (α : MultiIndex n j) :
    (castIndex hjk α).directions = α.directions := by
  simp only [MultiIndex.directions, castIndex]
  apply List.flatMap_congr
  intro i _
  rw [Fin.val_castLE]

private theorem coordinateDerivative_castIndex {n j k : ℕ} (hjk : j ≤ k)
    (α : MultiIndex n j) (u : Space n → ℂ) :
    coordinateDerivative (castIndex hjk α) u = coordinateDerivative α u := by
  simp only [coordinateDerivative, directions_castIndex]

theorem coefficient_bound_lower_order {n j k : ℕ} {B : LocalBall n}
    {cρ Cρ κ Λ L : ℝ} (D : Coefficients B cρ Cρ κ Λ)
    (hjk : j ≤ k) (hD : Raw.BoundedCoefficientDerivatives D k L) :
    Raw.BoundedCoefficientDerivatives D j L := by
  intro α x hx
  obtain ⟨h1, h2⟩ := hD (castIndex hjk α) x hx
  exact ⟨by rw [← coordinateDerivative_castIndex hjk α]; exact h1,
    fun i j' => by rw [← coordinateDerivative_castIndex hjk α]; exact h2 i j'⟩

end DedekindZetaZeroFree.KPContLocalRegularity.SobolevIteration.Iteration

end

end

section

noncomputable section

namespace DedekindZetaZeroFree.KPContLocalRegularity.SobolevIteration.Iteration

open MeasureTheory KPContLocalNorm KPContLocalEnergy.SobolevEnergyEstimates.Raw

 def lowerIndex {n k l : ℕ} (hkl : k ≤ l) (α : MultiIndex n k) : MultiIndex n l :=
  ⟨fun i => ⟨(α.val i).val, by have := (α.val i).isLt; omega⟩, α.property.trans hkl⟩
 def lowerSobolev {n k l : ℕ} {B : LocalBall n} (hkl : k ≤ l)
    (u : IntegerSobolev B l) : IntegerSobolev B k where
  derivatives α := u.derivatives (lowerIndex hkl α)
  weak_derivatives α := u.weak_derivatives (lowerIndex hkl α)
private theorem lower_value {n k l : ℕ} {B : LocalBall n} (hkl : k ≤ l)
    (u : IntegerSobolev B l) : value (lowerSobolev hkl u) = value u := rfl
private theorem lower_norm {n k l : ℕ} {B : LocalBall n} (hkl : k ≤ l)
    (u : IntegerSobolev B l) : (lowerSobolev hkl u).sobolevNorm ≤ u.sobolevNorm := by
  classical
  apply Real.sqrt_le_sqrt
  change (∑ α : MultiIndex n k, ‖u.derivatives (lowerIndex hkl α)‖ ^ 2) ≤
    ∑ α : MultiIndex n l, ‖u.derivatives α‖ ^ 2
  apply Finset.sum_le_sum_of_injOn (lowerIndex hkl)
  · intro α _ β _ hab
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact congrArg (fun a : MultiIndex n l => (a.val i).val) hab
  · intro α _; exact Finset.mem_univ _
  · intro α _; exact le_rfl
  · intro α _ _; exact sq_nonneg _

theorem compose_nested_integer_gain {n r : ℕ}
    {inner mid outer : LocalBall n} {cρ Cρ κ Λ M C K : ℝ}
    (hmo : mid.carrier ⊆ outer.carrier) (him : inner.carrier ⊆ mid.carrier)
    (D : Coefficients outer cρ Cρ κ Λ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hprevious : Raw.WeakIntegerEstimate mid outer D r M C)
    (hbootstrap : ∀ z : ℂ, ‖z‖ ≤ M →
      ∀ (u₁ : IntegerSobolev mid 1) (u : IntegerSobolev mid (r + 2))
        (h : IntegerSobolev mid (r + 1)),
        Represents u (fun x => value u₁ x) →
        WeakEquation (restrictCoefficients hmo D) z u₁ (value h) →
        ∃ v : IntegerSobolev inner (r + 1 + 2),
          Represents v (fun x => value u₁ x) ∧
          v.sobolevNorm ≤ K * (u.sobolevNorm + h.sobolevNorm)) :
    Raw.WeakIntegerEstimate inner outer D (r + 1) M (K * (C + 1)) := by
  intro z hz u h heq
  let hlow : IntegerSobolev outer r := lowerSobolev (by omega) h
  have heqLow : WeakEquation D z u (value hlow) := by
    simpa only [hlow, lower_value] using heq
  obtain ⟨v, hv, hvnorm⟩ := hprevious z hz u hlow heqLow
  obtain ⟨u₁, g, hu₁, hg, hu₁norm, hgnorm, heqMid⟩ :=
    restrict_weak_equation hmo D z u (value h) heq
  let hm := KPContLocalEnergy.restrictSobolev hmo h
  have hu₁value : Represents u₁ (fun x => value u x) :=
    hu₁ (zeroIndex n 1)
  change (fun x => value u₁ x) =ᵐ[volume.restrict mid.carrier]
    (fun x => value u x) at hu₁value
  change (fun x => value v x) =ᵐ[volume.restrict mid.carrier]
    (fun x => value u x) at hv
  have hmg : g = value hm := by
    apply Lp.ext
    have hh : (fun x => value hm x) =ᵐ[volume.restrict mid.carrier]
        (fun x => value h x) := KPContLocalEnergy.restrictSobolev_represents hmo h
    exact Filter.EventuallyEq.trans hg hh.symm
  rw [hmg] at heqMid
  obtain ⟨w, hw, hwnorm⟩ := hbootstrap z hz u₁ v hm
    (Filter.EventuallyEq.trans hv hu₁value.symm) heqMid
  refine ⟨w, ?_, ?_⟩
  · have hi : (fun x => value u₁ x) =ᵐ[volume.restrict inner.carrier]
        (fun x => value u x) :=
      ae_mono (Measure.restrict_mono him le_rfl) hu₁value
    exact Filter.EventuallyEq.trans hw hi
  · have hlowNorm : hlow.sobolevNorm ≤ h.sobolevNorm := lower_norm (by omega) h
    have hmNorm : hm.sobolevNorm ≤ h.sobolevNorm :=
      KPContLocalEnergy.sobolevNorm_restrictSobolev_le hmo h
    calc
      w.sobolevNorm ≤ K * (v.sobolevNorm + hm.sobolevNorm) := hwnorm
      _ ≤ K * (C * (‖value u‖ + h.sobolevNorm) + h.sobolevNorm) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (hvnorm.trans (mul_le_mul_of_nonneg_left
            (add_le_add_right hlowNorm _) hC)) hmNorm) hK
      _ ≤ K * ((C + 1) * (‖value u‖ + h.sobolevNorm)) := by
        apply mul_le_mul_of_nonneg_left _ hK
        nlinarith [norm_nonneg (value u)]
      _ = K * (C + 1) * (‖value u‖ + h.sobolevNorm) := by ring

end DedekindZetaZeroFree.KPContLocalRegularity.SobolevIteration.Iteration

end

end

section

noncomputable section

namespace DedekindZetaZeroFree.KPContLocalRegularity.SobolevIteration.Iteration

open MeasureTheory KPContLocalNorm KPContLocalEnergy.SobolevEnergyEstimates.Raw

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

private theorem sum_counts_list {n : ℕ} (l : List (Fin n)) :
    (∑ i, l.count i) = l.length := by
  classical
  rw [← List.sum_toFinset_count_eq_length l]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i hi hn
  exact List.count_eq_zero_of_not_mem (by simpa using hn)

private theorem split_index {n r s : ℕ} (γ : MultiIndex n (r+s)) :
    ∃ α : MultiIndex n r, ∃ β : MultiIndex n s,
      counts γ = counts α + counts β := by
  let l := γ.directions
  have hlen : l.length ≤ r+s := by
    rw [← sum_counts_list]
    simpa only [l, directions_count, counts] using γ.property
  let α : MultiIndex n r := indexOfCounts (fun i => (l.take r).count i) (by
    rw [sum_counts_list, List.length_take]
    exact min_le_left _ _)
  let β : MultiIndex n s := indexOfCounts (fun i => (l.drop r).count i) (by
    rw [sum_counts_list, List.length_drop]
    omega)
  refine ⟨α, β, ?_⟩
  funext i
  change counts γ i = (l.take r).count i + (l.drop r).count i
  rw [← List.count_append, List.take_append_drop]
  exact (directions_count γ i).symm

private theorem counts_ext {n k : ℕ} {α β : MultiIndex n k}
    (h : counts α = counts β) : α = β := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  exact congrFun h i

private theorem compose_weak {n r s : ℕ} {B : LocalBall n}
    (u : IntegerSobolev B r) (w : IntegerSobolev B s)
    (α : MultiIndex n r) (β : MultiIndex n s)
    (hw : Represents w (fun x => u.derivatives α x))
    (γ : MultiIndex n (r+s)) (hγ : counts γ = counts α + counts β) :
    IsWeakDerivative B γ (value u) (w.derivatives β) := by
  intro φ
  have h₁ := u.weak_derivatives α (derivativeTest β φ)
  have h₂ := w.weak_derivatives β φ
  have hab : (∑ i, (counts α + counts β) i) ≤ r+s := by
    simpa only [← hγ, counts] using γ.property
  have he : indexOfCounts (counts α + counts β) hab = γ :=
    counts_ext hγ.symm
  have hc : coordinateDerivative α (coordinateDerivative β (fun y => φ y)) =
      coordinateDerivative γ (fun y => φ y) := by
    rw [coordinate_add α β hab φ.contDiff, he]
  change (∫ x in B.carrier, value u x *
    coordinateDerivative α (coordinateDerivative β (fun y => φ y)) x) =
    (-1 : ℂ)^α.degree * (∫ x in B.carrier,
      u.derivatives α x * coordinateDerivative β (fun y => φ y) x) at h₁
  have hi : (∫ x in B.carrier, u.derivatives α x *
      coordinateDerivative β (fun y => φ y) x) =
      ∫ x in B.carrier, value w x * coordinateDerivative β (fun y => φ y) x := by
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    rw [hx]
  have hd : γ.degree = α.degree + β.degree := by
    change (∑ i, counts γ i) = (∑ i, counts α i) + (∑ i, counts β i)
    rw [hγ, Pi.add_def, Finset.sum_add_distrib]
  rw [hc, hi] at h₁
  change (∫ x in B.carrier, value w x * coordinateDerivative β (fun y => φ y) x) =
    (-1 : ℂ)^β.degree * (∫ x in B.carrier, w.derivatives β x * φ x) at h₂
  rw [h₂, ← mul_assoc, ← pow_add, ← hd] at h₁
  exact h₁

theorem collect_shifted_sobolev_jets {n r s : ℕ} {B : LocalBall n}
    (u : IntegerSobolev B r) (q : MultiIndex n r → IntegerSobolev B s)
    (hq : ∀ α : MultiIndex n r,
      Represents (q α) (fun x => u.derivatives α x)) :
    ∃ v : IntegerSobolev B (r + s),
      Represents v (fun x => value u x) ∧
      v.sobolevNorm ≤ Real.sqrt (∑ α : MultiIndex n r, (q α).sobolevNorm ^ 2) := by
  classical
  have hex (γ : MultiIndex n (r+s)) :
      ∃ p : MultiIndex n r × MultiIndex n s, counts γ = counts p.1 + counts p.2 := by
    obtain ⟨α, β, h⟩ := split_index γ
    exact ⟨(α, β), h⟩
  let f (γ : MultiIndex n (r+s)) := Classical.choose (hex γ)
  have hf (γ : MultiIndex n (r+s)) : counts γ = counts (f γ).1 + counts (f γ).2 :=
    Classical.choose_spec (hex γ)
  let d (γ : MultiIndex n (r+s)) : BallL2 B := (q (f γ).1).derivatives (f γ).2
  have hzα : (f (zeroIndex n (r+s))).1 = zeroIndex n r := by
    apply counts_ext
    funext i
    have hh := congrFun (hf (zeroIndex n (r+s))) i
    change 0 = counts (f (zeroIndex n (r+s))).1 i +
      counts (f (zeroIndex n (r+s))).2 i at hh
    change counts (f (zeroIndex n (r+s))).1 i = 0
    omega
  have hzβ : (f (zeroIndex n (r+s))).2 = zeroIndex n s := by
    apply counts_ext
    funext i
    have hh := congrFun (hf (zeroIndex n (r+s))) i
    change 0 = counts (f (zeroIndex n (r+s))).1 i +
      counts (f (zeroIndex n (r+s))).2 i at hh
    change counts (f (zeroIndex n (r+s))).2 i = 0
    omega
  have hz : d (zeroIndex n (r+s)) = value u := by
    dsimp only [d]
    rw [hzα, hzβ]
    exact Lp.ext (hq (zeroIndex n r))
  let v : IntegerSobolev B (r+s) := ⟨d, by
    intro γ
    change IsWeakDerivative B γ (d (zeroIndex n (r+s))) (d γ)
    rw [hz]
    exact compose_weak u (q (f γ).1) (f γ).1 (f γ).2 (hq _) γ (hf γ)⟩
  refine ⟨v, ?_, ?_⟩
  · change ∀ᵐ x ∂volume.restrict B.carrier, d (zeroIndex n (r+s)) x = value u x
    rw [hz]
    exact Filter.Eventually.of_forall (fun _ => rfl)
  · apply Real.sqrt_le_sqrt
    change (∑ γ : MultiIndex n (r+s), ‖d γ‖ ^ 2) ≤ _
    have hinj : Function.Injective f := by
      intro γ δ h
      apply counts_ext
      rw [hf γ, hf δ, h]
    have hsum : (∑ γ : MultiIndex n (r+s), ‖d γ‖ ^ 2) ≤
        ∑ p : MultiIndex n r × MultiIndex n s, ‖(q p.1).derivatives p.2‖ ^ 2 := by
      apply Finset.sum_le_sum_of_injOn f (hinj.injOn)
        (Finset.subset_univ _)
      · intro γ hγ
        exact le_rfl
      · intro p hp hnp
        exact sq_nonneg _
    refine hsum.trans_eq ?_
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro α hα
    exact (q α).sobolevNorm_sq.symm

end DedekindZetaZeroFree.KPContLocalRegularity.SobolevIteration.Iteration

end

end

section

noncomputable section

set_option maxHeartbeats 1000000

namespace DedekindZetaZeroFree.KPContLocalRegularity.SobolevIteration

open MeasureTheory KPContLocalNorm KPContLocalEnergy.SobolevEnergyEstimates.Raw

 def L2Bound {n : ℕ} (B : LocalBall n) (f : Space n → ℂ) (C : ℝ) : Prop :=
  ∃ hf : MemLp f 2 (volume.restrict B.carrier), ‖hf.toLp f‖ ≤ C

private theorem bound_mono {n : ℕ} {B : LocalBall n} {f : Space n → ℂ} {C C' : ℝ}
    (hf : L2Bound B f C) (h : C ≤ C') : L2Bound B f C' := by
  obtain ⟨hf, hn⟩ := hf
  exact ⟨hf, hn.trans h⟩

private theorem bound_add {n : ℕ} {B : LocalBall n} {f g : Space n → ℂ} {C D : ℝ}
    (hf : L2Bound B f C) (hg : L2Bound B g D) :
    L2Bound B (fun x => f x + g x) (C + D) := by
  obtain ⟨hf, hn⟩ := hf
  obtain ⟨hg, hm⟩ := hg
  refine ⟨hf.add hg, ?_⟩
  change ‖(hf.add hg).toLp (f + g)‖ ≤ C + D
  rw [MemLp.toLp_add hf hg]
  exact (norm_add_le _ _).trans (add_le_add hn hm)

private theorem bound_sum {n : ℕ} {B : LocalBall n} {ι : Type*}
    (s : Finset ι) (f : ι → Space n → ℂ) (C : ι → ℝ)
    (hf : ∀ i ∈ s, L2Bound B (f i) (C i)) :
    L2Bound B (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using (MemLp.zero' : MemLp (fun _ : Space n => (0 : ℂ)) 2 (volume.restrict B.carrier)), by simp⟩
  | @insert i s hi ih =>
    simpa [Finset.sum_insert hi] using
      bound_add (hf i (by simp)) (ih (fun j hj => hf j (by simp [hj])))

private theorem bound_mul {n : ℕ} {B : LocalBall n} {a f : Space n → ℂ} {A C : ℝ}
    (hA : 0 ≤ A) (ha : AEStronglyMeasurable a (volume.restrict B.carrier))
    (hab : ∀ x ∈ B.carrier, ‖a x‖ ≤ A) (hf : L2Bound B f C) :
    L2Bound B (fun x => a x * f x) (A * C) := by
  obtain ⟨hf, hn⟩ := hf
  have hmeas := ha.mul hf.aestronglyMeasurable
  have hle : ∀ᵐ x ∂volume.restrict B.carrier, ‖a x * f x‖ ≤ A * ‖f x‖ := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hab x hx) (norm_nonneg _)
  have hm := hf.of_le_mul hmeas hle
  refine ⟨hm, ?_⟩
  have hh : ∀ᵐ x ∂volume.restrict B.carrier,
      ‖hm.toLp (fun x => a x * f x) x‖ ≤ A * ‖hf.toLp f x‖ := by
    filter_upwards [hle, hm.coeFn_toLp, hf.coeFn_toLp] with x hx h1 h2
    change ‖hm.toLp (a * f) x‖ ≤ A * ‖hf.toLp f x‖
    rw [h1, h2]
    exact hx
  exact (Lp.norm_le_mul_norm_of_ae_le_mul hh).trans
    (mul_le_mul_of_nonneg_left hn hA)

private theorem bound_jet {n k : ℕ} {B : LocalBall n}
    (u : IntegerSobolev B k) (γ : Counts n) :
    L2Bound B (fun x => jet u γ x) u.sobolevNorm := by
  have hu : 0 ≤ u.sobolevNorm := Real.sqrt_nonneg _
  have hnorm : ‖jet u γ‖ ≤ u.sobolevNorm := by
    unfold jet
    split_ifs with hγ
    · have hs : ‖u.derivatives (indexOfCounts γ hγ)‖ ^ 2 ≤ u.normSq :=
        by
          unfold IntegerSobolev.normSq
          exact Finset.single_le_sum (fun α _ => sq_nonneg ‖u.derivatives α‖) (Finset.mem_univ _)
      have := u.sobolevNorm_sq
      nlinarith [norm_nonneg (u.derivatives (indexOfCounts γ hγ))]
    · simpa using hu
  refine ⟨Lp.memLp _, ?_⟩
  simpa using hnorm

private theorem coeff_smooth {n : ℕ} {B : LocalBall n} (γ : Counts n)
    {f : Space n → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f B.carrier) :
    AEStronglyMeasurable (coefficientJet γ f) (volume.restrict B.carrier) := by
  have hh : ∀ l : List (Fin n),
      ContDiffOn ℝ (⊤ : ℕ∞) (coordinateDerivativeList l f) B.carrier := by
    intro l
    induction l with
    | nil => exact hf
    | cons i l ih =>
      exact (ih.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const
  exact (hh _).continuousOn.aestronglyMeasurable Metric.isOpen_ball.measurableSet

private theorem coeff_bound {n k : ℕ} {B : LocalBall n} {L : ℝ}
    {f : Space n → ℂ} (hf : ∀ α : MultiIndex n k, ∀ x ∈ B.carrier,
      ‖coordinateDerivative α f x‖ ≤ L) (γ : Counts n) (hγ : (∑ i, γ i) ≤ k) :
    ∀ x ∈ B.carrier, ‖coefficientJet γ f x‖ ≤ L := by
  exact hf (indexOfCounts γ hγ)

private theorem bound_sum_uniform {n : ℕ} {B : LocalBall n} {ι : Type*} [Fintype ι]
    (s : Finset ι) (f : ι → Space n → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i ∈ s, L2Bound B (f i) C) :
    L2Bound B (fun x => ∑ i ∈ s, f i x) ((Fintype.card ι : ℝ) * C) := by
  apply bound_mono (bound_sum s f (fun _ => C) hf)
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast s.card_le_univ) hC

private theorem counts_bound {n k : ℕ} (α : MultiIndex n k) :
    (∑ i, counts α i) ≤ k := α.property

private theorem counts_unit_bound {n k : ℕ} (α : MultiIndex n k) (j : Fin n) :
    (∑ i, (counts α + unitCount j) i) ≤ k + 1 := by
  simpa [Pi.add_apply, unitCount, Finset.sum_add_distrib] using Nat.add_le_add_right (counts_bound α) 1

theorem commutatorSource_memLp_bound (n r : ℕ) (cρ Cρ κ Λ L M : ℝ)
    (hcρ : 0 < cρ) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ (B : LocalBall n)
      (D : Coefficients B cρ Cρ κ Λ),
      Raw.BoundedCoefficientDerivatives D (r + 1) L →
      ∀ (z : ℂ), ‖z‖ ≤ M →
      ∀ (u : IntegerSobolev B (r + 1)) (h : IntegerSobolev B r)
        (α : MultiIndex n r),
      ∃ hg : MemLp (commutatorSource D z u h α) 2 (volume.restrict B.carrier),
        ‖hg.toLp (commutatorSource D z u h α)‖ ≤
          K * (u.sobolevNorm + h.sobolevNorm) := by
  classical
  let Q : ℝ := 1 + ∑ a : MultiIndex n r, ∑ b : MultiIndex n r, (multiChoose a b : ℝ)
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    positivity
  have hchoose : ∀ a b : MultiIndex n r, (multiChoose a b : ℝ) ≤ Q := by
    intro a b
    have hb : (multiChoose a b : ℝ) ≤ ∑ b' : MultiIndex n r, (multiChoose a b' : ℝ) :=
      Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ b)
    have ha : (∑ b' : MultiIndex n r, (multiChoose a b' : ℝ)) ≤
        ∑ a' : MultiIndex n r, ∑ b' : MultiIndex n r, (multiChoose a' b' : ℝ) :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_univ a)
    dsimp [Q]
    linarith
  let N : ℝ := Fintype.card (MultiIndex n r)
  let A : ℝ := N * Q * L * (1 + M + 2 * (n : ℝ) * n)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨1 + cρ⁻¹ * A, by positivity, ?_⟩
  intro B D hD z hz u h α
  let ρ : Space n → ℂ := fun x => (D.density x : ℂ)
  let b (i j : Fin n) : Space n → ℂ := fun x => ((D.density x * D.matrix x i j : ℝ) : ℂ)
  have hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ B.carrier :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn D.density_smooth
  have hb : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (b i j) B.carrier := by
    intro i j
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn (D.density_smooth.mul (D.matrix_smooth i j))
  have hρb : ∀ γ : Counts n, (∑ i, γ i) ≤ r + 1 →
      ∀ x ∈ B.carrier, ‖coefficientJet γ ρ x‖ ≤ L := by
    intro γ hγ
    exact coeff_bound (fun a x hx => (hD a x hx).1) γ hγ
  have hbb : ∀ i j (γ : Counts n), (∑ i, γ i) ≤ r + 1 →
      ∀ x ∈ B.carrier, ‖coefficientJet γ (b i j) x‖ ≤ L := by
    intro i j γ hγ
    exact coeff_bound (fun a x hx => (hD a x hx).2 i j) γ hγ
  let S := u.sobolevNorm + h.sobolevNorm
  have hu0 : 0 ≤ u.sobolevNorm := Real.sqrt_nonneg _
  have hh0 : 0 ≤ h.sobolevNorm := Real.sqrt_nonneg _
  have hS : 0 ≤ S := add_nonneg hu0 hh0
  have hjetu : ∀ γ, L2Bound B (fun x => jet u γ x) S :=
    fun γ => bound_mono (bound_jet u γ) (by dsimp [S]; linarith)
  have hjeth : ∀ γ, L2Bound B (fun x => jet h γ x) S :=
    fun γ => bound_mono (bound_jet h γ) (by dsimp [S]; linarith)
  have hterm : ∀ (β : MultiIndex n r) (γ : Counts n) (f g : Space n → ℂ),
      ContDiffOn ℝ (⊤ : ℕ∞) f B.carrier →
      (∀ x ∈ B.carrier, ‖coefficientJet γ f x‖ ≤ L) → L2Bound B g S →
      L2Bound B (fun x => (multiChoose α β : ℂ) * coefficientJet γ f x * g x)
        (Q * L * S) := by
    intro β γ f g hf hfb hg
    have ht := bound_mul (a := fun _ => (multiChoose α β : ℂ))
      (Nat.cast_nonneg (multiChoose α β)) aestronglyMeasurable_const
      (fun x hx => by simp) (bound_mul hL (coeff_smooth γ hf) hfb hg)
    apply bound_mono (by simpa only [mul_assoc] using ht)
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right (hchoose α β) (mul_nonneg hL hS)
  let below := Finset.univ.filter (fun β : MultiIndex n r => ∀ i, counts β i ≤ counts α i)
  let positive := below.filter (fun β => 0 < β.degree)
  have hd : ∀ β : MultiIndex n r, (∑ i, counts β i) ≤ r + 1 :=
    fun β => (counts_bound β).trans (Nat.le_succ r)
  have hfirst : L2Bound B (fun x => ∑ β ∈ below,
      (multiChoose α β : ℂ) * coefficientJet (counts β) ρ x * jet h (counts α - counts β) x)
      (N * (Q * L * S)) :=
    bound_sum_uniform below _ (by positivity)
      (fun β hβ => hterm β (counts β) ρ _ hρ (hρb _ (hd β)) (hjeth _))
  have hsecond : L2Bound B (fun x => ∑ β ∈ positive,
      (multiChoose α β : ℂ) * coefficientJet (counts β) ρ x * jet u (counts α - counts β) x)
      (N * (Q * L * S)) :=
    bound_sum_uniform positive _ (by positivity)
      (fun β hβ => hterm β (counts β) ρ _ hρ (hρb _ (hd β)) (hjetu _))
  have hthird : L2Bound B (fun x => ∑ i, ∑ j, ∑ β ∈ positive,
      (multiChoose α β : ℂ) *
        (coefficientJet (counts β + unitCount i) (b i j) x * jet u (counts α - counts β + unitCount j) x +
         coefficientJet (counts β) (b i j) x * jet u (counts α - counts β + unitCount i + unitCount j) x))
      ((n : ℝ) * ((n : ℝ) * (N * (2 * (Q * L * S))))) := by
    have hncard : (n : ℝ) = (Fintype.card (Fin n) : ℝ) := by simp
    rw [hncard]
    apply bound_sum_uniform Finset.univ _ (by positivity)
    intro i hi
    apply bound_sum_uniform Finset.univ _ (by positivity)
    intro j hj
    apply bound_sum_uniform positive _ (by positivity)
    intro β hβ
    have ht1 := hterm β (counts β + unitCount i) (b i j) _ (hb i j)
      (hbb i j _ (counts_unit_bound β i)) (hjetu (counts α - counts β + unitCount j))
    have ht2 := hterm β (counts β) (b i j) _ (hb i j)
      (hbb i j _ (hd β)) (hjetu (counts α - counts β + unitCount i + unitCount j))
    simpa only [mul_add, two_mul, mul_assoc] using bound_add ht1 ht2
  have hzin := bound_mul hM aestronglyMeasurable_const (fun x hx => hz) hsecond
  have hinn := bound_add (bound_add hfirst hzin) hthird
  have hin : L2Bound B (fun x =>
      ((∑ β ∈ below, (multiChoose α β : ℂ) * coefficientJet (counts β) ρ x * jet h (counts α - counts β) x) +
       z * (∑ β ∈ positive, (multiChoose α β : ℂ) * coefficientJet (counts β) ρ x * jet u (counts α - counts β) x) +
       ∑ i, ∑ j, ∑ β ∈ positive, (multiChoose α β : ℂ) *
         (coefficientJet (counts β + unitCount i) (b i j) x * jet u (counts α - counts β + unitCount j) x +
          coefficientJet (counts β) (b i j) x * jet u (counts α - counts β + unitCount i + unitCount j) x))) (A * S) := by
    apply bound_mono hinn
    dsimp [A]
    ring_nf
    exact le_rfl
  have hρnz : ∀ x ∈ B.carrier, ρ x ≠ 0 := by
    intro x hx
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (hcρ.trans_le (D.density_bounds x hx).1))
  have hinv : ∀ x ∈ B.carrier, ‖(ρ x)⁻¹‖ ≤ cρ⁻¹ := by
    intro x hx
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hcρ.trans_le (D.density_bounds x hx).1)]
    exact (inv_le_inv₀ (hcρ.trans_le (D.density_bounds x hx).1) hcρ).mpr (D.density_bounds x hx).1
  have hout := bound_mul (le_of_lt (inv_pos.mpr hcρ))
    ((hρ.continuousOn.inv₀ hρnz).aestronglyMeasurable Metric.isOpen_ball.measurableSet) hinv hin
  apply bound_mono hout
  dsimp [S]
  nlinarith

end DedekindZetaZeroFree.KPContLocalRegularity.SobolevIteration

end

end

section

noncomputable section

namespace DedekindZetaZeroFree.KPContLocalRegularity.SobolevIteration.Iteration

open MeasureTheory KPContLocalNorm KPContLocalEnergy.SobolevEnergyEstimates.Raw

 def canonicalCoefficients {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : Coefficients B cρ Cρ κ Λ) : KPContLocalEnergy.Coefficients B cρ Cρ κ Λ where
  density := D.density
  matrix := D.matrix
  density_smooth := D.density_smooth
  matrix_smooth := D.matrix_smooth
  density_bounds := D.density_bounds
  symmetric := D.symmetric
  ellipticity := D.ellipticity
  upper_bound := D.upper_bound

private theorem first_derivative_bound {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ L : ℝ}
    (D : Coefficients B cρ Cρ κ Λ) (hD : Raw.BoundedCoefficientDerivatives D 1 L) :
    KPContLocalDifference.BoundedFirstDerivatives (canonicalCoefficients D) L := by
  intro x hx i j k
  have h := (hD (firstIndex k) x hx).2 i j
  simp only [coordinateDerivative, KPContLocalEnergy.SobolevEnergyEstimates.firstIndex_directions,
    coordinateDerivativeList] at h
  let f : Space n → ℝ := fun y => D.density y * D.matrix y i j
  have hf : DifferentiableAt ℝ f x :=
    ((D.density_smooth.mul (D.matrix_smooth i j)).differentiableOn (by simp)).differentiableAt
      (Metric.isOpen_ball.mem_nhds hx)
  have heq : fderiv ℝ (fun y => (f y : ℂ)) x = Complex.ofRealCLM.comp (fderiv ℝ f x) :=
    (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  change ‖fderiv ℝ f x (EuclideanSpace.single k 1)‖ ≤ L
  change ‖fderiv ℝ (fun y => (f y : ℂ)) x (EuclideanSpace.single k 1)‖ ≤ L at h
  rw [heq] at h
  simpa using h

private theorem jet_norm_le {n k : ℕ} {B : LocalBall n}
    (u : IntegerSobolev B k) (γ : Counts n) : ‖jet u γ‖ ≤ u.sobolevNorm := by
  have hu : 0 ≤ u.sobolevNorm := Real.sqrt_nonneg _
  unfold jet
  split_ifs with hγ
  · have hs : ‖u.derivatives (indexOfCounts γ hγ)‖ ^ 2 ≤ u.normSq :=
      Finset.single_le_sum (fun α _ => sq_nonneg ‖u.derivatives α‖) (Finset.mem_univ _)
    have := u.sobolevNorm_sq
    nlinarith [norm_nonneg (u.derivatives (indexOfCounts γ hγ))]
  · simpa using hu

private theorem finite_sqrt_bound {ι : Type*} [Fintype ι] (f : ι → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ T) :
    Real.sqrt (∑ i, f i ^ 2) ≤ ((Fintype.card ι : ℝ) + 1) * T := by
  have hs : (∑ i, f i ^ 2) ≤ (Fintype.card ι : ℝ) * T ^ 2 := by
    calc
      _ ≤ ∑ _ : ι, T ^ 2 := Finset.sum_le_sum fun i _ => by
        nlinarith [(hf i).1, (hf i).2]
      _ = _ := by simp
  have hp : 0 ≤ ∑ i, f i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he := Real.sq_sqrt hp
  have hn : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hn' : (Fintype.card ι : ℝ) ≤ ((Fintype.card ι : ℝ) + 1) ^ 2 := by nlinarith
  have hsq := mul_le_mul_of_nonneg_right hn' (sq_nonneg T)
  have hnonneg : 0 ≤ ((Fintype.card ι : ℝ) + 1) * T := by positivity
  nlinarith [Real.sqrt_nonneg (∑ i, f i ^ 2)]

theorem quantitative_shifted_jet_gain (n r : ℕ) (hn : 0 < n)
    (a R cρ Cρ κ Λ L M : ℝ) (ha : 0 < a) (haR : a < R)
    (hcρ : 0 < cρ) (hκ : 0 < κ) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ inner outer : LocalBall n,
      inner.center = outer.center → inner.radius = a → outer.radius = R →
      ∀ D : Coefficients outer cρ Cρ κ Λ,
        Raw.BoundedCoefficientDerivatives D (r + 1) L →
        ∀ z : ℂ, ‖z‖ ≤ M →
        ∀ (u₁ : IntegerSobolev outer 1) (u : IntegerSobolev outer (r + 1))
          (h : IntegerSobolev outer r),
          Represents u (fun x => value u₁ x) → WeakEquation D z u₁ (value h) →
          ∃ (w : IntegerSobolev inner r)
            (q : MultiIndex n r → IntegerSobolev inner 2),
            Represents w (fun x => value u₁ x) ∧
            (∀ α : MultiIndex n r,
              Represents (q α) (fun x => w.derivatives α x)) ∧
            Real.sqrt (∑ α : MultiIndex n r, (q α).sobolevNorm ^ 2) ≤
              C * (u.sobolevNorm + h.sobolevNorm) := by
  classical
  obtain ⟨K, hK, hcomm⟩ := commutatorSource_memLp_bound n r cρ Cρ κ Λ L M hcρ hL hM
  obtain ⟨H, hH, hh2⟩ := kp_cont_local_difference_h2 n hn a R cρ Cρ κ Λ L M
    ha haR hcρ hκ hL hM
  let J : ℝ := (Fintype.card (MultiIndex n 1) : ℝ) + 1
  let N : ℝ := (Fintype.card (MultiIndex n r) : ℝ) + 1
  refine ⟨N * H * (J + K), by dsimp [N, J]; positivity, ?_⟩
  intro inner outer hc hi ho D hD z hz u₁ u h hu heq
  have hsub : inner.carrier ⊆ outer.carrier := by
    change Metric.ball inner.center inner.radius ⊆ Metric.ball outer.center outer.radius
    rw [hc, hi, ho]
    exact Metric.ball_subset_ball haR.le
  let b : IntegerSobolev outer r :=
    ⟨fun δ => jet u (counts δ), by
      intro δ
      have hzero : counts (zeroIndex n r) = 0 := rfl
      have hh := jet_weak_derivative u (zeroIndex n r) δ
        (by simp only [hzero, Pi.zero_apply, Finset.sum_const_zero]; omega)
        (by simpa only [hzero, zero_add, counts] using δ.property.trans (Nat.le_succ r))
      change IsWeakDerivative outer δ (jet u (counts (zeroIndex n r))) _
      simpa only [hzero, zero_add] using hh⟩
  obtain ⟨w, hw, _⟩ := KPContLocalEnergy.SobolevEnergyEstimates.restrict_integerSobolev inner outer hsub b
  have hbval : value b = value u := by
    change jet u (counts (zeroIndex n r)) = value u
    unfold jet
    rw [dif_pos (show (∑ i, counts (zeroIndex n r) i) ≤ r + 1 by
      simp [counts, zeroIndex])]
    rfl
  have hwrep : Represents w (fun x => value u₁ x) := by
    have hv := hw (zeroIndex n r)
    change ∀ᵐ x ∂volume.restrict inner.carrier, value w x = value b x at hv
    rw [hbval] at hv
    filter_upwards [hv, ae_restrict_of_ae_restrict_of_subset hsub hu] with x hx hy
    exact hx.trans hy
  have hgain : ∀ α : MultiIndex n r, ∃ v : IntegerSobolev inner 2,
      Represents v (fun x => w.derivatives α x) ∧
      v.sobolevNorm ≤ H * (J + K) * (u.sobolevNorm + h.sobolevNorm) := by
    intro α
    obtain ⟨hg, hgnorm⟩ := hcomm outer D hD z hz u h α
    obtain ⟨t, ht, hteq⟩ := differentiated_weak_equation D hcρ z u₁ u h hu heq α hg
    have htval : ∀ᵐ x ∂volume.restrict outer.carrier, value t x = jet u (counts α) x := by
      simpa only [value, show counts (zeroIndex n 1) = 0 from rfl, add_zero] using
        ht (zeroIndex n 1)
    have htnorm : t.sobolevNorm ≤ J * u.sobolevNorm := by
      apply (finite_sqrt_bound (fun δ => ‖t.derivatives δ‖) (Real.sqrt_nonneg _)
        (fun δ => ⟨norm_nonneg _, ?_⟩))
      have he : t.derivatives δ = jet u (counts α + counts δ) := Lp.ext (ht δ)
      rw [he]
      exact jet_norm_le u _
    obtain ⟨v, hv, hvnorm⟩ := hh2 inner outer hc hi ho (canonicalCoefficients D)
      (first_derivative_bound D (coefficient_bound_lower_order D (by omega) hD))
      z hz t (hg.toLp (commutatorSource D z u h α)) hteq
    refine ⟨v, ?_, ?_⟩
    · have htval' := ae_restrict_of_ae_restrict_of_subset hsub htval
      have hwα := hw α
      change ∀ᵐ x ∂volume.restrict inner.carrier,
        w.derivatives α x = jet u (counts α) x at hwα
      filter_upwards [hv, htval', hwα] with x hx hy hz'
      exact hx.trans (hy.trans hz'.symm)
    · calc
        v.sobolevNorm ≤ H * (t.sobolevNorm + ‖hg.toLp (commutatorSource D z u h α)‖) := hvnorm
        _ ≤ H * (J * u.sobolevNorm + K * (u.sobolevNorm + h.sobolevNorm)) :=
          mul_le_mul_of_nonneg_left (add_le_add htnorm hgnorm) hH.le
        _ ≤ H * (J + K) * (u.sobolevNorm + h.sobolevNorm) := by
          have hu0 : 0 ≤ u.sobolevNorm := Real.sqrt_nonneg _
          have hh0 : 0 ≤ h.sobolevNorm := Real.sqrt_nonneg _
          have hJ : 0 ≤ J := by dsimp [J]; positivity
          have hhJ : 0 ≤ J * h.sobolevNorm := mul_nonneg hJ hh0
          have hinner : J * u.sobolevNorm + K * (u.sobolevNorm + h.sobolevNorm) ≤
              (J + K) * (u.sobolevNorm + h.sobolevNorm) := by nlinarith only [hhJ]
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hinner hH.le
  choose q hq hqnorm using hgain
  refine ⟨w, q, hwrep, hq, ?_⟩
  have hbound := finite_sqrt_bound (fun α => (q α).sobolevNorm)
    (show 0 ≤ H * (J + K) * (u.sobolevNorm + h.sobolevNorm) by
      have hu0 : 0 ≤ u.sobolevNorm := Real.sqrt_nonneg _
      have hh0 : 0 ≤ h.sobolevNorm := Real.sqrt_nonneg _
      dsimp [J]; positivity)
    (fun α => ⟨Real.sqrt_nonneg _, hqnorm α⟩)
  dsimp only [N] at *
  convert hbound using 1 <;> ring

end DedekindZetaZeroFree.KPContLocalRegularity.SobolevIteration.Iteration

end

end

section

set_option maxHeartbeats 1000000

noncomputable section

namespace DedekindZetaZeroFree.KPContLocalRegularity.SobolevIteration

open MeasureTheory KPContLocalNorm KPContLocalEnergy.SobolevEnergyEstimates KPContLocalEnergy.SobolevEnergyEstimates.Raw

private theorem derivative_unique {n k : ℕ} (B : LocalBall n) (α : MultiIndex n k)
    (f g v : BallL2 B) (hg : IsWeakDerivative B α f g)
    (hv : IsWeakDerivative B α f v) : g = v := by
  apply Lp.ext
  apply Distribution.ofFun_injective (Ω := B.toOpens) (μ := volume) (f := g) (f' := v)
    (locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp g).locallyIntegrable (by norm_num)))
    (locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp v).locallyIntegrable (by norm_num)))
    (n := (⊤ : ℕ∞))
  ext φ
  let ψ : TestFunction B.toOpens ℂ ⊤ :=
    ⟨fun x => (φ x : ℂ), Complex.ofRealCLM.contDiff.comp φ.contDiff,
      φ.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) rfl,
      (tsupport_comp_subset (g := fun t : ℝ => (t : ℂ)) rfl φ).trans φ.tsupport_subset⟩
  have h := (mul_left_cancel₀ (show (-1 : ℂ) ^ α.degree ≠ 0 by simp)
    ((hg ψ).symm.trans (hv ψ)))
  have heq (w : BallL2 B) : (∫ x, φ x • w x) = ∫ x in B.carrier, w x * ψ x := by
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero
      (s := B.carrier) (Filter.Eventually.of_forall (fun x hx => by
        simp only [φ.zero_on_compl hx, Pi.zero_apply, zero_smul]))]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by change φ x • w x = w x * (φ x : ℂ); simp [Complex.real_smul, mul_comm])
  rw [Distribution.ofFun_apply
    (locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp g).locallyIntegrable (by norm_num))),
    Distribution.ofFun_apply
    (locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp v).locallyIntegrable (by norm_num))),
    heq, heq]
  exact h

private theorem smooth_norm {n k : ℕ} (B : LocalBall n) (u : Space n → ℂ)
    (v : IntegerSobolev B k) (hv : RepresentsClassicalDerivatives v u) :
    v.sobolevNorm = Raw.functionSobolevNorm B k u := by
  unfold IntegerSobolev.sobolevNorm IntegerSobolev.normSq Raw.functionSobolevNorm
  congr 1
  apply Finset.sum_congr rfl
  intro α _
  rw [l2_norm_eq_functionL2Norm_of_ae B (v.derivatives α) (coordinateDerivative α u) (hv α)]

private theorem represents_classical {n k : ℕ} {B : LocalBall n} (u : Space n → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u B.carrier)
    (hL2 : ∀ α : MultiIndex n k, MemLp (coordinateDerivative α u) 2 (volume.restrict B.carrier))
    (v : IntegerSobolev B k) (hv : Represents v u) :
    RepresentsClassicalDerivatives v u := by
  obtain ⟨w, hw⟩ := smooth_has_integerSobolev_data B u hu hL2
  have hrep : RepresentsClassicalDerivatives w u := by
    intro α
    rw [hw α]
    exact (hL2 α).coeFn_toLp
  have heq : value v = value w := by
    apply Lp.ext
    have hwvalue : ∀ᵐ x ∂volume.restrict B.carrier, value w x = u x := by
      simpa only [value, coordinateDerivative_zeroIndex] using hrep (zeroIndex n k)
    filter_upwards [hv, hwvalue] with x hx hy
    exact hx.trans hy.symm
  intro α
  have hder : v.derivatives α = w.derivatives α := by
    apply derivative_unique B α (value v)
    · exact v.weak_derivatives α
    · rw [heq]
      exact w.weak_derivatives α
  rw [hder]
  exact hrep α

 def canonicalCoefficients {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : Coefficients B cρ Cρ κ Λ) : KPContLocalEnergy.Coefficients B cρ Cρ κ Λ where
  density := D.density
  matrix := D.matrix
  density_smooth := D.density_smooth
  matrix_smooth := D.matrix_smooth
  density_bounds := D.density_bounds
  symmetric := D.symmetric
  ellipticity := D.ellipticity
  upper_bound := D.upper_bound

private theorem first_derivative_bound {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ L : ℝ}
    (D : Coefficients B cρ Cρ κ Λ) (hD : Raw.BoundedCoefficientDerivatives D 1 L) :
    KPContLocalDifference.BoundedFirstDerivatives (canonicalCoefficients D) L := by
  intro x hx i j k
  have h := (hD (firstIndex k) x hx).2 i j
  simp only [coordinateDerivative, firstIndex_directions, coordinateDerivativeList] at h
  let f : Space n → ℝ := fun y => D.density y * D.matrix y i j
  have hf : DifferentiableAt ℝ f x :=
    ((D.density_smooth.mul (D.matrix_smooth i j)).differentiableOn (by simp)).differentiableAt
      (Metric.isOpen_ball.mem_nhds hx)
  have heq : fderiv ℝ (fun y => (f y : ℂ)) x = Complex.ofRealCLM.comp (fderiv ℝ f x) :=
    (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  change ‖fderiv ℝ f x (EuclideanSpace.single k 1)‖ ≤ L
  change ‖fderiv ℝ (fun y => (f y : ℂ)) x (EuclideanSpace.single k 1)‖ ≤ L at h
  rw [heq] at h
  simpa using h

private theorem value_norm_le {n k : ℕ} {B : LocalBall n} (u : IntegerSobolev B k) :
    ‖value u‖ ≤ u.sobolevNorm := by
  have hh : ‖value u‖ ^ 2 ≤ u.normSq :=
    Finset.single_le_sum (fun α _ => sq_nonneg ‖u.derivatives α‖)
      (Finset.mem_univ (zeroIndex n k))
  have hs := u.sobolevNorm_sq
  have hp : 0 ≤ u.sobolevNorm := Real.sqrt_nonneg _
  nlinarith [norm_nonneg (value u)]

private theorem sobolev_unique {n k : ℕ} {B : LocalBall n}
    (u v : IntegerSobolev B k) (heq : Represents u (fun x => value v x)) : u = v := by
  have hd : u.derivatives = v.derivatives := by
    funext α
    exact derivative_unique B α (value u) _ _ (u.weak_derivatives α)
      (by
        have h0 : value u = value v := Lp.ext heq
        rw [h0]
        exact v.weak_derivatives α)
  cases u
  cases v
  simp_all

private theorem quantitative_weak_zero_gain (n : ℕ) (hn : 0 < n)
    (a R cρ Cρ κ Λ L M : ℝ) (ha : 0 < a) (haR : a < R)
    (hcρ : 0 < cρ) (hκ : 0 < κ) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ inner outer : LocalBall n,
      inner.center = outer.center → inner.radius = a → outer.radius = R →
      ∀ D : Coefficients outer cρ Cρ κ Λ,
        Raw.BoundedCoefficientDerivatives D 1 L →
        Raw.WeakIntegerEstimate inner outer D 0 M C := by
  let b : ℝ := (a + R) / 2
  have hb : 0 < b := by dsimp [b]; linarith
  have hab : a < b := by dsimp [b]; linarith
  have hbR : b < R := by dsimp [b]; linarith
  obtain ⟨E, hE, henergy⟩ := kp_cont_local_energy_h1 n hn b R cρ Cρ κ Λ M hb hbR hcρ hκ hM
  obtain ⟨H, hH, hh2⟩ := kp_cont_local_difference_h2 n hn a b cρ Cρ κ Λ L M ha hab hcρ hκ hL hM
  refine ⟨H * (E + 1), by positivity, ?_⟩
  intro inner outer hc hi ho D hD z hz u h heq
  let mid : LocalBall n := ⟨hn, outer.center, b, hb⟩
  have hmo : mid.carrier ⊆ outer.carrier := by
    change Metric.ball outer.center b ⊆ Metric.ball outer.center outer.radius
    rw [ho]
    exact Metric.ball_subset_ball hbR.le
  have him : inner.carrier ⊆ mid.carrier := by
    change Metric.ball inner.center inner.radius ⊆ Metric.ball outer.center b
    rw [hc, hi]
    exact Metric.ball_subset_ball hab.le
  obtain ⟨v, hv, hvnorm⟩ := (henergy mid outer rfl rfl ho (canonicalCoefficients D)).1
    z hz u (value h) heq
  obtain ⟨w, g, hw, hg, hwnorm, hgnorm, hweq⟩ := restrict_weak_equation hmo D z u (value h) heq
  have hw0 : Represents w (fun x => value u x) := hw (zeroIndex n 1)
  have hvw : v = w := sobolev_unique v w (Filter.EventuallyEq.trans hv (Filter.EventuallyEq.symm hw0))
  let Dm := restrictCoefficients hmo D
  have hDm : Raw.BoundedCoefficientDerivatives Dm 1 L := fun α x hx => hD α x (hmo hx)
  obtain ⟨q, hq, hqnorm⟩ := hh2 inner mid hc hi rfl (canonicalCoefficients Dm)
    (first_derivative_bound Dm hDm) z hz v g (by rw [hvw]; exact hweq)
  refine ⟨q, Filter.EventuallyEq.trans hq (ae_restrict_of_ae_restrict_of_subset him hv), ?_⟩
  have hh : ‖value h‖ ≤ h.sobolevNorm := value_norm_le h
  have hu : 0 ≤ ‖value u‖ := norm_nonneg _
  have hh0 : 0 ≤ h.sobolevNorm := Real.sqrt_nonneg _
  calc
    q.sobolevNorm ≤ H * (v.sobolevNorm + ‖g‖) := hqnorm
    _ ≤ H * (E * (‖value u‖ + h.sobolevNorm) + h.sobolevNorm) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (hvnorm.trans (mul_le_mul_of_nonneg_left (add_le_add_right hh _) hE.le))
        (hgnorm.trans hh)) hH.le
    _ ≤ H * (E + 1) * (‖value u‖ + h.sobolevNorm) := by nlinarith

theorem quantitative_weak_integer_gain (n r : ℕ) (hn : 0 < n)
    (a R cρ Cρ κ Λ L M : ℝ) (ha : 0 < a) (haR : a < R)
    (hcρ : 0 < cρ) (hκ : 0 < κ) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ inner outer : LocalBall n,
      inner.center = outer.center → inner.radius = a → outer.radius = R →
      ∀ D : Coefficients outer cρ Cρ κ Λ,
        Raw.SmoothNearClosedBall D → Raw.BoundedCoefficientDerivatives D (r + 1) L →
        Raw.WeakIntegerEstimate inner outer D r M C := by
  induction r generalizing a R with
  | zero =>
    obtain ⟨C, hC, hest⟩ := quantitative_weak_zero_gain n hn a R cρ Cρ κ Λ L M
      ha haR hcρ hκ hL hM
    exact ⟨C, hC, fun inner outer hc hi ho D _hnear hD => hest inner outer hc hi ho D hD⟩
  | succ r ih =>
    let b : ℝ := (a + R) / 2
    have hb : 0 < b := by dsimp [b]; linarith
    have hab : a < b := by dsimp [b]; linarith
    have hbR : b < R := by dsimp [b]; linarith
    obtain ⟨C, hC, hprevious⟩ := ih b R hb hbR
    obtain ⟨K, hK, hshift⟩ := Iteration.quantitative_shifted_jet_gain n (r + 1) hn
      a b cρ Cρ κ Λ L M ha hab hcρ hκ hL hM
    refine ⟨K * (C + 1), by positivity, ?_⟩
    intro inner outer hc hi ho D hnear hD
    let mid : LocalBall n := ⟨hn, outer.center, b, hb⟩
    have hmo : mid.carrier ⊆ outer.carrier := by
      change Metric.ball outer.center b ⊆ Metric.ball outer.center outer.radius
      rw [ho]
      exact Metric.ball_subset_ball hbR.le
    have him : inner.carrier ⊆ mid.carrier := by
      change Metric.ball inner.center inner.radius ⊆ Metric.ball outer.center b
      rw [hc, hi]
      exact Metric.ball_subset_ball hab.le
    have hDlow : Raw.BoundedCoefficientDerivatives D (r + 1) L :=
      Iteration.coefficient_bound_lower_order D (by omega) hD
    have hprev := hprevious mid outer rfl rfl ho D hnear hDlow
    apply Iteration.compose_nested_integer_gain hmo him D hC.le hK.le hprev
    intro z hz u₁ u h hu heq
    have hDm : Raw.BoundedCoefficientDerivatives (restrictCoefficients hmo D) (r + 1 + 1) L :=
      fun α x hx => hD α x (hmo hx)
    obtain ⟨w, q, hw, hq, hqnorm⟩ := hshift inner mid hc hi rfl
      (restrictCoefficients hmo D) hDm z hz u₁ u h hu heq
    obtain ⟨v, hv, hvnorm⟩ := Iteration.collect_shifted_sobolev_jets w q hq
    exact ⟨v, Filter.EventuallyEq.trans hv hw, hvnorm.trans hqnorm⟩

theorem smooth_estimates_of_weak_integer_estimate {n r : ℕ}
    {inner outer : LocalBall n} {cρ Cρ κ Λ M C : ℝ}
    (D : Coefficients outer cρ Cρ κ Λ) (hcρ : 0 < cρ)
    (hsub : inner.carrier ⊆ outer.carrier)
    (hweak : Raw.WeakIntegerEstimate inner outer D r M C) :
    Raw.SmoothSourceIntegerEstimate inner outer D r M C ∧
    Raw.SmoothIntegerEstimate inner outer D r M C := by
  have hsource : Raw.SmoothSourceIntegerEstimate inner outer D r M C := by
    intro z hz u h U hU hclosed hh hL2 heq
    have hL2all (α : MultiIndex n r) :=
      coordinateDerivative_memLp_of_closedBall outer hU hclosed hh α
    obtain ⟨g, hg⟩ := smooth_has_integerSobolev_data outer h
      (hh.mono (Metric.ball_subset_closedBall.trans hclosed)) hL2all
    have hgclass : RepresentsClassicalDerivatives g h := by
      intro α
      rw [hg α]
      exact (hL2all α).coeFn_toLp
    have hvalue : value g = hL2.toLp h := by
      apply Lp.ext
      have hgvalue : ∀ᵐ x ∂volume.restrict outer.carrier, value g x = h x := by
        simpa only [value, coordinateDerivative_zeroIndex] using hgclass (zeroIndex n r)
      exact Filter.EventuallyEq.trans hgvalue hL2.coeFn_toLp.symm
    obtain ⟨v, hv, hvnorm⟩ := hweak z hz u g (by simpa only [hvalue] using heq)
    refine ⟨v, hv, ?_⟩
    simpa only [smooth_norm outer h g hgclass] using hvnorm
  refine ⟨hsource, ?_⟩
  intro z hz u h U hU hclosed hu hh heq
  have hL2 := coordinateDerivative_memLp_of_closedBall outer hU hclosed hh (zeroIndex n 0)
  simp only [coordinateDerivative_zeroIndex] at hL2
  obtain ⟨w, hw, hweq, hwnorm⟩ := smooth_solution_to_weak outer hcρ D z u
    (hL2.toLp h) U hU hclosed hu (by
      filter_upwards [heq, hL2.coeFn_toLp] with x hx hy
      exact hx.trans hy.symm)
  obtain ⟨v, hv, hvnorm⟩ := hsource z hz w h U hU hclosed hh hL2 hweq
  have hwvalue : ∀ᵐ x ∂volume.restrict outer.carrier, value w x = u x := by
    simpa only [value, coordinateDerivative_zeroIndex] using hw (zeroIndex n 1)
  have hvrep : Represents v u := Filter.EventuallyEq.trans hv
    (Filter.Eventually.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)) hwvalue)
  refine ⟨v, represents_classical u
    (hu.mono (hsub.trans (Metric.ball_subset_closedBall.trans hclosed)))
    (fun α => (coordinateDerivative_memLp_of_closedBall outer hU hclosed hu α).mono_measure
      (Measure.restrict_mono hsub le_rfl)) v hvrep, ?_⟩
  simpa only [hwnorm] using hvnorm

end DedekindZetaZeroFree.KPContLocalRegularity.SobolevIteration

end

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.EllipticRegularity.IntegerSobolevEstimates
section






noncomputable section

namespace DedekindZetaZeroFree.KPContLocalRegularity

open MeasureTheory
open KPContLocalNorm KPContLocalEnergy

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

private theorem coordDerivList_contDiffOn {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    (l : List (Fin n)) {f : Space n → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coordinateDerivativeList l f) U := by
  induction l with
  | nil => exact hf
  | cons i is ih =>
    exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

theorem boundedCoefficientDerivatives_of_smoothNearClosedBall
    {n : ℕ} {outer : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : Coefficients outer cρ Cρ κ Λ) (hD : SmoothNearClosedBall D) (k : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ BoundedCoefficientDerivatives D k L := by
  classical
  obtain ⟨U, hU, hsub, hρ, hA⟩ := hD
  have hρC : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (D.density y : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hρ
  have hAprod : ∀ i j : Fin n,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ((D.density y * D.matrix y i j : ℝ) : ℂ)) U := by
    intro i j
    convert Complex.ofRealCLM.contDiff.comp_contDiffOn (hρ.mul (hA i j)) using 1
    ext y
    simp
  have hK : IsCompact (Metric.closedBall outer.center outer.radius) :=
    isCompact_closedBall _ _
  have hbound : ∀ (f : Space n → ℂ), ContDiffOn ℝ (⊤ : ℕ∞) f U →
      ∃ C : ℝ, ∀ x ∈ Metric.closedBall outer.center outer.radius, ‖f x‖ ≤ C := by
    intro f hf
    exact hK.exists_bound_of_continuousOn (hf.continuousOn.mono hsub)
  have hbd : ∀ α : MultiIndex n k, ∃ B : ℝ, 0 ≤ B ∧
      (∀ x ∈ Metric.closedBall outer.center outer.radius,
        ‖coordinateDerivative α (fun y => (D.density y : ℂ)) x‖ ≤ B) ∧
      (∀ q : Fin n × Fin n, ∀ x ∈ Metric.closedBall outer.center outer.radius,
        ‖coordinateDerivative α
          (fun y => ((D.density y * D.matrix y q.1 q.2 : ℝ) : ℂ)) x‖ ≤ B) := by
    intro α
    have hα : ContDiffOn ℝ (⊤ : ℕ∞) (coordinateDerivative α (fun y => (D.density y : ℂ))) U :=
      coordDerivList_contDiffOn hU α.directions hρC
    obtain ⟨B0, hB0⟩ := hbound _ hα
    have hq : ∀ q : Fin n × Fin n, ∃ C : ℝ,
        ∀ x ∈ Metric.closedBall outer.center outer.radius,
          ‖coordinateDerivative α
            (fun y => ((D.density y * D.matrix y q.1 q.2 : ℝ) : ℂ)) x‖ ≤ C := by
      intro q
      exact hbound _ (coordDerivList_contDiffOn hU α.directions (hAprod q.1 q.2))
    choose C hC using hq
    refine ⟨max B0 0 + ∑ q : Fin n × Fin n, max (C q) 0, ?_, ?_, ?_⟩
    · have h1 : (0 : ℝ) ≤ max B0 0 := le_max_right _ _
      have h2 : (0 : ℝ) ≤ ∑ q : Fin n × Fin n, max (C q) 0 :=
        Finset.sum_nonneg (fun q _ => le_max_right _ _)
      linarith
    · intro x hx
      calc ‖coordinateDerivative α (fun y => (D.density y : ℂ)) x‖ ≤ B0 := hB0 x hx
        _ ≤ max B0 0 := le_max_left _ _
        _ ≤ max B0 0 + ∑ q : Fin n × Fin n, max (C q) 0 :=
            le_add_of_nonneg_right (Finset.sum_nonneg (fun q _ => le_max_right _ _))
    · intro q x hx
      calc ‖coordinateDerivative α
            (fun y => ((D.density y * D.matrix y q.1 q.2 : ℝ) : ℂ)) x‖ ≤ C q := hC q x hx
        _ ≤ max (C q) 0 := le_max_left _ _
        _ ≤ ∑ q : Fin n × Fin n, max (C q) 0 :=
            Finset.single_le_sum (fun q _ => le_max_right _ _) (Finset.mem_univ q)
        _ ≤ max B0 0 + ∑ q : Fin n × Fin n, max (C q) 0 :=
            le_add_of_nonneg_left (le_max_right _ _)
  choose B hB0 hBd hBp using hbd
  refine ⟨∑ α : MultiIndex n k, B α, Finset.sum_nonneg (fun α _ => hB0 α), ?_⟩
  intro α x hx
  have hx' : x ∈ Metric.closedBall outer.center outer.radius :=
    Metric.ball_subset_closedBall hx
  refine ⟨?_, ?_⟩
  · calc ‖coordinateDerivative α (fun y => (D.density y : ℂ)) x‖ ≤ B α := hBd α x hx'
      _ ≤ ∑ α : MultiIndex n k, B α :=
          Finset.single_le_sum (fun α _ => hB0 α) (Finset.mem_univ α)
  · intro i j
    calc ‖coordinateDerivative α
          (fun y => ((D.density y * D.matrix y i j : ℝ) : ℂ)) x‖ ≤ B α := hBp α (i, j) x hx'
      _ ≤ ∑ α : MultiIndex n k, B α :=
          Finset.single_le_sum (fun α _ => hB0 α) (Finset.mem_univ α)

end DedekindZetaZeroFree.KPContLocalRegularity

namespace DedekindZetaZeroFree

open KPContLocalNorm KPContLocalEnergy KPContLocalRegularity

theorem kp_cont_local_regularity_iterate (n r : ℕ) (hn : 0 < n)
    (a R cρ Cρ κ Λ L M : ℝ) (ha : 0 < a) (haR : a < R)
    (hcρ : 0 < cρ) (hκ : 0 < κ) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ inner outer : LocalBall n,
      inner.center = outer.center → inner.radius = a → outer.radius = R →
      ∀ D : Coefficients outer cρ Cρ κ Λ,
        SmoothNearClosedBall D → BoundedCoefficientDerivatives D (r + 1) L →
        WeakIntegerEstimate inner outer D r M C ∧
        SmoothSourceIntegerEstimate inner outer D r M C ∧
        SmoothIntegerEstimate inner outer D r M C := by
  obtain ⟨C, hC, hweak⟩ :=
    KPContLocalRegularity.SobolevIteration.quantitative_weak_integer_gain n r hn
      a R cρ Cρ κ Λ L M ha haR hcρ hκ hL hM
  refine ⟨C, hC, ?_⟩
  intro inner outer hcenter hir hor D hD hbd

  let Dr : KPContLocalEnergy.SobolevEnergyEstimates.Raw.Coefficients outer cρ Cρ κ Λ :=
    { density := D.density
      matrix := D.matrix
      density_smooth := D.density_smooth
      matrix_smooth := D.matrix_smooth
      density_bounds := D.density_bounds
      symmetric := D.symmetric
      ellipticity := D.ellipticity
      upper_bound := D.upper_bound }
  have hsub : inner.carrier ⊆ outer.carrier := by
    rw [LocalBall.carrier, LocalBall.carrier, hcenter, hir, hor]
    exact Metric.ball_subset_ball haR.le
  have hw : KPContLocalRegularity.SobolevIteration.Raw.WeakIntegerEstimate
      inner outer Dr r M C :=
    hweak inner outer hcenter hir hor Dr hD hbd
  have hs := KPContLocalRegularity.SobolevIteration.smooth_estimates_of_weak_integer_estimate
    Dr hcρ hsub hw
  exact ⟨hw, hs⟩

theorem kp_cont_local_regularity_iterate_fixed_coefficients (n : ℕ)
    (inner outer : LocalBall n) (hcenter : inner.center = outer.center)
    (hradii : inner.radius < outer.radius) (cρ Cρ κ Λ M : ℝ)
    (hcρ : 0 < cρ) (hκ : 0 < κ) (hM : 0 ≤ M)
    (D : Coefficients outer cρ Cρ κ Λ) (hD : SmoothNearClosedBall D) :
    ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧
      WeakIntegerEstimate inner outer D r M C ∧
      SmoothSourceIntegerEstimate inner outer D r M C ∧
      SmoothIntegerEstimate inner outer D r M C := by
  intro r

  obtain ⟨L, hL, hbd⟩ :=
    boundedCoefficientDerivatives_of_smoothNearClosedBall D hD (r + 1)
  obtain ⟨C, hC, hmain⟩ := kp_cont_local_regularity_iterate n r inner.dimension_pos
    inner.radius outer.radius cρ Cρ κ Λ L M inner.radius_pos hradii hcρ hκ hL hM
  exact ⟨C, hC, hmain inner outer hcenter rfl rfl D hD hbd⟩

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Elliptic.WeightedSmoothRepresentatives
section






noncomputable section
namespace DedekindZetaZeroFree.KPContActualLocalSolutionFamily.CoefficientRestriction
open MeasureTheory KPContLocalNorm KPContLocalEnergy

 def wsr_restrictCoefficients {n : ℕ} {A B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (hAB : A.carrier ⊆ B.carrier) (D : Coefficients B cρ Cρ κ Λ) :
    Coefficients A cρ Cρ κ Λ where
  density := D.density
  matrix := D.matrix
  density_smooth := D.density_smooth.mono hAB
  matrix_smooth i j := (D.matrix_smooth i j).mono hAB
  density_bounds x hx := D.density_bounds x (hAB hx)
  symmetric x hx := D.symmetric x (hAB hx)
  ellipticity x hx := D.ellipticity x (hAB hx)
  upper_bound x hx := D.upper_bound x (hAB hx)

private lemma wsr_restrictCoefficients_smooth {n : ℕ} {A B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (hAB : A.carrier ⊆ B.carrier) (hclosed : Metric.closedBall A.center A.radius ⊆ B.carrier)
    (D : Coefficients B cρ Cρ κ Λ) :
    KPContLocalRegularity.SmoothNearClosedBall (wsr_restrictCoefficients hAB D) := by
  exact ⟨B.carrier, Metric.isOpen_ball, hclosed, D.density_smooth, D.matrix_smooth⟩

private lemma wsr_weakEquation_restrict {n : ℕ} {A B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (hAB : A.carrier ⊆ B.carrier) (D : Coefficients B cρ Cρ κ Λ) (z : ℂ)
    (u : IntegerSobolev B 1) (h : BallL2 B) (hw : WeakEquation D z u h) :
    WeakEquation (wsr_restrictCoefficients hAB D) z (restrictSobolev hAB u)
      (restrictBallL2 hAB h) := by
  intro φ
  let ψ : TestFunction B.toOpens ℂ ⊤ :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hAB⟩
  have heq := hw ψ
  have hgrad : ∀ᵐ x ∂volume.restrict A.carrier,
      ∀ j, gradient (restrictSobolev hAB u) j x = gradient u j x := by
    apply ae_all_iff.mpr
    intro j
    exact restrictBallL2_ae hAB _
  have hv := restrictSobolev_represents hAB u
  have hh := restrictBallL2_ae hAB h
  change (∫ x in A.carrier, (D.density x : ℂ) *
      ∑ i, ∑ j, (D.matrix x i j : ℂ) * gradient (restrictSobolev hAB u) j x *
        star (coordinateDerivativeList [i] (fun y => φ y) x)) -
      z * (∫ x in A.carrier, (D.density x : ℂ) * value (restrictSobolev hAB u) x *
        star (φ x)) =
        ∫ x in A.carrier, (D.density x : ℂ) * restrictBallL2 hAB h x * star (φ x)
  have hi : (∫ x in A.carrier, (D.density x : ℂ) *
      ∑ i, ∑ j, (D.matrix x i j : ℂ) * gradient (restrictSobolev hAB u) j x *
        star (coordinateDerivativeList [i] (fun y => φ y) x)) =
      ∫ x in B.carrier, (D.density x : ℂ) *
      ∑ i, ∑ j, (D.matrix x i j : ℂ) * gradient u j x *
        star (coordinateDerivativeList [i] (fun y => φ y) x) := by
    trans ∫ x in A.carrier, (D.density x : ℂ) *
      ∑ i, ∑ j, (D.matrix x i j : ℂ) * gradient u j x *
        star (coordinateDerivativeList [i] (fun y => φ y) x)
    · apply integral_congr_ae
      filter_upwards [hgrad] with x hx
      simp only [hx]
    · symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Metric.isOpen_ball.measurableSet hAB
      intro x hx
      have hz : ∀ i, coordinateDerivativeList [i] (fun y => φ y) x = 0 := by
        intro i
        apply image_eq_zero_of_notMem_tsupport
        intro hm
        exact hx.2 (φ.tsupport_subset (coordinateDerivativeList_tsupport_subset [i] _ hm))
      simp [hz]
  have h0 (f : BallL2 B) :
      (∫ x in A.carrier, (D.density x : ℂ) * restrictBallL2 hAB f x * star (φ x)) =
      ∫ x in B.carrier, (D.density x : ℂ) * f x * star (φ x) := by
    trans ∫ x in A.carrier, (D.density x : ℂ) * f x * star (φ x)
    · apply integral_congr_ae
      filter_upwards [restrictBallL2_ae hAB f] with x hx
      rw [hx]
    · symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Metric.isOpen_ball.measurableSet hAB
      intro x hx
      have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx.2 (φ.tsupport_subset hm))
      simp [hz]
  rw [hi, h0 h]
  change (∫ x in B.carrier, _) - z * (∫ x in A.carrier,
    (D.density x : ℂ) * restrictBallL2 hAB (value u) x * star (φ x)) = _
  rw [h0 (value u)]
  exact heq

 def wsr_liftIndex {n k l : ℕ} (h : k ≤ l) (a : MultiIndex n k) : MultiIndex n l :=
  ⟨fun i => ⟨(a.val i).val, lt_of_lt_of_le (a.val i).isLt (Nat.add_le_add_right h 1)⟩,
    le_trans a.property h⟩

 lemma wsr_liftIndex_zero {n k l : ℕ} (h : k ≤ l) :
    wsr_liftIndex (n := n) h (zeroIndex n k) = zeroIndex n l := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  rfl

 def wsr_lowerSobolev {n k l : ℕ} {B : LocalBall n} (h : k ≤ l)
    (v : IntegerSobolev B l) : IntegerSobolev B k where
  derivatives a := v.derivatives (wsr_liftIndex h a)
  weak_derivatives a := by
    have hv := v.weak_derivatives (wsr_liftIndex h a)
    change ∀ φ, _ = _ at hv ⊢
    intro φ
    have heq := hv φ
    change (∫ x in B.carrier, v.derivatives (wsr_liftIndex h (zeroIndex n k)) x *
      coordinateDerivative a (fun y => φ y) x) = _
    rw [wsr_liftIndex_zero]
    exact heq

private lemma wsr_lowerSobolev_value {n k l : ℕ} {B : LocalBall n} (h : k ≤ l)
    (v : IntegerSobolev B l) : value (wsr_lowerSobolev h v) = value v := by
  change v.derivatives (wsr_liftIndex h (zeroIndex n k)) = _
  rw [wsr_liftIndex_zero]
  rfl

private lemma wsr_larger_ball {n : ℕ} (A B : LocalBall n)
    (hAB : Metric.closedBall A.center A.radius ⊆ B.carrier) :
    ∃ C : LocalBall n, C.center = A.center ∧ A.radius < C.radius ∧
      Metric.closedBall C.center C.radius ⊆ B.carrier := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall A.center A.radius).exists_cthickening_subset_open
    Metric.isOpen_ball hAB
  rw [cthickening_closedBall hδ.le A.radius_pos.le] at hsub
  exact ⟨⟨A.dimension_pos, A.center, δ + A.radius, add_pos hδ A.radius_pos⟩,
    rfl, by dsimp; linarith, hsub⟩

private lemma wsr_smooth_forcing_memLp {n : ℕ} (B C : LocalBall n)
    (hCB : Metric.closedBall C.center C.radius ⊆ B.carrier)
    (f : Space n → ℂ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f B.carrier) :
    MemLp f 2 (volume.restrict C.carrier) := by
  have hsub : C.carrier ⊆ Metric.closedBall C.center C.radius := Metric.ball_subset_closedBall
  have hcont : ContinuousOn f (Metric.closedBall C.center C.radius) :=
    hf.continuousOn.mono hCB
  obtain ⟨b, hb⟩ := (isCompact_closedBall C.center C.radius).exists_bound_of_continuousOn hcont
  haveI : IsFiniteMeasure (volume.restrict C.carrier) :=
    isFiniteMeasure_restrict.mpr (by
      exact (lt_of_le_of_lt (measure_mono hsub)
        ((isCompact_closedBall C.center C.radius).measure_lt_top (μ := volume))).ne)
  exact MemLp.of_bound ((hcont.mono hsub).aestronglyMeasurable Metric.isOpen_ball.measurableSet)
    b ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono (fun x hx => hb x (hsub hx)))

private lemma wsr_forcing_toLp_eq {n : ℕ} {B C : LocalBall n}
    (hCB : C.carrier ⊆ B.carrier) (h : BallL2 B)
    (f : Space n → ℂ) (hf : f =ᵐ[volume.restrict B.carrier] (fun x => h x))
    (hL2 : MemLp f 2 (volume.restrict C.carrier)) :
    hL2.toLp f = restrictBallL2 hCB h := by
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp hL2, ae_restrict_of_ae_restrict_of_subset hCB hf,
    restrictBallL2_ae hCB h] with x hfx hxh hr
  exact hfx.trans (hxh.trans hr.symm)

private lemma wsr_local_all_sobolev {n : ℕ} (A : LocalBall n) {cρ Cρ κ Λ : ℝ}
    (D : Coefficients A cρ Cρ κ Λ) (hcρ : 0 < cρ) (hκ : 0 < κ) (z : ℂ)
    (u : IntegerSobolev A 1) (g : BallL2 A)
    (hw : WeakEquation D z u g)
    (h : Space n → ℂ) (hh : ContDiffOn ℝ (⊤ : ℕ∞) h A.carrier)
    (hgh : h =ᵐ[volume.restrict A.carrier] (fun x => g x)) :
    KPContLocalCubeEmbedding.LocallyAllIntegerSobolev A.carrier (fun x => value u x) := by
  intro A' hA' k
  obtain ⟨C, hcen, hr, hC⟩ := wsr_larger_ball A' A hA'
  have hCA' : A'.center = C.center := hcen.symm
  have hsub : C.carrier ⊆ A.carrier := Metric.ball_subset_closedBall.trans hC
  let DC : Coefficients C cρ Cρ κ Λ := wsr_restrictCoefficients hsub D
  have hDC : KPContLocalRegularity.SmoothNearClosedBall DC :=
    wsr_restrictCoefficients_smooth hsub hC D
  let uC : IntegerSobolev C 1 := restrictSobolev hsub u
  have hfL2 : MemLp h 2 (volume.restrict C.carrier) :=
    wsr_smooth_forcing_memLp A C hC h hh
  have heq : WeakEquation DC z uC (hfL2.toLp h) := by
    rw [wsr_forcing_toLp_eq hsub g h hgh hfL2]
    exact wsr_weakEquation_restrict hsub D z u g hw
  obtain ⟨K, hK, _, he, _⟩ := kp_cont_local_regularity_iterate_fixed_coefficients n A' C
    hCA' hr cρ Cρ κ Λ ‖z‖ hcρ hκ (norm_nonneg _) DC hDC k
  obtain ⟨w, hwu, _⟩ := he z le_rfl uC h A.carrier Metric.isOpen_ball hC
    (hh.of_le (by simp)) hfL2 heq
  let v' : IntegerSobolev A' k := wsr_lowerSobolev (Nat.le_add_right k 2) w
  refine ⟨v', ?_⟩
  have heqw : (fun x => w.derivatives (zeroIndex n (k + 2)) x)
      =ᵐ[volume.restrict A'.carrier] (fun x => value uC x) := hwu
  have hA'C : A'.carrier ⊆ C.carrier := by
    rw [LocalBall.carrier, LocalBall.carrier, hCA']
    exact Metric.ball_subset_ball hr.le
  have hval : (fun x => value uC x) =ᵐ[volume.restrict A'.carrier] (fun x => value u x) :=
    ae_restrict_of_ae_restrict_of_subset hA'C (restrictSobolev_represents hsub u)
  change (fun x => value u x) =ᵐ[volume.restrict A'.carrier] (fun x => value v' x)
  dsimp [v']
  rw [wsr_lowerSobolev_value]
  exact (heqw.trans hval).symm

theorem weighted_smooth_representative {n : ℕ} (A : LocalBall n)
    {cρ Cρ κ Λ : ℝ} (D : Coefficients A cρ Cρ κ Λ)
    (hcρ : 0 < cρ) (hκ : 0 < κ)
    (hD : KPContLocalRegularity.SmoothNearClosedBall D)
    (z : ℂ) (v : IntegerSobolev A 1) (g : BallL2 A)
    (h : Space n → ℂ) (hh : ContDiffOn ℝ (⊤ : ℕ∞) h A.carrier)
    (hg : h =ᵐ[volume.restrict A.carrier] (fun p => g p))
    (heq : WeakEquation D z v g) :
    ∃ f : Space n → ℂ,
      ContDiffOn ℝ (⊤ : ℕ∞) f A.carrier ∧
        (f =ᵐ[volume.restrict A.carrier] (fun p => value v p)) := by
  obtain ⟨f, hf, hfu, _⟩ :=
    KPContLocalCubeEmbedding.locally_all_orders_smooth_representative A.dimension_pos
      A.carrier Metric.isOpen_ball (fun x => value v x)
      (wsr_local_all_sobolev A D hcρ hκ z v g heq h hh hg)
  exact ⟨f, hf, hfu⟩

end DedekindZetaZeroFree.KPContActualLocalSolutionFamily.CoefficientRestriction

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.Orbifolds.EllipticRegularity.EquivariantLineCharts
section







noncomputable section
namespace DedekindZetaZeroFree.KPContLocalOrbifold

open MeasureTheory
open KPContLocalNorm KPContLocalEnergy KPContLocalRegularity

structure LineChart (n : ℕ) where
  stabilizer : Type
  group : Group stabilizer
  finite : Fintype stabilizer
  action : stabilizer →* (Space n ≃ₗᵢ[ℝ] Space n)
  lineAction : stabilizer →* ℂˣ
  unitary : ∀ g, ‖(lineAction g : ℂ)‖ = 1
  inner : LocalBall n
  outer : LocalBall n
  concentric : inner.center = outer.center
  radii_lt : inner.radius < outer.radius
  fixes_center : ∀ g, action g outer.center = outer.center
  densityLower : ℝ
  densityUpper : ℝ
  ellipticityLower : ℝ
  ellipticityUpper : ℝ
  densityLower_pos : 0 < densityLower
  ellipticityLower_pos : 0 < ellipticityLower
  coefficients : Coefficients outer densityLower densityUpper
    ellipticityLower ellipticityUpper
  smooth_coefficients : SmoothNearClosedBall coefficients
  density_invariant : ∀ g, ∀ x ∈ outer.carrier,
    coefficients.density (action g x) = coefficients.density x
  cutoff : Space n → ℝ
  cutoff_smooth : ContDiff ℝ (⊤ : ℕ∞) cutoff
  cutoff_compact : HasCompactSupport cutoff
  cutoff_support : tsupport cutoff ⊆ outer.carrier
  cutoff_one : ∀ x ∈ Metric.closedBall inner.center inner.radius, cutoff x = 1
  cutoff_invariant : ∀ g, ∀ x, cutoff (action g x) = cutoff x

attribute [instance] LineChart.group LineChart.finite

def Equivariant {n : ℕ} (D : LineChart n) (U : Set (Space n))
    (f : Space n → ℂ) : Prop :=
  ∀ g : D.stabilizer, ∀ x ∈ U,
    f (D.action g x) = (D.lineAction g : ℂ) * f x

def AEEquivariant {n : ℕ} (D : LineChart n) (B : LocalBall n)
    (f : Space n → ℂ) : Prop :=
  ∀ g : D.stabilizer, ∀ᵐ x ∂volume.restrict B.carrier,
    f (D.action g x) = (D.lineAction g : ℂ) * f x

def chartL2Norm {n : ℕ} (D : LineChart n) (B : LocalBall n)
    (f : Space n → ℂ) : ℝ :=
  Real.sqrt ((Fintype.card D.stabilizer : ℝ)⁻¹ *
    ∫ x in B.carrier, D.coefficients.density x * ‖f x‖ ^ 2)

 def chartRep_restrictCoefficients {n : ℕ} {A B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (hAB : A.carrier ⊆ B.carrier) (D : Coefficients B cρ Cρ κ Λ) :
    Coefficients A cρ Cρ κ Λ where
  density := D.density
  matrix := D.matrix
  density_smooth := D.density_smooth.mono hAB
  matrix_smooth i j := (D.matrix_smooth i j).mono hAB
  density_bounds x hx := D.density_bounds x (hAB hx)
  symmetric x hx := D.symmetric x (hAB hx)
  ellipticity x hx := D.ellipticity x (hAB hx)
  upper_bound x hx := D.upper_bound x (hAB hx)

 def chartRep_liftIndex {n k l : ℕ} (h : k ≤ l) (a : MultiIndex n k) : MultiIndex n l :=
  ⟨fun i => ⟨(a.val i).val, lt_of_lt_of_le (a.val i).isLt (Nat.add_le_add_right h 1)⟩,
    le_trans a.property h⟩
 lemma chartRep_liftIndex_zero {n k l : ℕ} (h : k ≤ l) :
    chartRep_liftIndex (n := n) h (zeroIndex n k) = zeroIndex n l := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  rfl
 def chartRep_lowerSobolev {n k l : ℕ} {B : LocalBall n} (h : k ≤ l)
    (v : IntegerSobolev B l) : IntegerSobolev B k where
  derivatives a := v.derivatives (chartRep_liftIndex h a)
  weak_derivatives a := by
    have hv := v.weak_derivatives (chartRep_liftIndex h a)
    change ∀ φ, _ = _ at hv ⊢
    intro φ
    have heq := hv φ
    change (∫ x in B.carrier, v.derivatives (chartRep_liftIndex h (zeroIndex n k)) x *
      coordinateDerivative a (fun y => φ y) x) = _
    rw [chartRep_liftIndex_zero]
    exact heq

end DedekindZetaZeroFree.KPContLocalOrbifold

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.RightDifferentialWords.CoordinateJetEstimates
section







noncomputable section
namespace DedekindZetaZeroFree.KPContRightJets

open KPContLocalNorm KPContLocalOrbifold

def scalarLift {n m : ℕ} (π : Space m → Space n) (frame : Space m → ℂ)
    (u : Space n → ℂ) : Space m → ℂ :=
  fun g => frame g * u (π g)

def rightWord {m b : ℕ} (fields : Fin b → Space m → Space m) :
    List (Fin b) → (Space m → ℂ) → Space m → ℂ
  | [], f => f
  | i :: w, f => fun g => fderiv ℝ (rightWord fields w f) g (fields i g)

def rightCombination {m b : ℕ} (fields : Fin b → Space m → Space m)
    (terms : List (ℂ × List (Fin b))) (f : Space m → ℂ) : Space m → ℂ :=
  fun g => (terms.map (fun t => t.1 * rightWord fields t.2 f g)).sum

def combinationOrder {b : ℕ} (terms : List (ℂ × List (Fin b))) : ℕ :=
  (terms.map (fun t => t.2.length)).foldr max 0

 lemma rightWord_smooth {m b : ℕ} (T : LocalBall m)
    (fields : Fin b → Space m → Space m)
    (hfields : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fields i) T.carrier)
    (w : List (Fin b)) (f : Space m → ℂ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f T.carrier) :
    ContDiffOn ℝ (⊤ : ℕ∞) (rightWord fields w f) T.carrier := by
  induction w with
  | nil => exact hf
  | cons i w ih =>
    exact (ih.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply (hfields i)

section LocalChart

variable {n m b : ℕ} (T : LocalBall m) (L : LineChart n)
    (π : Space m → Space n) (frame : Space m → ℂ)
    (fields : Fin b → Space m → Space m)
    (hπ : ContDiffOn ℝ (⊤ : ℕ∞) π T.carrier)
    (hframe : ContDiffOn ℝ (⊤ : ℕ∞) frame T.carrier)
    (hfields : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fields i) T.carrier)
    (himage : π '' T.carrier ⊆ L.outer.carrier)

include hπ hframe hfields himage

end LocalChart
end DedekindZetaZeroFree.KPContRightJets

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Sobolev.EquivariantSections.WeightedH1Approximation
section








noncomputable section

namespace DedekindZetaZeroFree

open MeasureTheory TopologicalSpace KPCompactInteriorH1 Filter
open scoped ContDiff ENNReal Topology

namespace KPCompactInteriorH1

private lemma enorm_eq (r : ℕ) (v : V r) : ‖v‖ₑ = ENNReal.ofReal ‖v‖ :=
  (ofReal_norm v).symm

private lemma eLpNorm_two_eq_ofReal_l2Norm {n r : ℕ} (μ : Measure (E n))
    (f : E n → V r) (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (l2Norm μ f hf) := by
  have hint : Integrable (fun x => ‖f x‖ ^ (2 : ℕ)) μ :=
    hf.integrable_norm_pow (by norm_num)
  have hnn : 0 ≤ᵐ[μ] fun x => ‖f x‖ ^ (2 : ℕ) :=
    Filter.Eventually.of_forall fun x => by positivity
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  have hto : ENNReal.toReal (2 : ℝ≥0∞) = 2 := by norm_num
  rw [hto]
  have hcongr : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ)
      = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ (2 : ℕ)) ∂μ := by
    apply lintegral_congr
    intro x
    rw [enorm_eq]
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint hnn]
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0:ℝ) ≤ 1/2)]
  rw [l2Norm, Real.sqrt_eq_rpow]

private lemma l2Norm_eq_toReal {n r : ℕ} (μ : Measure (E n)) (f : E n → V r)
    (hf : MemLp f 2 μ) : l2Norm μ f hf = (eLpNorm f 2 μ).toReal := by
  rw [eLpNorm_two_eq_ofReal_l2Norm μ f hf]
  unfold l2Norm
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

private lemma l2Norm_nonneg {n r : ℕ} (μ : Measure (E n)) (f : E n → V r)
    (hf : MemLp f 2 μ) : 0 ≤ l2Norm μ f hf := Real.sqrt_nonneg _

private lemma tendsto_l2Norm_of_tendsto_eLpNorm {n r : ℕ} (μ : Measure (E n))
    (fm : ℕ → E n → V r) (f : E n → V r)
    (herr : ∀ m, MemLp (fm m - f) 2 μ)
    (h : Tendsto (fun m => eLpNorm (fm m - f) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun m => l2Norm μ (fm m - f) (herr m)) atTop (𝓝 0) := by
  have heq : (fun m => l2Norm μ (fm m - f) (herr m))
      = fun m => (eLpNorm (fm m - f) 2 μ).toReal :=
    funext fun m => l2Norm_eq_toReal μ (fm m - f) (herr m)
  rw [heq]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

private lemma tendsto_eLpNorm_of_tendsto_l2Norm {n r : ℕ} (μ : Measure (E n))
    (fm : ℕ → E n → V r) (herr : ∀ m, MemLp (fm m) 2 μ)
    (h : Tendsto (fun m => l2Norm μ (fm m) (herr m)) atTop (𝓝 0)) :
    Tendsto (fun m => eLpNorm (fm m) 2 μ) atTop (𝓝 0) := by
  have heq : (fun m => eLpNorm (fm m) 2 μ)
      = fun m => ENNReal.ofReal (l2Norm μ (fm m) (herr m)) :=
    funext fun m => eLpNorm_two_eq_ofReal_l2Norm μ (fm m) (herr m)
  rw [heq, show (0 : ℝ≥0∞) = ENNReal.ofReal 0 by simp]
  exact ENNReal.tendsto_ofReal h

private lemma l2Norm_congr_ae {n r : ℕ} (μ : Measure (E n)) {f g : E n → V r}
    (hfg : f =ᵐ[μ] g) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    l2Norm μ f hf = l2Norm μ g hg := by
  unfold l2Norm
  congr 1
  exact integral_congr_ae (hfg.mono fun x hx => by simp only [hx])

private lemma l2Norm_deriv_le_H0 {n r : ℕ} (f : E n → V r) (g : Fin n → E n → V r)
    (h : FiniteH0 Set.univ f g) (j : Fin n) :
    l2Norm (volume.restrict Set.univ) (g j) (h.2 j) ≤ H0 Set.univ f g h := by
  have h2 : l2Norm (volume.restrict Set.univ) (g j) (h.2 j)
      ≤ Real.sqrt (∑ i, (l2Norm (volume.restrict Set.univ) (g i) (h.2 i)) ^ 2) :=
    Real.le_sqrt_of_sq_le (Finset.single_le_sum
      (fun i _ => sq_nonneg (l2Norm (volume.restrict Set.univ) (g i) (h.2 i)))
      (Finset.mem_univ j))
  have h3 : l2Norm (volume.restrict Set.univ) (g j) (h.2 j)
      ≤ l2Norm (volume.restrict Set.univ) f h.1
        + Real.sqrt (∑ i, (l2Norm (volume.restrict Set.univ) (g i) (h.2 i)) ^ 2) :=
    h2.trans (le_add_of_nonneg_left (l2Norm_nonneg (volume.restrict Set.univ) f h.1))
  exact h3

private lemma memLp_restrict_univ {n r : ℕ} {f : E n → V r}
    (h : MemLp f 2 (volume.restrict Set.univ)) : MemLp f 2 volume :=
  (Measure.restrict_univ (μ := (volume : Measure (E n)))) ▸ h

private lemma cauchySeq_Lp_of_tendsto_l2Norm {n r : ℕ} (fm : ℕ → E n → V r)
    (hfm : ∀ m, MemLp (fm m) 2 (volume : Measure (E n)))
    (h : Tendsto (fun p : ℕ × ℕ => l2Norm volume (fm p.1 - fm p.2)
        ((hfm p.1).sub (hfm p.2))) atTop (𝓝 0)) :
    CauchySeq (fun m => (hfm m).toLp (fm m)) := by
  rw [MeasureTheory.Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm]
  have hfun : (fun p : ℕ × ℕ => eLpNorm (⇑((hfm p.1).toLp (fm p.1)) -
        ⇑((hfm p.2).toLp (fm p.2))) 2 (volume : Measure (E n)))
      = fun p : ℕ × ℕ => ENNReal.ofReal (l2Norm volume (fm p.1 - fm p.2)
          ((hfm p.1).sub (hfm p.2))) := by
    funext p
    rw [eLpNorm_congr_ae ((hfm p.1).coeFn_toLp.sub (hfm p.2).coeFn_toLp)]
    exact eLpNorm_two_eq_ofReal_l2Norm volume _ _
  rw [hfun, show (0 : ℝ≥0∞) = ENNReal.ofReal 0 by simp]
  exact ENNReal.tendsto_ofReal h

end KPCompactInteriorH1

open KPCompactInteriorH1

theorem kp_cont_compact_interior_equivariant_h1_approximation
    (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (Γ : Type*) [Group Γ] [Fintype Γ] (D : KPChartL2.Data n r Γ)
    (Q : InverseMetric (chartOpens D))
    (A : Connection (r := r) (chartOpens D))
    (hQ : Q.IsInvariant D) (hAunitary : A.IsUnitary)
    (hAcompatible : A.IsCompatible D)
    (K : Set (E n)) (hKcompact : IsCompact K)
    (hKinvariant : ∀ γ x, x ∈ K → D.act γ x ∈ K)
    (O : Opens (E n)) (hKO : K ⊆ (O : Set (E n)))
    (hOcompact : IsCompact (closure (O : Set (E n))))
    (hOchart : closure (O : Set (E n)) ⊆ D.chart)
    (hOinvariant : ∀ γ x, x ∈ (O : Set (E n)) →
      D.act γ x ∈ (O : Set (E n)))
    (f : E n → V r) (g : Fin n → E n → V r)
    (hweak : WeakFirst (chartOpens D) f g)
    (hzero : ∀ᵐ x ∂(volume.restrict D.chart), x ∉ K → f x = 0)
    (hequivariant : ∀ γ : Γ,
      ∀ᵐ x ∂(KPChartL2.weightedMeasure n D.chart D.weight),
        f (D.act γ x) = D.cocycle γ x (f x))
    (hfinite : FiniteHw D.chart D.weight Q A f g)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (h : E n → V r)
      (herror : FiniteHw D.chart D.weight Q A
        (fun x => f x - h x)
        (fun j x => g j x - fderiv ℝ h x (coordinateDirection j))),
      ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧
      tsupport h ⊆ (O : Set (E n)) ∧
      (∀ γ x, x ∈ D.chart → h (D.act γ x) = D.cocycle γ x (h x)) ∧
      Hw D.chart D.weight Q A (fun x => f x - h x)
        (fun j x => g j x - fderiv ℝ h x (coordinateDirection j)) herror < ε := by
  classical
  let Ω : Opens (E n) := chartOpens D
  have hKΩ : K ⊆ (Ω : Set (E n)) := fun x hx => hOchart (subset_closure (hKO hx))
  have hOΩ : (O : Set (E n)) ⊆ (Ω : Set (E n)) := fun x hx => hOchart (subset_closure hx)
  have hzero' : ∀ᵐ x ∂volume.restrict (Ω : Set (E n)),
      x ∈ (Ω : Set (E n)) \ K → f x = 0 :=
    hzero.mono (fun x hx hxK => hx hxK.2)
  obtain ⟨hFmemLp, hGmemLp, hFint, hGint, hFzero, hGzero, hFts, hGts, hFeq, hGeq⟩ :=
    compactZeroExtension_properties hKcompact hKΩ hweak hzero'
  have hFweak : WeakFirst (⊤ : Opens (E n)) (compactZeroExtension K f)
      (fun j => compactZeroExtension K (g j)) :=
    compactZeroExtension_weakFirst hKcompact hKΩ hweak hzero'
  obtain ⟨u, hu_smooth, hu_comp, hu_supp, hFmemLp2, hGmemLp2, hu_memLp, hud_memLp,
      herr_u, hderr_u, hFu_tend, hGd_tend⟩ :=
    exists_nonequivariant_h1_sequence (n := n) (r := r) (by omega) (by omega)
      (Ω := Ω) (O := O) hKcompact hKO hOΩ hweak hzero'
  set C : Set (E n) := closure (O : Set (E n)) with hCdef
  obtain ⟨c_w, C_w, κ, Λ, M, hcw, hCw, hκ, hΛ, hM, hbounds⟩ :=
    exists_compact_metric_bounds Ω C hOcompact hOchart D.weight D.smooth_weight
      D.positive_weight Q A
  have havg := kp_cont_compact_h1_smooth_average_bound n r hn hr Γ D C hOcompact hOchart
  dsimp only at havg
  obtain ⟨B, P, hB1, hPnorm, hPid, hPrange, hPformula, hlast⟩ := havg
  let v : ℕ → E n → V r :=
    fun m => KPChartL2.average n r Γ D.chart D.act D.cocycle (u m)
  have hvm (m : ℕ) :=
    (hlast (O : Set (E n)) O.isOpen (fun x hx => hOchart (subset_closure hx))
      hOinvariant (by rw [hCdef])).1
      (u m) (hu_smooth m) (hu_comp m) (hu_supp m)
  have hv_smooth (m : ℕ) : ContDiff ℝ ∞ (v m) := (hvm m).1
  have hv_comp (m : ℕ) : HasCompactSupport (v m) := (hvm m).2.1
  have hv_supp (m : ℕ) : tsupport (v m) ⊆ (O : Set (E n)) := (hvm m).2.2.1
  have hv_equi (m : ℕ) : ∀ γ x, x ∈ D.chart →
      v m (D.act γ x) = D.cocycle γ x (v m x) := (hvm m).2.2.2.1
  have havg_sub (m m' : ℕ) :
      KPChartL2.average n r Γ D.chart D.act D.cocycle (fun x => u m x - u m' x)
        = fun x => v m x - v m' x := by
    funext x
    simp only [v, KPChartL2.average]
    by_cases hx : x ∈ D.chart
    · simp only [Set.indicator_of_mem hx]
      rw [← smul_sub, ← Finset.sum_sub_distrib]
      refine congrArg (fun z => (Fintype.card Γ : ℂ)⁻¹ • z) ?_
      exact Finset.sum_congr rfl (fun γ _ => by simp only [Pi.sub_apply, map_sub])
    · simp only [Set.indicator_of_notMem hx, Pi.sub_apply]
      simp
  have hvm_data (m : ℕ) := (hvm m).2.2.2.2
  choose h0u h0v huμ hvμ hrest using hvm_data
  have hvm_bound (m : ℕ) := (hrest m).1
  have hvm_P (m : ℕ) := (hrest m).2

  have hfd_u (m m' : ℕ) : (fun x => fderiv ℝ (fun y => u m y - u m' y) x) =
      fun x => fderiv ℝ (u m) x - fderiv ℝ (u m') x := by
    funext x
    exact fderiv_sub (((hu_smooth m).differentiable (by simp)).differentiableAt)
      (((hu_smooth m').differentiable (by simp)).differentiableAt)
  have hfd_v (m m' : ℕ) : (fun x => fderiv ℝ (fun y => v m y - v m' y) x) =
      fun x => fderiv ℝ (v m) x - fderiv ℝ (v m') x := by
    funext x
    exact fderiv_sub (((hv_smooth m).differentiable (by simp)).differentiableAt)
      (((hv_smooth m').differentiable (by simp)).differentiableAt)

  have hdiffH0 (m m' : ℕ) :
      ∃ (h0u' : FiniteH0 Set.univ (fun x => u m x - u m' x)
            (fun j x => fderiv ℝ (fun y => u m y - u m' y) x (coordinateDirection j)))
        (h0v' : FiniteH0 Set.univ
            (KPChartL2.average n r Γ D.chart D.act D.cocycle (fun x => u m x - u m' x))
            (fun j x => fderiv ℝ
              (KPChartL2.average n r Γ D.chart D.act D.cocycle (fun x => u m x - u m' x)) x
              (coordinateDirection j))),
        H0 Set.univ (KPChartL2.average n r Γ D.chart D.act D.cocycle (fun x => u m x - u m' x))
            (fun j x => fderiv ℝ
              (KPChartL2.average n r Γ D.chart D.act D.cocycle (fun x => u m x - u m' x)) x
              (coordinateDirection j)) h0v' ≤
          B * H0 Set.univ (fun x => u m x - u m' x)
            (fun j x => fderiv ℝ (fun y => u m y - u m' y) x (coordinateDirection j)) h0u' := by
    have hd := (hlast (O : Set (E n)) O.isOpen (fun x hx => hOchart (subset_closure hx))
      hOinvariant (by rw [hCdef])).1 (fun x => u m x - u m' x)
      ((hu_smooth m).sub (hu_smooth m')) ((hu_comp m).sub (hu_comp m'))
      ((tsupport_sub (u m) (u m')).trans (Set.union_subset (hu_supp m) (hu_supp m')))
    obtain ⟨h0u', h0v', _huμ, _hvμ, hb, _hP⟩ := hd.2.2.2.2
    exact ⟨h0u', h0v', hb⟩
  choose h0ud h0vd hbd using hdiffH0

  have hcongr2 (m m' : ℕ) (j : Fin n) : (fun x => fderiv ℝ
        (KPChartL2.average n r Γ D.chart D.act D.cocycle (fun x => u m x - u m' x)) x
        (coordinateDirection j)) =
      fun x => fderiv ℝ (v m) x (coordinateDirection j) - fderiv ℝ (v m') x (coordinateDirection j) := by
    funext x
    rw [havg_sub m m']
    exact congrArg (fun T => T (coordinateDirection j))
      (fderiv_sub (((hv_smooth m).differentiable (by simp)).differentiableAt)
        (((hv_smooth m').differentiable (by simp)).differentiableAt))
  have hderiv_bound (m m' : ℕ) (j : Fin n) :
      l2Norm (volume.restrict Set.univ)
        (fun x => fderiv ℝ (v m) x (coordinateDirection j)
          - fderiv ℝ (v m') x (coordinateDirection j))
        (((h0v m).2 j).sub ((h0v m').2 j)) ≤
      B * H0 Set.univ (fun x => u m x - u m' x)
        (fun j x => fderiv ℝ (fun y => u m y - u m' y) x (coordinateDirection j)) (h0ud m m') := by
    rw [l2Norm_congr_ae (volume.restrict Set.univ)
      (Filter.Eventually.of_forall (fun x => congrFun (hcongr2 m m' j).symm x))
      (((h0v m).2 j).sub ((h0v m').2 j)) ((h0vd m m').2 j)]
    exact (l2Norm_deriv_le_H0 _ _ (h0vd m m') j).trans (hbd m m')
  have hnorm (μ : Measure (E n)) (a b : E n → V r) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
      ‖ha.toLp a - hb.toLp b‖ = l2Norm μ (a - b) (ha.sub hb) := by
    rw [← ha.toLp_sub hb, Lp.norm_toLp, ← l2Norm_eq_toReal μ (a - b) (ha.sub hb)]
  have huLp_tend : Tendsto (fun m => (hu_memLp m).toLp (u m)) atTop
      (𝓝 (hFmemLp.toLp (compactZeroExtension K f))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [hnorm, l2Norm, Pi.sub_apply] using hFu_tend
  have hudLp_tend (j : Fin n) : Tendsto
      (fun m => (hud_memLp m j).toLp (fun x => fderiv ℝ (u m) x (coordinateDirection j)))
      atTop (𝓝 ((hGmemLp j).toLp (compactZeroExtension K (g j)))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [hnorm, l2Norm, Pi.sub_apply] using hGd_tend j
  have hfst : Tendsto (fun p : ℕ × ℕ => p.1) atTop atTop := by
    exact tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨(b, 0), fun p hp => hp.1⟩
  have hsnd : Tendsto (fun p : ℕ × ℕ => p.2) atTop atTop := by
    exact tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨(0, b), fun p hp => hp.2⟩
  have hu_diff_tend : Tendsto (fun p : ℕ × ℕ =>
      l2Norm volume (u p.1 - u p.2) ((hu_memLp p.1).sub (hu_memLp p.2))) atTop (𝓝 0) := by
    have ht := ((huLp_tend.comp hfst).sub (huLp_tend.comp hsnd)).norm
    simpa only [Function.comp_apply, sub_self, norm_zero, hnorm, l2Norm, Pi.sub_apply] using ht
  have hud_diff_tend (j : Fin n) : Tendsto (fun p : ℕ × ℕ =>
      l2Norm volume (fun x => fderiv ℝ (u p.1) x (coordinateDirection j) -
        fderiv ℝ (u p.2) x (coordinateDirection j))
        ((hud_memLp p.1 j).sub (hud_memLp p.2 j))) atTop (𝓝 0) := by
    have ht := (((hudLp_tend j).comp hfst).sub ((hudLp_tend j).comp hsnd)).norm
    simpa only [Function.comp_apply, sub_self, norm_zero, hnorm, l2Norm, Pi.sub_apply] using ht
  have huH0_diff_tend : Tendsto (fun p : ℕ × ℕ =>
      H0 Set.univ (fun x => u p.1 x - u p.2 x)
        (fun j x => fderiv ℝ (fun y => u p.1 y - u p.2 y) x (coordinateDirection j))
        (h0ud p.1 p.2)) atTop (𝓝 0) := by
    have hs := tendsto_finsetSum Finset.univ fun j _ => (hud_diff_tend j).pow 2
    have ht := hu_diff_tend.add (Real.continuous_sqrt.continuousAt.tendsto.comp hs)
    simp only [Finset.sum_const_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      Real.sqrt_zero, add_zero] at ht
    convert ht using 1
    funext p
    unfold H0 l2Norm
    simp only [Measure.restrict_univ]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    congr 2
    apply integral_congr_ae
    filter_upwards with x
    rw [congrFun (hfd_u p.1 p.2) x, ContinuousLinearMap.sub_apply]
  have hvd_mem (m : ℕ) (j : Fin n) : MemLp
      (fun x => fderiv ℝ (v m) x (coordinateDirection j)) 2 volume :=
    memLp_restrict_univ ((h0v m).2 j)
  have hvd_Cauchy (j : Fin n) : CauchySeq (fun m =>
      (hvd_mem m j).toLp (fun x => fderiv ℝ (v m) x (coordinateDirection j))) := by
    apply cauchySeq_Lp_of_tendsto_l2Norm
    apply squeeze_zero (fun p => l2Norm_nonneg _ _ _) (fun p => ?_)
      (by simpa using huH0_diff_tend.const_mul B)
    simpa only [l2Norm, Measure.restrict_univ, Pi.sub_apply] using hderiv_bound p.1 p.2 j
  choose q hq_limit using fun j => cauchySeq_tendsto_of_complete (hvd_Cauchy j)
  have hqder_limit (j : Fin n) : Tendsto
      (fun m => eLpNorm ((fun x => fderiv ℝ (v m) x (coordinateDirection j)) - (q j : E n → V r))
        2 volume) atTop (𝓝 0) := by
    have ht := tendsto_iff_edist_tendsto_0.mp (hq_limit j)
    convert ht using 1
    funext m
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae ((hvd_mem m j).coeFn_toLp.symm.sub (Filter.EventuallyEq.rfl))
  have hfμ := hfinite.1
  have hfclass : hfμ.toLp f ∈ KPChartL2.equivariantL2 n r Γ
      (KPChartL2.weightedMeasure n D.chart D.weight) D.act D.cocycle := by
    intro γ
    filter_upwards [hfμ.coeFn_toLp,
      (D.invariant_measure γ).quasiMeasurePreserving.ae_eq_comp hfμ.coeFn_toLp,
      hequivariant γ] with x hx hγ he
    change (hfμ.toLp f) (D.act γ x) = f (D.act γ x) at hγ
    rw [hγ, hx]
    exact he
  have hPfix : P (hfμ.toLp f) = hfμ.toLp f := by
    obtain ⟨y, hy⟩ := hPrange.symm ▸ hfclass
    rw [← hy, hPid]
  have hFμeq : compactZeroExtension K f =ᵐ[KPChartL2.weightedMeasure n D.chart D.weight] f :=
    hFeq.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  have hFμ : MemLp (compactZeroExtension K f) 2
      (KPChartL2.weightedMeasure n D.chart D.weight) := hfμ.ae_eq hFμeq.symm
  have hprojected_limit (hu_limit : Tendsto (fun m => (huμ m).toLp (u m))
      atTop (𝓝 (hfμ.toLp f))) : Tendsto
      (fun m => eLpNorm (v m - f) 2 (KPChartL2.weightedMeasure n D.chart D.weight))
      atTop (𝓝 0) := by
    have ht := tendsto_iff_edist_tendsto_0.mp ((P.continuous.tendsto _).comp hu_limit)
    rw [hPfix] at ht
    convert ht using 1
    funext m
    simp only [Function.comp_apply]
    rw [← hvm_P m, Lp.edist_toLp_toLp]
  have huerror_supp (m : ℕ) : ∀ x ∉ C, u m x - compactZeroExtension K f x = 0 := by
    intro x hx
    have hxK : x ∉ K := fun hk => hx (subset_closure (hKO hk))
    have hxu : x ∉ tsupport (u m) := fun hu => hx (subset_closure (hu_supp m hu))
    rw [image_eq_zero_of_notMem_tsupport hxu, hFzero x hxK, sub_self]
  have hverror_supp (m : ℕ) : ∀ x ∉ C, v m x - compactZeroExtension K f x = 0 := by
    intro x hx
    have hxK : x ∉ K := fun hk => hx (subset_closure (hKO hk))
    have hxv : x ∉ tsupport (v m) := fun hv => hx (subset_closure (hv_supp m hv))
    rw [image_eq_zero_of_notMem_tsupport hxv, hFzero x hxK, sub_self]
  have hENN_tend (a b : ℕ → ℝ≥0∞) (c : ℝ≥0∞) (hc : c ≠ ⊤)
      (hb : Tendsto b atTop (𝓝 0)) (hab : ∀ m, a m ≤ c * b m) :
      Tendsto a atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using ENNReal.Tendsto.const_mul hb (Or.inr hc))
    · exact fun _ => bot_le
    · exact hab
  have hv_limit : Tendsto (fun m => eLpNorm (v m - compactZeroExtension K f) 2 volume)
      atTop (𝓝 0) := by
    have huμ_limit : Tendsto (fun m => eLpNorm (u m - compactZeroExtension K f) 2
        (KPChartL2.weightedMeasure n D.chart D.weight)) atTop (𝓝 0) := by
      apply hENN_tend _ _ (ENNReal.ofReal (Real.sqrt C_w)) ENNReal.ofReal_ne_top
        (tendsto_eLpNorm_of_tendsto_l2Norm volume _ herr_u hFu_tend)
      intro m
      exact (compact_weighted_l2_upper Ω C hOcompact hOchart D.weight C_w hCw
        (fun x hx => (hbounds x hx).1.2) _
        (Filter.Eventually.of_forall (huerror_supp m)) (herr_u m)).choose_spec.1
    have huclass_limit : Tendsto (fun m => (huμ m).toLp (u m)) atTop (𝓝 (hfμ.toLp f)) := by
      apply tendsto_iff_edist_tendsto_0.mpr
      convert huμ_limit using 1
      funext m
      rw [Lp.edist_toLp_toLp]
      exact eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub hFμeq.symm)
    have hvμ_limit : Tendsto (fun m => eLpNorm (v m - compactZeroExtension K f) 2
        (KPChartL2.weightedMeasure n D.chart D.weight)) atTop (𝓝 0) := by
      convert hprojected_limit huclass_limit using 1
      funext m
      exact eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub hFμeq)
    apply hENN_tend _ _ (ENNReal.ofReal ((Real.sqrt c_w)⁻¹))
      ENNReal.ofReal_ne_top hvμ_limit
    intro m
    exact (compact_weighted_l2_lower Ω C hOcompact hOchart D.weight D.smooth_weight
      c_w hcw (fun x hx => (hbounds x hx).1.1) _
      (Filter.Eventually.of_forall (hverror_supp m)) ((hvμ m).sub hFμ)).choose_spec.1
  have hq_weak : WeakFirst (⊤ : Opens (E n)) (compactZeroExtension K f)
      (fun j => (q j : E n → V r)) := by
    apply weakFirst_of_smooth_compactSupport_l2_limit
      (⊤ : Opens (E n)) v (compactZeroExtension K f) (fun j => (q j : E n → V r))
      hv_smooth hv_comp (fun _ => Set.subset_univ _)
    · simpa only [Opens.coe_top, Measure.restrict_univ] using hFmemLp
    · intro j
      simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (q j)
    · simpa only [Opens.coe_top, Measure.restrict_univ] using hv_limit
    · intro j
      simpa only [Opens.coe_top, Measure.restrict_univ] using hqder_limit j
  have hqeq (j : Fin n) : (q j : E n → V r) =ᵐ[volume] compactZeroExtension K (g j) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      hq_weak.derivative_ae_eq hFweak j
  have hvd_limit (j : Fin n) : Tendsto
      (fun m => eLpNorm ((fun x => fderiv ℝ (v m) x (coordinateDirection j)) -
        compactZeroExtension K (g j)) 2 volume) atTop (𝓝 0) := by
    convert hqder_limit j using 1
    funext m
    exact eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub (hqeq j).symm)
  have hv_mem (m : ℕ) : MemLp (v m) 2 volume := memLp_restrict_univ (h0v m).1
  have herror0 (m : ℕ) : FiniteH0 D.chart (fun x => f x - v m x)
      (fun j x => g j x - fderiv ℝ (v m) x (coordinateDirection j)) := by
    constructor
    · exact (((hFmemLp.sub (hv_mem m)).mono_measure Measure.restrict_le_self).ae_eq
        (hFeq.sub Filter.EventuallyEq.rfl))
    · intro j
      exact ((((hGmemLp j).sub (hvd_mem m j)).mono_measure Measure.restrict_le_self).ae_eq
        ((hGeq j).sub Filter.EventuallyEq.rfl))
  have hrestrict (a : E n → V r) (ha : MemLp a 2 volume) :
      l2Norm (volume.restrict D.chart) a (ha.mono_measure Measure.restrict_le_self) ≤
        l2Norm volume a ha := by
    rw [l2Norm_eq_toReal, l2Norm_eq_toReal]
    exact ENNReal.toReal_mono ha.eLpNorm_ne_top
      (eLpNorm_mono_measure a Measure.restrict_le_self)
  have hferror_tend : Tendsto
      (fun m => l2Norm (volume.restrict D.chart) (fun x => f x - v m x) (herror0 m).1)
      atTop (𝓝 0) := by
    have ht := tendsto_l2Norm_of_tendsto_eLpNorm volume v (compactZeroExtension K f)
      (fun m => (hv_mem m).sub hFmemLp) hv_limit
    apply squeeze_zero (fun m => l2Norm_nonneg _ _ _) (fun m => ?_) ht
    change l2Norm (volume.restrict D.chart) (f - v m) _ ≤ _
    rw [l2Norm_congr_ae (volume.restrict D.chart) (hFeq.symm.sub Filter.EventuallyEq.rfl) (herror0 m).1
      ((hFmemLp.sub (hv_mem m)).mono_measure Measure.restrict_le_self)]
    calc
      _ ≤ l2Norm volume (compactZeroExtension K f - v m) (hFmemLp.sub (hv_mem m)) :=
        hrestrict _ (hFmemLp.sub (hv_mem m))
      _ = l2Norm volume (v m - compactZeroExtension K f) ((hv_mem m).sub hFmemLp) := by
        simp only [l2Norm, Pi.sub_apply, norm_sub_rev]
  have hgerror_tend (j : Fin n) : Tendsto
      (fun m => l2Norm (volume.restrict D.chart)
        (fun x => g j x - fderiv ℝ (v m) x (coordinateDirection j)) ((herror0 m).2 j))
      atTop (𝓝 0) := by
    have ht := tendsto_l2Norm_of_tendsto_eLpNorm volume
      (fun m x => fderiv ℝ (v m) x (coordinateDirection j))
      (compactZeroExtension K (g j)) (fun m => (hvd_mem m j).sub (hGmemLp j)) (hvd_limit j)
    apply squeeze_zero (fun m => l2Norm_nonneg _ _ _) (fun m => ?_) ht
    change l2Norm (volume.restrict D.chart) (g j - (fun x => fderiv ℝ (v m) x (coordinateDirection j))) _ ≤ _
    rw [l2Norm_congr_ae (volume.restrict D.chart) ((hGeq j).symm.sub Filter.EventuallyEq.rfl) ((herror0 m).2 j)
      (((hGmemLp j).sub (hvd_mem m j)).mono_measure Measure.restrict_le_self)]
    calc
      _ ≤ l2Norm volume (compactZeroExtension K (g j) -
          (fun x => fderiv ℝ (v m) x (coordinateDirection j)))
          ((hGmemLp j).sub (hvd_mem m j)) := hrestrict _ ((hGmemLp j).sub (hvd_mem m j))
      _ = l2Norm volume ((fun x => fderiv ℝ (v m) x (coordinateDirection j)) -
          compactZeroExtension K (g j)) ((hvd_mem m j).sub (hGmemLp j)) := by
        simp only [l2Norm, Pi.sub_apply, norm_sub_rev]
  have hH0error_tend : Tendsto (fun m => H0 D.chart (fun x => f x - v m x)
      (fun j x => g j x - fderiv ℝ (v m) x (coordinateDirection j)) (herror0 m))
      atTop (𝓝 0) := by
    have hs := tendsto_finsetSum Finset.univ fun j _ => (hgerror_tend j).pow 2
    have ht := hferror_tend.add (Real.continuous_sqrt.continuousAt.tendsto.comp hs)
    simpa only [H0, Function.comp_apply, zero_pow (by norm_num : (2 : ℕ) ≠ 0), Finset.sum_const_zero,
      Real.sqrt_zero, add_zero] using ht
  have hferror_supp (m : ℕ) : ∀ᵐ x ∂volume.restrict D.chart,
      x ∉ C → f x - v m x = 0 := by
    filter_upwards [hzero] with x hx hxC
    have hxK : x ∉ K := fun hk => hxC (subset_closure (hKO hk))
    have hxv : x ∉ tsupport (v m) := fun hv => hxC (subset_closure (hv_supp m hv))
    rw [hx hxK, image_eq_zero_of_notMem_tsupport hxv, sub_self]
  have hgzero := weakFirst_zero_off_compact hKcompact hKΩ hweak hzero'
  have hgerror_supp (m : ℕ) (j : Fin n) : ∀ᵐ x ∂volume.restrict D.chart,
      x ∉ C → g j x - fderiv ℝ (v m) x (coordinateDirection j) = 0 := by
    filter_upwards [hgzero j, ae_restrict_mem D.open_chart.measurableSet] with x hx hxΩ hxC
    have hxK : x ∉ K := fun hk => hxC (subset_closure (hKO hk))
    have hxder : x ∉ tsupport (fun x => fderiv ℝ (v m) x (coordinateDirection j)) := by
      intro hs
      exact hxC (subset_closure (hv_supp m ((tsupport_fderiv_apply_subset ℝ (f := v m)
        (coordinateDirection j)) hs)))
    rw [hx ⟨hxΩ, hxK⟩, image_eq_zero_of_notMem_tsupport hxder, sub_self]
  obtain ⟨c, C', hc, hC', hnormbounds⟩ := kp_cont_compact_h1_metric_bounds
    Ω C hOcompact hOchart D.weight D.smooth_weight D.positive_weight Q A
  let hwerror (m : ℕ) : FiniteHw D.chart D.weight Q A (fun x => f x - v m x)
      (fun j x => g j x - fderiv ℝ (v m) x (coordinateDirection j)) :=
    (compact_finiteH0_iff_finiteHw Ω C hOcompact hOchart D.weight D.smooth_weight
      D.positive_weight Q A _ _ (herror0 m).1.aestronglyMeasurable
      (fun j => ((herror0 m).2 j).aestronglyMeasurable)
      (hferror_supp m) (hgerror_supp m)).mp (herror0 m)
  have herr_le (m : ℕ) : Hw D.chart D.weight Q A (fun x => f x - v m x)
      (fun j x => g j x - fderiv ℝ (v m) x (coordinateDirection j)) (hwerror m) ≤
      C' * H0 D.chart (fun x => f x - v m x)
        (fun j x => g j x - fderiv ℝ (v m) x (coordinateDirection j)) (herror0 m) :=
    (hnormbounds _ _ (hferror_supp m) (hgerror_supp m) (herror0 m)).2
  have ht : Tendsto (fun m => C' * H0 D.chart (fun x => f x - v m x)
      (fun j x => g j x - fderiv ℝ (v m) x (coordinateDirection j)) (herror0 m))
      atTop (𝓝 0) := by simpa using hH0error_tend.const_mul C'
  obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨v m, hwerror m, hv_smooth m, hv_comp m, hv_supp m, hv_equi m,
    (herr_le m).trans_lt hm⟩

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.WeakSections.SupportAndMultiplication
section






noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContSectorLineL2Isometry KPContSectorSmoothFramesSupport
open KPContActualSectorSmoothTestModules KPContActualSectorTestEmbeddings
open KPContActualSectorTestDifferentialDescent
open KPContActualSectorFormWeakLocalization

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

def SupportedAE (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) : Prop :=
  ∃ s : BorelL2Sections F ζ hζ U R P H,
    sectorLineIsometry F ζ hζ U R P H u = mk F ζ hζ U R P H s ∧
    ∀ᵐ x ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P,
      x ∉ K → squaredNorm F ζ hζ U R P H s.val x = 0

def IsActualProduct (η : CompactMultiplier (U := U) (H := H))
    (u v : KPContSectorClosedLpSubspace.H F ζ hζ R U) : Prop :=
  ∃ s t : BorelL2Sections F ζ hζ U R P H,
    sectorLineIsometry F ζ hζ U R P H u = mk F ζ hζ U R P H s ∧
    sectorLineIsometry F ζ hζ U R P H v = mk F ζ hζ U R P H t ∧
    ∀ a : ActualChart (U := U) (H := H),
      (fun y : a.domain => sectionFields t.val a
        (KPContActualCotangentPieceHilbertSum.coordinates a y)) =ᵐ[a.liftedMeasure]
      (fun y => cutoffLift η.val a
        (KPContActualCotangentPieceHilbertSum.coordinates a y) *
        sectionFields s.val a (KPContActualCotangentPieceHilbertSum.coordinates a y))

end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.WeakSections.GradientSupportLocality
section







noncomputable section
open scoped Classical NumberField ENNReal NNReal
open MeasureTheory Topology
set_option maxHeartbeats 1500000
namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse
attribute [local instance 2000] KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU
open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContActualCotangentMeasurableFamilies KPContCotangentOverlapRationalBranches
open KPContCotangentActualOverlap KPContActualCotangentChartRestriction
open KPContActualSectorChartEquivariantInputs KPContSectorLineL2Isometry
open KPContLocalNorm KPContSectorSmoothFramesSupport
open KPContActualCotangentCountableShrinking KPContCotangentActualGenuineTwistIsotropy
open KPContSectorPhaseComponentCharts
open KPContActualSectorCoordinateNullEquivalence KPContActualSectorFormWeakLocalization
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
private lemma d_pos (ζ : F) (hζ : IsPrimitiveRoot ζ 12) : 0 < d F := by
  have h := KPArch.complex_places_of_primitive_twelfth_root F ζ hζ
  rw [show d F = Module.finrank ℚ F / 2 from rfl, ← h.2.1]
  exact h.2.2

private lemma exists_ball_exhaustion (n : ℕ) (hn : 0 < n) (U : Set (Space n))
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ B : ℕ → LocalBall n,
      (∀ k, IsCompact (closure (B k).carrier)) ∧
      (∀ k, closure (B k).carrier ⊆ U) ∧
      U = ⋃ k, (B k).carrier := by
  classical
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense (Space n)
  set Q : Set (Space n × ℚ) :=
    {p | p.1 ∈ s ∧ 0 < p.2 ∧ Metric.closedBall p.1 (p.2 : ℝ) ⊆ U} with hQ
  have hQc : Q.Countable := by
    refine (hsc.prod (Set.countable_univ)).mono ?_
    rintro ⟨q, r⟩ ⟨h1, h2, _⟩
    exact ⟨h1, trivial⟩
  set P : Set (Space n × ℝ) := (fun p : Space n × ℚ => (p.1, (p.2 : ℝ))) '' Q with hP
  have hPc : P.Countable := hQc.image _
  have key : ∀ x ∈ U, ∃ p ∈ P, x ∈ Metric.ball p.1 p.2 ∧ Metric.closedBall p.1 p.2 ⊆ U := by
    intro x hx
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x hx
    have hcU : Metric.closedBall x (ε/2) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hεU
    have hxcl : x ∈ closure s := by rw [hsd.closure_eq]; exact Set.mem_univ x
    obtain ⟨q, hqs, hqx⟩ := Metric.mem_closure_iff.mp hxcl (ε/8) (by linarith)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show (ε/8:ℝ) < ε/4 by linarith)
    have hrpos : (0:ℚ) < r := by
      have h0 : (0:ℝ) < (r:ℝ) := lt_trans (by linarith : (0:ℝ) < ε/8) hr1
      exact_mod_cast h0
    have hq' : dist q x < ε/8 := by simpa [dist_comm] using hqx
    have hcl : Metric.closedBall q (r:ℝ) ⊆ U := by
      refine (Metric.closedBall_subset_closedBall' ?_).trans hcU
      have hr2' : (r:ℝ) < ε/4 := hr2
      linarith
    refine ⟨(q, (r:ℝ)), ?_, ?_, hcl⟩
    · exact ⟨⟨q, r⟩, ⟨hqs, hrpos, hcl⟩, rfl⟩
    · rw [Metric.mem_ball]
      have hr1' : (ε/8:ℝ) < (r:ℝ) := hr1
      linarith
  have hPne : P.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨p, hp, -⟩ := key x hx
    exact ⟨p, hp⟩
  obtain ⟨f, hf⟩ := hPc.exists_eq_range hPne
  have hfP : ∀ k, f k ∈ P := fun k => hf ▸ Set.mem_range_self k
  have hpos : ∀ k, 0 < (f k).2 := by
    intro k
    obtain ⟨⟨q, r⟩, ⟨-, hr, -⟩, heq⟩ := hfP k
    have h2 : (f k).2 = (r:ℝ) := by rw [← heq]
    rw [h2]
    have : (0:ℝ) < (r:ℝ) := by exact_mod_cast hr
    exact this
  let B : ℕ → LocalBall n := fun k => ⟨hn, (f k).1, (f k).2, hpos k⟩
  have hB : ∀ k, (B k).carrier = Metric.ball (f k).1 (f k).2 := fun k => rfl
  have hclP : ∀ k, Metric.closedBall (f k).1 (f k).2 ⊆ U := by
    intro k
    obtain ⟨⟨q, r⟩, ⟨-, -, hrU⟩, heq⟩ := hfP k
    have h1 : (f k).1 = q := by rw [← heq]
    have h2 : (f k).2 = (r:ℝ) := by rw [← heq]
    rw [h1, h2]; exact hrU
  refine ⟨B, ?_, ?_, ?_⟩
  · intro k
    rw [hB k]
    exact (isCompact_closedBall (f k).1 (f k).2).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  · intro k
    rw [hB k]
    exact Metric.closure_ball_subset_closedBall.trans (hclP k)
  · ext x
    constructor
    · intro hx
      obtain ⟨p, hpP, hxb, hcl⟩ := key x hx
      obtain ⟨k, hk⟩ := Set.mem_range.mp (hf ▸ hpP)
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      rw [hB k, hk]
      exact hxb
    · intro hx
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      rw [hB k] at hk
      exact hclP k (Metric.closure_ball_subset_closedBall (subset_closure hk))

private lemma continuous_toActual : Continuous (toActual (F := F) (ζ := ζ) (hζ := hζ)) := by
  unfold toActual labeledA
  fun_prop

private lemma isOpen_chart (a : ActualChart (U := U) (H := H)) : IsOpen (chart a) := a.domain_open.preimage continuous_toActual
private lemma toActual_fromActual (y : KPCuspGenuineMonodromy.SymmetricSpace F) :
    toActual (ζ := ζ) (hζ := hζ) (fromActual (ζ := ζ) (hζ := hζ) y) = y := by
  simp only [toActual, fromActual, LinearIsometryEquiv.symm_apply_apply]
  funext k
  simp [labeledA, labeledAInv]
private theorem sectionFields_apply_actual (s : Sections F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) (x : omega a) :
    sectionFields s a x = (s a.component).val (labeledA (placeEquiv F ζ hζ) x.val) := by
  have hcoe : (isotropyChart a).coefficient s x.val =
      (KPCuspGenuineMonodromy.chi F ζ hζ ((isotropyChart a).splitting x.val) : ℂ) *
        (s a.component).val
          ((isotropyChart a).kind.representative • labeledA (isotropyChart a).places x.val) := rfl
  rw [sectionFields, hcoe]
  simp [isotropyChart, KPContCotangentActualOverlap.ChartKind.representative]
private lemma scalar_eq_on_chart (s : BorelL2Sections F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) (x : Space (3 * d F)) (hx : x ∈ chart a) :
    scalar s a x = (s.val a.component).val (toActual (ζ := ζ) (hζ := hζ) x) := by
  have hx' : (baseReindex (F := F)).symm x ∈ omega a := hx
  unfold scalar liftExtension
  rw [dif_pos hx', sectionFields_apply_actual]
  rfl
 def baseFlat (a : ActualChart (U := U) (H := H)) (x : Space (3 * d F)) :=
  (H.atlas U).components ⟨a.component, Quotient.mk _ (toActual (ζ := ζ) (hζ := hζ) x)⟩
private theorem baseFlat_continuous (a : ActualChart (U := U) (H := H)) : Continuous (baseFlat a) := by
  have he : baseFlat a = KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component) ∘
    KPCuspSiegel.projection F (Component F ζ hζ U R P H a.component) ∘ toActual (ζ := ζ) (hζ := hζ) := by
    funext x; exact (H.atlas U).components_formula a.component _
  rw [he]
  have hc : Continuous (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component)) := by
    have he : KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component) =
        (H.atlas U).components ∘ Sigma.mk a.component := by
      funext p; exact ((H.atlas U).components_formula a.component p).symm
    rw [he]; exact (H.atlas U).components.continuous.comp continuous_sigmaMk
  exact hc.comp (continuous_quotient_mk'.comp continuous_toActual)
private theorem baseFlat_measurable (a : ActualChart (U := U) (H := H)) : Measurable (baseFlat a) := (baseFlat_continuous a).measurable
private theorem baseFlat_lift (a : ActualChart (U := U) (H := H)) (y : a.domain) :
    baseFlat a (fromActual (ζ := ζ) (hζ := hζ) y.val) = a.toBase y := by
  unfold baseFlat
  rw [toActual_fromActual]
  exact (H.atlas U).components_formula a.component _
private theorem normFlat (s : BorelL2Sections F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) (x : Space (3 * d F)) (hx : x ∈ chart a) :
    squaredNorm F ζ hζ U R P H s.val (baseFlat a x) = ENNReal.ofReal (‖scalar s a x‖ ^ 2) := by
  unfold squaredNorm baseFlat
  rw [sectionNorm_component, scalar_eq_on_chart s a x hx]
private theorem coefficientFlat (W : Family (U := U) (H := H))
    (a : ActualChart (U := U) (H := H)) (x : Space (3 * d F)) (hx : x ∈ chart a) :
    normSquare W (baseFlat a x) = ‖liftExtension a (coefficient W a) ((baseReindex (F := F)).symm x)‖₊ ^ 2 := by
  have hx' : (baseReindex (F := F)).symm x ∈ omega a := hx
  have hq : baseFlat a x = q a ((baseReindex (F := F)).symm x) := by
    unfold baseFlat KPContCotangentOverlapRationalBranches.q
    exact (H.atlas U).components_formula a.component _
  rw [hq, normSquare_chart W a ⟨_, hx'⟩]
  simp only [liftExtension, dif_pos hx']
private theorem decode_zero (W : Family (U := U) (H := H))
    (a : ActualChart (U := U) (H := H)) (x : Space (3 * d F)) (h : ∀ j, coordinateW W a x j = 0) :
    liftExtension a (coefficient W a) ((baseReindex (F := F)).symm x) = 0 := by
  apply PiLp.ext
  rintro ⟨i,k⟩
  have hk := h (coefficientIndex (F := F) (i, ![2, 0, 1] k))
  simp only [coordinateW, Equiv.symm_apply_apply] at hk
  fin_cases k <;> simp_all [Real.exp_ne_zero]
private theorem lp_locallyIntegrable {n : ℕ} (B : LocalBall n) (u : BallL2 B) :
    LocallyIntegrableOn u B.carrier (volume.restrict B.carrier) := by
  apply (locallyIntegrableOn_iff (μ := volume.restrict B.carrier)
    (f := (fun x => u x)) (s := B.carrier) B.toOpens.isOpen.isLocallyClosed).2
  intro K hK hKc
  haveI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hKc.measure_ne_top
  change Integrable _ ((volume.restrict B.carrier).restrict K)
  rw [Measure.restrict_restrict hKc.measurableSet, Set.inter_eq_left.mpr hK]
  exact ((Lp.memLp u).mono_measure (Measure.restrict_mono hK le_rfl)).integrable (by norm_num)
private theorem weakDerivative_zero {n k : ℕ} (B : LocalBall n) (α : MultiIndex n k)
    (u d : BallL2 B) (hu : u =ᵐ[volume.restrict B.carrier] (fun _ => 0))
    (hd : IsWeakDerivative B α u d) : ∀ᵐ x ∂volume.restrict B.carrier, d x = 0 := by
  have hi := lp_locallyIntegrable B d
  have hz : ∀ᵐ x ∂volume.restrict B.carrier, x ∈ B.carrier → d x = 0 := by
    apply B.toOpens.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi
    intro φ hφ hφc hφs
    have hcast : ContDiff ℝ (⊤ : ℕ∞) (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
    have hsupp : tsupport (fun x => (φ x : ℂ)) = tsupport φ := by
      unfold tsupport; congr 1; ext x; simp
    let ψ : TestFunction B.toOpens ℂ ⊤ := ⟨fun x => (φ x : ℂ), hcast,
      by change IsCompact _; rw [hsupp]; exact hφc, hsupp ▸ hφs⟩
    have he : ∫ x in B.carrier, d x * ψ x = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero α.degree (by norm_num : (-1 : ℂ) ≠ 0))
      rw [mul_zero, ← hd ψ]
      have h0 : (fun x => u x * coordinateDerivative α (fun y => ψ y) x) =ᵐ[volume.restrict B.carrier] (fun _ => 0) := by
        filter_upwards [hu] with x hx; rw [hx, zero_mul]
      rw [integral_congr_ae h0, integral_zero]
    simpa only [show (fun x => ψ x) = (fun x => (φ x : ℂ)) from rfl, Complex.real_smul, mul_comm] using he
  filter_upwards [hz, ae_restrict_mem B.toOpens.isOpen.measurableSet] with x hx hxB
  exact hx hxB

theorem weakChartData_zero_on_ball (s : BorelL2Sections F ζ hζ U R P H)
    (W : Family (U := U) (H := H)) (hs : WeakChartData s W)
    (a : ActualChart (U := U) (H := H)) (B : LocalBall (3*d F)) (hB : InteriorBall a B)
    (hzero : scalarCoordinate s a =ᵐ[volume.restrict B.carrier] (fun _ => 0)) :
    ∀ j, (fun x => covariantCoordinate W a x j) =ᵐ[volume.restrict B.carrier] (fun _ => 0) := by
  obtain ⟨h,hv,hg⟩ := hs a B hB 1
  have hchi : (KPCuspGenuineMonodromy.chi F ζ hζ (1 : rootsOfUnity 3 F) : ℂ) = 1 := by simp
  simp only [hchi, one_mul] at hv hg
  intro j
  have hz : h.derivatives (zeroIndex (3*d F)) =ᵐ[volume.restrict B.carrier] (fun _ => 0) := hv.trans hzero
  have hidx : ((KPContLocalEnergy.firstIndex j).val j).val = 1 := by simp [KPContLocalEnergy.firstIndex]
  exact (hg _ j hidx).symm.trans (weakDerivative_zero B _ _ _ hz (h.weak_derivatives _))

theorem zero_off_closed_of_balls (s : BorelL2Sections F ζ hζ U R P H)
    (W : Family (U := U) (H := H)) (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hK : IsClosed K)
    (hs : ∀ᵐ b ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P,
      b ∉ K → squaredNorm F ζ hζ U R P H s.val b = 0)
    (hlocal : ∀ (a : ActualChart (U := U) (H := H)) (B : LocalBall (3*d F)),
      InteriorBall a B → (scalar s a =ᵐ[volume.restrict B.carrier] (fun _ => 0)) →
        ∀ j, (fun x => coordinateW W a x j) =ᵐ[volume.restrict B.carrier] (fun _ => 0)) :
    ∀ᵐ b ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P, b ∉ K → normSquare W b = 0 := by
  let cover := KPContActualSectorCotangentL2.chosenCover F ζ hζ U R P H
  let G := fun b => b ∉ K → normSquare W b = 0
  have hG : MeasurableSet {b | G b} := by
    have hm := hK.measurableSet.union (measurableSet_eq_fun (measurable_normSquare W) (measurable_const (a := (0 : ℝ≥0))))
    convert hm using 1; ext b; simp [G]; tauto
  have hchart : ∀ n, ∀ᵐ b ∂(KPContActualSectorCotangentL2.muU F ζ hζ U R P).restrict (cover.chart n).baseDomain, G b := by
    intro n
    let a := cover.chart n
    have hp := every_shrunkChart_properties F ζ hζ U R P H a
    have hsLift : ∀ᵐ y ∂a.liftedMeasure, a.toBase y ∉ K → squaredNorm F ζ hζ U R P H s.val (a.toBase y) = 0 := by
      have hm : MeasurableSet {b | b ∉ K → squaredNorm F ζ hζ U R P H s.val b = 0} := by
        have ht := hK.measurableSet.union (measurableSet_eq_fun (squaredNorm_measurable F ζ hζ U R P H s.val s.property.1)
          (measurable_const (a := (0 : ℝ≥0∞))))
        convert ht using 1; ext b; simp; tauto
      apply (ae_map_iff hp.measurable.aemeasurable hm).mp
      rw [hp.exact_pushforward]
      exact hs.filter_mono (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le
    have hΦ : Measurable (fun y : a.domain => fromActual (ζ := ζ) (hζ := hζ) y.val) := by
      have hc : Continuous (fun y : a.domain => fromActual (ζ := ζ) (hζ := hζ) y.val) := by
        unfold fromActual labeledAInv
        exact (baseReindex (F:=F)).continuous.comp ((CotangentLogCoframe.A (d F)).symm.continuous.comp
          (continuous_pi fun k => (continuous_apply _).comp continuous_subtype_val))
      exact hc.measurable
    have hsFlat : ∀ᵐ x ∂volume.restrict (chart a), baseFlat a x ∉ K → scalar s a x = 0 := by
      have hmeas : MeasurableSet {x | baseFlat a x ∉ K → squaredNorm F ζ hζ U R P H s.val (baseFlat a x) = 0} := by
        have ht := ((baseFlat_measurable a) hK.measurableSet).union
          (measurableSet_eq_fun ((squaredNorm_measurable F ζ hζ U R P H s.val s.property.1).comp (baseFlat_measurable a))
            (measurable_const (a := (0 : ℝ≥0∞))))
        convert ht using 1; ext x; simp; tauto
      have hw : ∀ᵐ x ∂KPChartL2.weightedMeasure (3*d F) (chart a) (weight a),
          baseFlat a x ∉ K → squaredNorm F ζ hζ U R P H s.val (baseFlat a x) = 0 := by
        rw [← lifted_measure_transport (a := a)]
        apply (ae_map_iff hΦ.aemeasurable hmeas).mpr
        simpa only [baseFlat_lift] using hsLift
      rw [KPChartL2.weightedMeasure] at hw
      change ∀ᵐ x ∂(volume.restrict (scalarData a).chart).withDensity (ENNReal.ofReal ∘ (scalarData a).weight),
        baseFlat a x ∉ K → squaredNorm F ζ hζ U R P H s.val (baseFlat a x) = 0 at hw
      have hac := withDensity_absolutelyContinuous' (μ := volume.restrict (chart a))
        (ENNReal.measurable_ofReal.comp_aemeasurable ((scalarData a).smooth_weight.continuousOn.aemeasurable (isOpen_chart a).measurableSet))
        (by filter_upwards [ae_restrict_mem (isOpen_chart a).measurableSet] with x hx
            exact (ENNReal.ofReal_pos.mpr ((scalarData a).positive_weight x hx)).ne')
      have hv := hw.filter_mono hac.ae_le
      filter_upwards [hv, ae_restrict_mem (isOpen_chart a).measurableSet] with x hx hxA
      intro hxK
      have hz := hx hxK
      rw [normFlat s a x hxA] at hz
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hz) (sq_nonneg _)))
    let O := chart a ∩ baseFlat a ⁻¹' Kᶜ
    have hO : IsOpen O := (isOpen_chart a).inter (hK.isOpen_compl.preimage (baseFlat_continuous a))
    have hflat : ∀ᵐ x ∂volume.restrict (chart a), G (baseFlat a x) := by
      by_cases hne : O.Nonempty
      · obtain ⟨B,hBc,hBsub,hBexh⟩ := exists_ball_exhaustion (3*d F) (by have h := d_pos ζ hζ; omega) O hO hne
        have hBinside : ∀ k, InteriorBall a (B k) := fun k => ⟨hBc k, fun x hx => (hBsub k hx).1⟩
        have hz : ∀ᵐ x ∂volume.restrict O, liftExtension a (coefficient W a) ((baseReindex (F:=F)).symm x) = 0 := by
          rw [hBexh, ae_restrict_iUnion_iff]
          intro k
          have hscalar : scalar s a =ᵐ[volume.restrict (B k).carrier] (fun _ => 0) := by
            have hv := hsFlat.filter_mono (Measure.absolutelyContinuous_of_le
              (Measure.restrict_mono (fun x hx => (hBsub k (subset_closure hx)).1) le_rfl)).ae_le
            filter_upwards [hv, ae_restrict_mem (B k).toOpens.isOpen.measurableSet] with x hx hxB
            exact hx (hBsub k (subset_closure hxB)).2
          have ha := hlocal a (B k) (hBinside k) hscalar
          filter_upwards [Filter.eventually_all.mpr ha] with x hx
          exact decode_zero W a x hx
        have hz' := (ae_restrict_iff' hO.measurableSet).mp hz
        have ht := hz'.filter_mono (Measure.absolutelyContinuous_of_le (Measure.restrict_le_self (s := chart a))).ae_le
        filter_upwards [ht, ae_restrict_mem (isOpen_chart a).measurableSet] with x hx hxA
        intro hxK
        rw [coefficientFlat W a x hxA, hx ⟨hxA,hxK⟩]; simp
      · exact ae_restrict_of_forall_mem (isOpen_chart a).measurableSet (fun x hx hxK =>
          (hne ⟨x,⟨hx,hxK⟩⟩).elim)
    have hlift : ∀ᵐ y ∂a.liftedMeasure, G (a.toBase y) := by
      have hw : ∀ᵐ x ∂KPChartL2.weightedMeasure (3*d F) (chart a) (weight a), G (baseFlat a x) :=
        hflat.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
      rw [← lifted_measure_transport (a := a)] at hw
      have ht := (ae_map_iff hΦ.aemeasurable ((baseFlat_measurable a) hG)).mp hw
      filter_upwards [ht] with y hy
      change G (baseFlat a (fromActual (ζ := ζ) (hζ := hζ) y.val)) at hy
      rwa [baseFlat_lift] at hy
    have hb := (ae_map_iff hp.measurable.aemeasurable hG).mpr hlift
    rwa [hp.exact_pushforward] at hb
  have h := (ae_restrict_iUnion_iff (fun n => (cover.chart n).baseDomain) G).mpr hchart
  rwa [cover.covers, Measure.restrict_univ] at h

theorem weakChartData_zero_off_closed (s : BorelL2Sections F ζ hζ U R P H)
    (W : Family (U := U) (H := H)) (hs : WeakChartData s W)
    (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hK : IsClosed K)
    (hsupp : ∀ᵐ b ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P,
      b ∉ K → squaredNorm F ζ hζ U R P H s.val b = 0) :
    ∀ᵐ b ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P, b ∉ K → normSquare W b = 0 := by
  apply zero_off_closed_of_balls s W K hK hsupp
  intro a B hB hzero
  exact weakChartData_zero_on_ball s W hs a B hB hzero

end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.WeakSections.CompactMultiplierWeakH1
section







noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContActualSectorFormWeakLocalization
open KPContSectorLineL2Isometry KPContActualSectorSmoothTestModules
open KPContActualSectorTestDifferentialDescent
open KPContSectorScalarLineAlgebra KPContSectorCoveredQuotientVocabulary
open KPContActualSectorTestEmbeddings
open KPContActualCotangentCountableShrinking KPContCotangentActualOverlap
open KPContCotangentActualGenuineTwistIsotropy KPContCotangentOverlapRationalBranches
open KPContActualCotangentMeasurableFamilies KPContActualCotangentPieceHilbertSum
open KPContActualSectorChartEquivariantInputs KPContLocalNorm
open KPContActualCotangentChartRestriction

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

private theorem compactMultiplier_bounded
    (η : CompactMultiplier (U := U) (H := H)) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ (∀ x, |η.val.val x| ≤ B) ∧
      ∀ (a : ActualChart (U := U) (H := H)) (y : KPContCotangentOverlapRationalBranches.omega a),
        ‖cutoffDifferential η.val a y‖ ≤ D :=
  KPContActualSectorMultiplier.compactCutoff_bounds
    F ζ hζ U R P H η.val η.property

 def actualBorelProduct (η : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ)
    (hη : Measurable η) (B : ℝ) (hB : ∀ x, |η x| ≤ B)
    (s : BorelL2Sections F ζ hζ U R P H) : BorelL2Sections F ζ hζ U R P H := by
  let v := scalarRepresentative F ζ hζ U R P H s.val
  let f : GenuineCoveredScalars F ζ hζ U :=
    ⟨fun x => (η (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x) : ℂ) * v.val x, by
      intro ε x
      simp only [q_z, v.property ε x]
      ring⟩
  have hq : Measurable (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U) :=
    (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U).measurable
  have hf : Measurable f.val :=
    ((Complex.measurable_ofReal.comp hη).comp hq).mul
      ((borel_iff F ζ hζ U R P H s.val).mp s.property.1)
  have hlp : MemLp f.val 2 (KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U) := by
    refine (representative_memLp F ζ hζ U R P H s).of_le_mul hf.aestronglyMeasurable
      (c := B) (Filter.Eventually.of_forall (fun x => ?_))
    change ‖(η _ : ℂ) * v.val x‖ ≤ B * ‖v.val x‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  exact borelS F ζ hζ U R P H ⟨f, hf, hlp⟩

private theorem actualBorelProduct_coefficient
    (η : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ)
    (hη : Measurable η) (B : ℝ) (hB : ∀ x, |η x| ≤ B)
    (s : BorelL2Sections F ζ hζ U R P H) (a : ActualChart (U := U) (H := H))
    (y : a.domain) :
    (a.coefficient (actualBorelProduct η hη B hB s).val y : ℂ) =
      (η (a.toBase y) : ℂ) * (a.coefficient s.val y : ℂ) := by
  change (S F ζ hζ U R P H ⟨_,_⟩ a.component).val y.val = _
  rw [S_apply]
  change (η (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U (Quotient.mk _
      (y.val, (H.atlas U).representative a.component))) : ℂ) *
    (scalarRepresentative F ζ hζ U R P H s.val).val
      (Quotient.mk _ (y.val, (H.atlas U).representative a.component)) = _
  rw [q_mk]
  have he := congrArg (fun t : KPContSectorSmoothFramesSupport.Sections F ζ hζ U R P H =>
      (t a.component).val y.val)
    ((S F ζ hζ U R P H).apply_symm_apply s.val)
  rw [S_apply] at he
  change (scalarRepresentative F ζ hζ U R P H s.val).val
    (Quotient.mk _ (y.val, (H.atlas U).representative a.component)) = _ at he
  rw [he]
  congr 2

private theorem continuous_labeledA_self :
    Continuous (labeledA (placeEquiv F ζ hζ) : KPContCotangentActualOverlap.M F → KPCuspGenuineMonodromy.SymmetricSpace F) := by
  apply continuous_pi
  intro k
  exact (continuous_apply (placeEquiv F ζ hζ |>.symm k)).comp
    (CotangentLogCoframe.A (d F)).continuous
private theorem isOpen_omega (a : ActualChart (U := U) (H := H)) : IsOpen (omega a) :=
  a.domain_open.preimage continuous_labeledA_self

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
private theorem smooth_liftExtension {a : ActualChart (U := U) (H := H)} {f : omega a → ℂ}
    (hf : SmoothOnLift a f) : ContDiffOn ℝ (⊤ : ℕ∞) (liftExtension a f) (omega a) := by
  obtain ⟨g, hg, he⟩ := hf
  refine hg.congr (f₁ := liftExtension a f) ?_
  intro x hx
  simpa [liftExtension, hx] using (he ⟨x, hx⟩).symm

private theorem smooth_differential {a : ActualChart (U := U) (H := H)} {f : omega a → ℂ}
    (hf : SmoothOnLift a f) : SmoothOnLift a (fun x => CotangentLogCoframe.j (d F)
      (HyperbolicChart.differential (d F) (liftExtension a f) x.val)) := by
  refine ⟨fun x => CotangentLogCoframe.j (d F)
    (HyperbolicChart.differential (d F) (liftExtension a f) x), ?_, fun _ => rfl⟩
  rw [contDiffOn_piLp]
  rintro ⟨i, k⟩
  have hd := (smooth_liftExtension hf).fderiv_of_isOpen (isOpen_omega a) (m := (⊤ : ℕ∞)) (by simp)
  have hcd (k : Fin 3) : ContDiffOn ℝ (⊤ : ℕ∞)
      (HyperbolicChart.coordinateDerivative (d F) i k (liftExtension a f)) (omega a) :=
    hd.clm_apply contDiffOn_const
  have hexp : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : KPContCotangentActualOverlap.M F => (Real.exp (x (i, 2)) : ℂ)) (omega a) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff.exp.contDiffOn)
  fin_cases k
  · simpa [CotangentLogCoframe.j, HyperbolicChart.differential] using hcd 2
  · simpa [CotangentLogCoframe.j, HyperbolicChart.differential] using hexp.mul (hcd 0)
  · simpa [CotangentLogCoframe.j, HyperbolicChart.differential] using hexp.mul (hcd 1)

private theorem measurable_smooth {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    {a : ActualChart (U := U) (H := H)} {f : omega a → W} (hf : SmoothOnLift a f) :
    Measurable f := by
  obtain ⟨g, hg, he⟩ := hf
  have h : f = (omega a).domRestrict g := funext (fun x => (he x).symm)
  rw [h]
  exact hg.continuousOn.domRestrict.measurable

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
  rw [ContinuousLinearMap.comp_apply, smul_apply,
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

private theorem smooth_ofReal {a : ActualChart (U := U) (H := H)} {f : omega a → ℝ}
    (hf : SmoothOnLift a f) : SmoothOnLift a (fun x => (f x : ℂ)) := by
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨fun x => (g x : ℂ), Complex.ofRealCLM.contDiff.comp_contDiffOn hg,
    fun x => by dsimp; rw [he x]⟩

private theorem differentiable_liftExtension {a : ActualChart (U := U) (H := H)}
    {f : omega a → ℂ} (hf : SmoothOnLift a f) (x : omega a) :
    DifferentiableAt ℝ (liftExtension a f) x.val :=
  ((smooth_liftExtension hf).differentiableOn (by simp) x.val x.property).differentiableAt
    ((isOpen_omega a).mem_nhds x.property)

private theorem sectionFields_apply (s : KPContSectorSmoothFramesSupport.Sections F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) (x : omega a) :
    sectionFields s a x = (s a.component).val (labeledA (placeEquiv F ζ hζ) x.val) := by
  have hcoe : (KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).coefficient s x.val =
      (KPCuspGenuineMonodromy.chi F ζ hζ
          ((KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).splitting x.val) : ℂ) *
        (s a.component).val
          ((KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).kind.representative •
            labeledA (KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).places x.val) :=
    rfl
  rw [sectionFields, hcoe]
  simp [KPContCotangentActualGenuineTwistIsotropy.isotropyChart, ChartKind.representative]

private theorem section_compatible (s : KPContSectorSmoothFramesSupport.Sections F ζ hζ U R P H) :
    ScalarCompatible (sectionFields s) := by
  constructor
  · intro a γ x hx
    exact (unitary_phase (isotropyArrow a γ)).2.2.2 s x (omega_subset_larger a hx)
  · intro a b e x hx
    obtain ⟨hab, arr, hsource, htarget, hlarger⟩ := e
    cases a with
    | mk i ca oa da dao dac das dai =>
      cases b with
      | mk j cb ob db dbo dbc dbs dbi =>
        dsimp at hab
        subst j
        exact (unitary_phase arr).2.2.2 s x hx

private theorem measurable_sectionFields
    (s : BorelL2Sections F ζ hζ U R P H) (a : ActualChart (U := U) (H := H)) :
    Measurable (sectionFields s.val a) := by
  have he : sectionFields s.val a = fun x =>
      (s.val a.component).val (labeledA (placeEquiv F ζ hζ) x.val) :=
    funext (sectionFields_apply s.val a)
  rw [he]
  exact (s.property.1 a.component).comp
    (continuous_labeledA_self.measurable.comp measurable_subtype_coe)

private theorem q_isotropy (a : ActualChart (U := U) (H := H)) (γ : Gamma a) (x : KPContCotangentActualOverlap.M F) :
    q a ((isotropyArrow a γ).psi x) = q a x := by
  apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U
    ((H.atlas U).representative a.component))
  have hA (y : KPCuspGenuineMonodromy.SymmetricSpace F) :
      labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) y) = y := by
    funext k
    simp [labeledA, labeledAInv]
  change KPCuspSiegel.projection F _
    (labeledA (placeEquiv F ζ hζ)
      (coordinateMap (isotropyChart a) (isotropyChart a) γ.val.1.val x)) = _
  simp only [coordinateMap, isotropyChart, ChartKind.representative, inv_one,
    one_mul, mul_one, hA]
  apply Quotient.sound
  exact ⟨γ.val.1.val, rfl⟩

private theorem q_branch {a b : ActualChart (U := U) (H := H)} (e : ActualBranch a b)
    (x : KPContCotangentActualOverlap.M F) : q b (e.arrow.psi x) = q a x := by
  rcases e with ⟨h, e, hs, ht, hl⟩
  rcases a with ⟨i, ca, oa, da, dao, dac, das, dai⟩
  rcases b with ⟨j, cb, ob, db, dbo, dbc, dbs, dbi⟩
  dsimp at h
  subst j
  apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative i))
  have hA (y : KPCuspGenuineMonodromy.SymmetricSpace F) :
      labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) y) = y := by
    funext k
    simp [labeledA, labeledAInv]
  change KPCuspSiegel.projection F _
    (labeledA (placeEquiv F ζ hζ) (coordinateMap _ _ e.gamma x)) = _
  simp only [coordinateMap, targetChart, isotropyChart, ChartKind.representative,
    inv_one, one_mul, mul_one, hA]
  apply Quotient.sound
  exact ⟨e.gamma, rfl⟩

 theorem cutoff_gradient (η : RealSmoothCutoff F ζ hζ U R P H)
    (s : BorelL2Sections F ζ hζ U R P H) :
    IsMeasurableCotangentFamily (fun a x => sectionFields s.val a x • CotangentLogCoframe.j (d F)
      (HyperbolicChart.differential (d F) (liftExtension a (fun y => (η.val (q a y.val) : ℂ))) x.val)) := by
  let u : ScalarFields F ζ hζ U R P H := fun a y => (η.val (q a y.val) : ℂ)
  have hu a : SmoothOnLift a (u a) := smooth_ofReal (η.smooth a)
  refine ⟨fun a => (measurable_sectionFields s a).smul
    (measurable_smooth (smooth_differential (hu a))), ?_, ?_⟩
  · intro a γ x hx
    have hd := differential_arrow_const (isotropyArrow a γ) 1 (liftExtension a (u a)) (liftExtension a (u a))
      x (omega_subset_larger a hx) (differentiable_liftExtension (hu a) ⟨x, hx⟩)
      (differentiable_liftExtension (hu a) ⟨_, isotropy_mem a γ x hx⟩) (by
        filter_upwards [(isOpen_omega a).mem_nhds hx] with y hy
        simp [liftExtension, u, hy, isotropy_mem a γ y hy, q_isotropy])
    change sectionFields s.val a ⟨_, _⟩ • _ = _
    rw [hd, one_smul, (section_compatible s.val).1 a γ x hx]
    change _ = (isotropyArrow a γ).phase x •
      KPContCotangentRealOrthogonalComplexification.operatorComplexification _
        (Q (isotropyArrow a γ) x) (sectionFields s.val a ⟨x, hx⟩ • _)
    rw [map_smul, smul_smul]
  · intro a b e x hx
    have hd := differential_arrow_const e.arrow 1 (liftExtension a (u a)) (liftExtension b (u b)) x hx
      (differentiable_liftExtension (hu a) ⟨x, e.source_shrinking hx⟩)
      (differentiable_liftExtension (hu b) ⟨_, e.target_shrinking hx⟩) (by
        filter_upwards [e.arrow.isOpen_domain.mem_nhds hx] with y hy
        simp [liftExtension, u, e.source_shrinking hy, e.target_shrinking hy, q_branch])
    change sectionFields s.val b ⟨_, _⟩ • _ = _
    rw [hd, one_smul, (section_compatible s.val).2 a b e x hx]
    change _ = e.arrow.phase x •
      KPContCotangentRealOrthogonalComplexification.operatorComplexification _
        (Q e.arrow x) (sectionFields s.val a ⟨x, e.source_shrinking hx⟩ • _)
    rw [map_smul, smul_smul]

 theorem cutoff_family (η : RealSmoothCutoff F ζ hζ U R P H)
    (W : Family (U := U) (H := H)) :
    IsMeasurableCotangentFamily (fun a x => cutoffLift η a x • coefficient W a x) := by
  refine ⟨fun a => (measurable_smooth (smooth_ofReal (η.smooth a))).smul
    (W.property.1 a), ?_, ?_⟩
  · intro a γ x hx
    change (η.val (q a _) : ℂ) • _ = _
    simp only [cutoffLift, coefficient]
    rw [q_isotropy, W.property.2.1 a γ x hx, map_smul]
  · intro a b e x hx
    change (η.val (q b _) : ℂ) • _ = _
    simp only [cutoffLift, coefficient]
    rw [q_branch, W.property.2.2 a b e x hx, map_smul]

 def productFamily (η : RealSmoothCutoff F ζ hζ U R P H)
    (s : BorelL2Sections F ζ hζ U R P H) (W : Family (U := U) (H := H)) :
    Family (U := U) (H := H) :=
  (⟨fun a x => cutoffLift η a x • coefficient W a x, cutoff_family η W⟩ : Family) +
    ⟨fun a x => sectionFields s.val a x • cutoffDifferential η a x, cutoff_gradient η s⟩

private theorem base_direction (j : Fin (3*d F)) :
    (baseReindex (F:=F)).symm (EuclideanSpace.single j 1) =
      HyperbolicChart.coordinateVector (d F) ((coefficientIndex (F:=F)).symm j).1
        ((coefficientIndex (F:=F)).symm j).2 := by
  ext ik
  simp only [baseReindex, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.symm_symm, HyperbolicChart.coordinateVector,
    WithLp.ofLp_toLp]
  simp [PiLp.single_apply, Pi.single_apply, ← Equiv.apply_eq_iff_eq_symm_apply]
private theorem decoder_differential (a : ActualChart (U:=U) (H:=H)) (f : omega a → ℂ)
    (x : Space (3*d F)) (hx : x ∈ coordinateDomain a) (j : Fin (3*d F)) :
    (let p := (baseReindex (F:=F)).symm x
     let ik := (coefficientIndex (F:=F)).symm j
     let v := chartDifferential a f ⟨p,hx⟩
     ![(Real.exp (-p (ik.1,2)):ℂ) * v (ik.1,1),
       (Real.exp (-p (ik.1,2)):ℂ) * v (ik.1,2), v (ik.1,0)] ik.2) =
    HyperbolicChart.coordinateDerivative (d F) ((coefficientIndex (F:=F)).symm j).1
      ((coefficientIndex (F:=F)).symm j).2 (liftExtension a f) ((baseReindex (F:=F)).symm x) := by
  generalize hi : (coefficientIndex (F:=F)).symm j = ik
  obtain ⟨i,k⟩ := ik
  fin_cases k <;> simp [chartDifferential, CotangentLogCoframe.j_apply,
    HyperbolicChart.differential, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
    ← Complex.exp_add]

private theorem flattened_differential (a : ActualChart (U := U) (H := H))
    (f : omega a → ℂ) (x : Space (3 * d F)) (hx : x ∈ coordinateDomain a)
    (hf : DifferentiableAt ℝ (liftExtension a f) ((baseReindex (F := F)).symm x))
    (j : Fin (3 * d F)) :
    fderiv ℝ (fun y => liftExtension a f ((baseReindex (F := F)).symm y)) x
      (EuclideanSpace.single j 1) =
    HyperbolicChart.coordinateDerivative (d F) ((coefficientIndex (F := F)).symm j).1
      ((coefficientIndex (F := F)).symm j).2 (liftExtension a f)
        ((baseReindex (F := F)).symm x) := by
  have hd := hf.hasFDerivAt.comp x
    ((baseReindex (F := F)).symm.toContinuousLinearEquiv.hasFDerivAt)
  change HasFDerivAt (fun y => liftExtension a f ((baseReindex (F := F)).symm y)) _ x at hd
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe]
  rw [base_direction]
  rfl

private theorem coordinateDomain_isOpen (a : ActualChart (U := U) (H := H)) :
    IsOpen (coordinateDomain a) := by
  change IsOpen ((toActual (F := F) (ζ := ζ) (hζ := hζ)) ⁻¹' a.domain)
  apply a.domain_open.preimage
  unfold toActual labeledA
  fun_prop

private theorem smooth_liftExtension_flat (a : ActualChart (U := U) (H := H))
    (f : omega a → ℂ) (hf : SmoothOnLift a f) :
    ContDiffOn ℝ (⊤ : ℕ∞) (liftExtension a f) (omega a) := by
  obtain ⟨g, hg, he⟩ := hf
  apply hg.congr
  intro x hx
  simpa only [liftExtension, dite_eq_left hx] using (he ⟨x, hx⟩).symm

private theorem smooth_flattened (a : ActualChart (U := U) (H := H))
    (f : omega a → ℂ) (hf : SmoothOnLift a f) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => liftExtension a f ((baseReindex (F := F)).symm x))
      (coordinateDomain a) :=
  (smooth_liftExtension_flat a f hf).comp (baseReindex (F := F)).symm.contDiff.contDiffOn
    (fun _ hx => hx)

 def mulBall {n : ℕ} (B : LocalBall n) (b : Space n → ℂ)
    (hb : MemLp b ⊤ (volume.restrict B.carrier)) : BallL2 B →L[ℂ] BallL2 B :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL (volume.restrict B.carrier) ⊤ 2 2 (hb.toLp b)
 theorem mulBall_ae {n : ℕ} (B : LocalBall n) (b : Space n → ℂ)
    (hb : MemLp b ⊤ (volume.restrict B.carrier)) (u : BallL2 B) :
    (fun x => mulBall B b hb u x) =ᵐ[volume.restrict B.carrier] (fun x => b x * u x) := by
  have he := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hb.toLp b) u
  filter_upwards [he, hb.coeFn_toLp] with x hx hxb
  simpa only [mulBall, ContinuousLinearMap.holderL_apply_apply,
    ContinuousLinearMap.mul_apply', hxb] using hx
 theorem memLp_top_on_ball {n : ℕ} (B : LocalBall n) (Ω : Set (Space n))
    (hΩ : IsOpen Ω) (hB : IsCompact (closure B.carrier) ∧ closure B.carrier ⊆ Ω)
    (b : Space n → ℂ) (hb : ContinuousOn b Ω) :
    MemLp b ⊤ (volume.restrict B.carrier) := by
  obtain ⟨C,hC⟩ := hB.1.exists_bound_of_continuousOn (hb.mono hB.2)
  apply memLp_top_of_bound (hb.mono (subset_closure.trans hB.2) |>.aestronglyMeasurable B.toOpens.isOpen.measurableSet) C
  exact ae_restrict_of_forall_mem B.toOpens.isOpen.measurableSet (fun x hx => hC x (subset_closure hx))

private theorem smooth_cutoff_flat (η : CompactMultiplier (U := U) (H := H))
    (a : ActualChart (U := U) (H := H)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (multiplierCoordinate η a) (coordinateDomain a) := by
  apply smooth_flattened
  obtain ⟨g,hg,he⟩ := η.val.smooth a
  exact ⟨fun x => (g x : ℂ), Complex.ofRealCLM.contDiff.comp_contDiffOn hg,
    fun x => congrArg Complex.ofReal (he x)⟩

 def decode (x : Space (3*d F)) (j : Fin (3*d F)) (v : KPContCotangentActualGenuineTwistIsotropy.E F) : ℂ :=
  let p := (baseReindex (F := F)).symm x
  let ik := (coefficientIndex (F := F)).symm j
  ![(Real.exp (-p (ik.1,2)) : ℂ) * v (ik.1,1),
    (Real.exp (-p (ik.1,2)) : ℂ) * v (ik.1,2), v (ik.1,0)] ik.2

private theorem decode_add_smul (x : Space (3*d F)) (j : Fin (3*d F))
    (b c : ℂ) (v w : KPContCotangentActualGenuineTwistIsotropy.E F) :
    decode x j (b • v + c • w) = b * decode x j v + c * decode x j w := by
  generalize hi : (coefficientIndex (F := F)).symm j = ik
  rcases ik with ⟨i,k⟩
  fin_cases k <;> simp [decode, hi, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

 def cutoffPartial (η : CompactMultiplier (U := U) (H := H))
    (a : ActualChart (U := U) (H := H)) (j : Fin (3*d F)) (x : Space (3*d F)) : ℂ :=
  fderiv ℝ (multiplierCoordinate η a) x (EuclideanSpace.single j 1)

private theorem cutoffPartial_decode (η : CompactMultiplier (U := U) (H := H))
    (a : ActualChart (U := U) (H := H)) (j : Fin (3*d F))
    (x : Space (3*d F)) (hx : x ∈ coordinateDomain a) :
    cutoffPartial η a j x = decode x j
      (cutoffDifferential η.val a ⟨(baseReindex (F := F)).symm x, hx⟩) := by
  have hp := (smooth_liftExtension_flat a (cutoffLift η.val a) (by
    obtain ⟨g,hg,he⟩ := η.val.smooth a
    exact ⟨fun x => (g x : ℂ), Complex.ofRealCLM.contDiff.comp_contDiffOn hg,
      fun x => congrArg Complex.ofReal (he x)⟩)).differentiableOn (by simp) _ hx
  have hpd := hp.differentiableAt ((show IsOpen (omega a) from a.domain_open.preimage (by
    unfold labeledA; fun_prop)).mem_nhds hx)
  exact (flattened_differential a _ x hx hpd j).trans (decoder_differential a _ x hx j).symm

 theorem index_cases {n : ℕ} (α : MultiIndex n 1) :
    α = zeroIndex n ∨ ∃ i : Fin n, α = KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex i := by
  by_cases hz : ∀ i, (α.val i).val = 0
  · left
    apply Subtype.ext
    funext i
    exact Fin.ext (hz i)
  · obtain ⟨i, hi⟩ := not_forall.mp hz
    right
    refine ⟨i, ?_⟩
    have hone : (α.val i).val = 1 := by omega
    apply Subtype.ext
    funext j
    apply Fin.ext
    by_cases hji : j = i
    · subst j; simpa [KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex] using hone
    · have hj : (α.val j).val = 0 := by
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (α.val i).val)
          (show ({i,j} : Finset (Fin n)) ⊆ Finset.univ from Finset.subset_univ _)
          (fun _ _ _ => Nat.zero_le _)
        have h := α.property
        simp [Finset.sum_pair (Ne.symm hji), hone] at hsum
        omega
      simpa [KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex, hji] using hj
open WeakJets.Raw
 theorem counts_first {n : ℕ} (i : Fin n) :
    counts (KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex i) = unitCount i := by
  classical
  funext j
  by_cases hji : j = i <;>
    simp [counts, KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex, unitCount, hji]

 def multipliedSobolev {n : ℕ} (B : LocalBall n) (Ω : Set (Space n))
    (hΩ : IsOpen Ω) (hB : IsCompact (closure B.carrier) ∧ closure B.carrier ⊆ Ω)
    (b : Space n → ℂ) (hb : ContDiffOn ℝ (⊤ : ℕ∞) b Ω)
    (u : IntegerSobolev B 1) : IntegerSobolev B 1 := by
  let db := fun j x => fderiv ℝ b x (EuclideanSpace.single j 1)
  have hpartial j : ContinuousOn (db j) Ω :=
    ((hb.fderiv_of_isOpen hΩ (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffOn_const).continuousOn
  let M := mulBall B b (memLp_top_on_ball B Ω hΩ hB b hb.continuousOn)
  let N := fun j => mulBall B (db j) (memLp_top_on_ball B Ω hΩ hB _ (hpartial j))
  let pick := fun α : MultiIndex n 1 => α.directions.headD ⟨0, B.dimension_pos⟩
  let v := fun α : MultiIndex n 1 => if α = zeroIndex n then M (u.derivatives α)
    else M (u.derivatives α) + N (pick α) (u.derivatives (zeroIndex n))
  have hzero : v (zeroIndex n) = M (u.derivatives (zeroIndex n)) := by simp [v]
  have hfirst j : v (KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex j) =
      M (u.derivatives (KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex j)) +
        N j (u.derivatives (zeroIndex n)) := by
    have hn : KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex j ≠ zeroIndex n := by
      intro h
      have he := congrArg (fun α : MultiIndex n 1 => (α.val j).val) h
      simp [KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex, zeroIndex] at he
    simp [v, hn, pick, KPContLocalEnergy.SobolevEnergyEstimates.firstIndex_directions]
  refine ⟨v, ?_⟩
  intro α
  change IsWeakDerivative B α (v (zeroIndex n)) (v α)
  rcases index_cases α with rfl | ⟨j, rfl⟩
  · intro φ
    have hd : (zeroIndex n).directions = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      intro i hi
      simp [zeroIndex]
    simp only [coordinateDerivative, hd, coordinateDerivativeList]
    have hdeg : (zeroIndex n).degree = 0 := by simp [MultiIndex.degree, zeroIndex]
    rw [hdeg]
    simp
  · intro φ
    change (∫ x in B.carrier, v (zeroIndex n) x *
      coordinateDerivative (KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex j) (fun y => φ y) x) = _
    rw [hzero, hfirst]
    have hcount : (∑ i, ((0 : Counts n) + unitCount j) i) ≤ 1 := by
      simp [unitCount]
    have hjet : jet u (unitCount j) = u.derivatives (KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex j) := by
      rw [← counts_first, jet_index]
    have hw := weak_product_rule_first u 0 j hcount (hb.mono (subset_closure.trans hB.2)) φ
    simp only [zero_add, jet_zero, hjet] at hw
    simp only [IsWeakDerivative, coordinateDerivative,
      KPContLocalEnergy.SobolevEnergyEstimates.firstIndex_directions]
    have hdegree : (KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex j).degree = 1 := by
      simp only [MultiIndex.degree, KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex,
        apply_ite Fin.val, Fin.val_one, Fin.val_zero]
      simp
    rw [hdegree, pow_one, neg_one_mul]
    calc
      _ = ∫ x in B.carrier, b x * u.derivatives (zeroIndex n) x *
          coordinateDerivativeList [j] (fun y => φ y) x := by
        apply integral_congr_ae
        filter_upwards [mulBall_ae B b _ (u.derivatives (zeroIndex n))] with x hx
        rw [hx]
      _ = -(∫ x in B.carrier, (db j x * u.derivatives (zeroIndex n) x +
          b x * u.derivatives (KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex j) x) * φ x) := hw
      _ = _ := by
        congr 1
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add (M (u.derivatives (KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex j)))
          (N j (u.derivatives (zeroIndex n))),
          mulBall_ae B b _ (u.derivatives (KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex j)),
          mulBall_ae B (db j) _ (u.derivatives (zeroIndex n))] with x h1 h2 h3
        rw [h1]
        change (_ + _) * φ x = (M _ x + N j _ x) * φ x
        change M _ x = _ at h2
        change N j _ x = _ at h3
        rw [h2, h3, add_comm]

private theorem multipliedSobolev_zero {n : ℕ} (B : LocalBall n) (Ω : Set (Space n))
    (hΩ : IsOpen Ω) (hB : IsCompact (closure B.carrier) ∧ closure B.carrier ⊆ Ω)
    (b : Space n → ℂ) (hb : ContDiffOn ℝ (⊤ : ℕ∞) b Ω)
    (u : IntegerSobolev B 1) :
    (fun x => (multipliedSobolev B Ω hΩ hB b hb u).derivatives (zeroIndex n) x)
      =ᵐ[volume.restrict B.carrier] fun x => b x * u.derivatives (zeroIndex n) x := by
  simp only [multipliedSobolev, ↓reduceIte]
  exact mulBall_ae B b _ _

private theorem multipliedSobolev_first {n : ℕ} (B : LocalBall n) (Ω : Set (Space n))
    (hΩ : IsOpen Ω) (hB : IsCompact (closure B.carrier) ∧ closure B.carrier ⊆ Ω)
    (b : Space n → ℂ) (hb : ContDiffOn ℝ (⊤ : ℕ∞) b Ω)
    (u : IntegerSobolev B 1) (j : Fin n) :
    (fun x => (multipliedSobolev B Ω hΩ hB b hb u).derivatives
      (KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex j) x) =ᵐ[volume.restrict B.carrier]
      fun x => b x * u.derivatives (KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex j) x +
        fderiv ℝ b x (EuclideanSpace.single j 1) * u.derivatives (zeroIndex n) x := by
  have hn : KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex j ≠ zeroIndex n := by
    intro h
    have he := congrArg (fun α : MultiIndex n 1 => (α.val j).val) h
    simp [KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex, zeroIndex] at he
  simp only [multipliedSobolev, hn, ↓reduceIte, KPContLocalEnergy.SobolevEnergyEstimates.firstIndex_directions,
    List.headD_cons]
  let M := mulBall B b (memLp_top_on_ball B Ω hΩ hB b hb.continuousOn)
  let N := mulBall B (fun x => fderiv ℝ b x (EuclideanSpace.single j 1))
    (memLp_top_on_ball B Ω hΩ hB _
      ((hb.fderiv_of_isOpen hΩ (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffOn_const).continuousOn)
  filter_upwards [Lp.coeFn_add (M (u.derivatives (KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex j)))
      (N (u.derivatives (zeroIndex n))), mulBall_ae B b _
      (u.derivatives (KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex j)),
    mulBall_ae B (fun x => fderiv ℝ b x (EuclideanSpace.single j 1)) _
      (u.derivatives (zeroIndex n))] with x h1 h2 h3
  rw [h1]
  simp only [Pi.add_apply]
  rw [h2, h3]

private theorem actualBorelProduct_fields
    (η : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ)
    (hη : Measurable η) (B : ℝ) (hB : ∀ x, |η x| ≤ B)
    (s : BorelL2Sections F ζ hζ U R P H) (a : ActualChart (U := U) (H := H))
    (x : omega a) :
    sectionFields (actualBorelProduct η hη B hB s).val a x =
      (η (q a x.val) : ℂ) * sectionFields s.val a x := by
  rw [sectionFields_apply, sectionFields_apply]
  exact actualBorelProduct_coefficient η hη B hB s a ⟨_, x.property⟩

private theorem scalarCoordinate_product
    (η : CompactMultiplier (U := U) (H := H))
    (hη : Measurable η.val.val) (C : ℝ) (hC : ∀ x, |η.val.val x| ≤ C)
    (s : BorelL2Sections F ζ hζ U R P H) (a : ActualChart (U := U) (H := H))
    (x : Space (3*d F)) (hx : x ∈ coordinateDomain a) :
    scalarCoordinate (actualBorelProduct η.val.val hη C hC s) a x =
      multiplierCoordinate η a x * scalarCoordinate s a x := by
  simp only [scalarCoordinate, multiplierCoordinate, liftExtension, dite_eq_left (show (baseReindex (F := F)).symm x ∈ omega a from hx)]
  exact actualBorelProduct_fields η.val.val hη C hC s a ⟨_, hx⟩

private theorem covariantCoordinate_product
    (η : CompactMultiplier (U := U) (H := H))
    (s : BorelL2Sections F ζ hζ U R P H) (W : Family (U := U) (H := H))
    (a : ActualChart (U := U) (H := H)) (x : Space (3*d F))
    (hx : x ∈ coordinateDomain a) (j : Fin (3*d F)) :
    covariantCoordinate (productFamily η.val s W) a x j =
      multiplierCoordinate η a x * covariantCoordinate W a x j +
        cutoffPartial η a j x * scalarCoordinate s a x := by
  have hD := cutoffPartial_decode η a j x hx
  have hdecode (Z : Family (U := U) (H := H)) : covariantCoordinate Z a x j =
      decode x j (coefficient Z a ⟨(baseReindex (F := F)).symm x, hx⟩) := by
    simp only [covariantCoordinate, decode, liftExtension, dite_eq_left (show (baseReindex (F := F)).symm x ∈ omega a from hx)]
  rw [hdecode, hdecode]
  have hc : coefficient (productFamily η.val s W) a ⟨(baseReindex (F := F)).symm x, hx⟩ =
      cutoffLift η.val a ⟨_, hx⟩ • coefficient W a ⟨_, hx⟩ +
        sectionFields s.val a ⟨_, hx⟩ • cutoffDifferential η.val a ⟨_, hx⟩ := rfl
  rw [hc, decode_add_smul, ← hD]
  simp only [multiplierCoordinate, scalarCoordinate, liftExtension, dite_eq_left (show (baseReindex (F := F)).symm x ∈ omega a from hx)]
  ring

private theorem product_weakChartData
    (η : CompactMultiplier (U := U) (H := H))
    (hη : Measurable η.val.val) (C : ℝ) (hC : ∀ x, |η.val.val x| ≤ C)
    (s : BorelL2Sections F ζ hζ U R P H) (W : Family (U := U) (H := H))
    (hw : WeakChartData s W) :
    WeakChartData (actualBorelProduct η.val.val hη C hC s) (productFamily η.val s W) := by
  intro a B hB ε
  obtain ⟨h, hzero, hfirst⟩ := hw a B hB ε
  let v := multipliedSobolev B (coordinateDomain a) (coordinateDomain_isOpen a) hB
    (multiplierCoordinate η a) (smooth_cutoff_flat η a) h
  refine ⟨v, ?_, ?_⟩
  · filter_upwards [multipliedSobolev_zero B (coordinateDomain a) (coordinateDomain_isOpen a) hB
      (multiplierCoordinate η a) (smooth_cutoff_flat η a) h,
      hzero, ae_restrict_mem B.toOpens.isOpen.measurableSet] with x hv hx hmem
    rw [hv, hx, scalarCoordinate_product η hη C hC s a x (hB.2 (subset_closure hmem))]
    ring
  · intro α j hj
    have hα : α = KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex j := by
      rcases index_cases α with hα | ⟨k, hα⟩
      · simp [hα, zeroIndex] at hj
      · have hkj : j = k := by
          by_contra hn
          simp [hα, KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex, hn] at hj
        simpa [hkj] using hα
    subst α
    have hj' : ((KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex j).val j).val = 1 := by
      simp [KPContLocalEnergy.SobolevEnergyEstimates.Raw.firstIndex]
    filter_upwards [multipliedSobolev_first B (coordinateDomain a) (coordinateDomain_isOpen a) hB
        (multiplierCoordinate η a) (smooth_cutoff_flat η a) h j,
      hzero, hfirst _ j hj', ae_restrict_mem B.toOpens.isOpen.measurableSet] with x hv h0 h1 hx
    rw [hv, h0, h1, covariantCoordinate_product η s W a x (hB.2 (subset_closure hx)) j]
    dsimp [cutoffPartial]
    ring

private theorem actualBorelProduct_supported
    (η : CompactMultiplier (U := U) (H := H))
    (hη : Measurable η.val.val) (C : ℝ) (hC : ∀ x, |η.val.val x| ≤ C)
    (s : BorelL2Sections F ζ hζ U R P H) (x : KPFiniteCuspAtlas.rawXU F ζ hζ U)
    (hx : x ∉ tsupport η.val.val) :
    squaredNorm F ζ hζ U R P H (actualBorelProduct η.val.val hη C hC s).val x = 0 := by
  obtain ⟨y, rfl⟩ := KPContSectorQuotientRelationsComparison.q_surjective F ζ hζ U x
  have he : η.val.val (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U y) = 0 :=
    image_eq_zero_of_notMem_tsupport hx
  unfold squaredNorm
  change ENNReal.ofReal
    (KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H
      (S F ζ hζ U R P H ⟨_, _⟩) (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U y) ^ 2) = 0
  rw [KPContSectorSmoothFramesSupport.sectionNorm_pullback]
  change ENNReal.ofReal (‖(η.val.val (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U y) : ℂ) *
    (scalarRepresentative F ζ hζ U R P H s.val).val y‖ ^ 2) = 0
  simp [he]

theorem compactMultiplier_product_weakH1
    (η : CompactMultiplier (U := U) (H := H))
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (hweak : ActualWeakH1Loc (H := H) u) :
    ∃ v : KPContSectorClosedLpSubspace.H F ζ hζ R U,
      IsActualProduct η u v ∧ ActualWeakH1Loc (H := H) v ∧
      ∃ L : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U), IsCompact L ∧ SupportedAE (H := H) v L := by
  obtain ⟨s, W, hs, hw⟩ := hweak
  obtain ⟨C, D, hC0, hD0, hC, hD⟩ := compactMultiplier_bounded η
  have hη : Measurable η.val.val := (cutoff_continuous η.val).measurable
  let t := actualBorelProduct η.val.val hη C hC s
  let v := (sectorLineIsometry F ζ hζ U R P H).symm (mk F ζ hζ U R P H t)
  have hv : sectorLineIsometry F ζ hζ U R P H v = mk F ζ hζ U R P H t :=
    (sectorLineIsometry F ζ hζ U R P H).apply_symm_apply _
  refine ⟨v, ⟨s, t, hs, hv, ?_⟩, ⟨t, productFamily η.val s W, hv, ?_⟩,
    tsupport η.val.val, η.property, t, hv, ?_⟩
  · intro a
    exact Filter.Eventually.of_forall fun y =>
      actualBorelProduct_fields η.val.val hη C hC s a (coordinates a y)
  · exact product_weakChartData η hη C hC s W hw
  · exact Filter.Eventually.of_forall fun x hx => actualBorelProduct_supported η hη C hC s x hx

end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.WeakSections.CompactSupportSquareFiniteGradient
section






noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse.Energy
attribute [local instance 2000] KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU
open KPContActualCotangentMeasurableFamilies KPContActualSectorFormWeakLocalization
open KPContActualSectorTestDifferentialDescent KPContActualSectorChartEquivariantInputs KPContLocalNorm
open KPContCotangentOverlapRationalBranches KPContCotangentActualOverlap
open KPContActualSectorTestDifferentialDescent KPContActualCotangentChartRestriction KPContCotangentActualGenuineTwistIsotropy
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ} {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ} {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

 def first (n : ℕ) (j : Fin n) : MultiIndex n 1 :=
  ⟨fun i => if i = j then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
    simp only [apply_ite (Fin.val)]
    simp⟩

private theorem local_coordinate_integrable
    (s : KPContSectorLineL2Isometry.BorelL2Sections F ζ hζ U R P H)
    (W : Family (U := U) (H := H)) (hweak : WeakChartData s W)
    (a : KPContActualSectorSmoothTestModules.ActualChart (U := U) (H := H))
    (B : LocalBall (3 * d F)) (hB : InteriorBall a B) (j : Fin (3 * d F)) :
    Integrable (fun x => ‖covariantCoordinate W a x j‖ ^ 2) (volume.restrict B.carrier) := by
  obtain ⟨h, hz, hd⟩ := hweak a B hB 1
  have hder := hd (first (3*d F) j) j (by simp [first])
  simp only [map_one, Units.val_one, one_mul] at hder
  have hLp : MemLp (fun x => covariantCoordinate W a x j) 2 (volume.restrict B.carrier) :=
    MemLp.ae_eq hder (Lp.memLp (h.derivatives (first (3*d F) j)))
  exact memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable |>.mp hLp
end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse.Energy
namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse.Energy
open KPContActualSectorChartEquivariantInputs KPContLocalNorm
open KPContActualSectorFormWeakLocalization KPContActualCotangentMeasurableFamilies
open KPContCotangentOverlapRationalBranches KPContCotangentActualOverlap
open KPContActualSectorTestDifferentialDescent KPContActualCotangentChartRestriction KPContCotangentActualGenuineTwistIsotropy
attribute [local instance 2000] KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ} {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ} {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
private theorem coframe_decode_bound (W : Family (U := U) (H := H))
    (a : KPContActualSectorSmoothTestModules.ActualChart (U := U) (H := H))
    (x : Space (3*d F)) (C : ℝ) (hC : 1 ≤ C)
    (hb : ∀ i : Fin (d F), Real.exp (2 * ((baseReindex (F:=F)).symm x) (i,2)) ≤ C) :
    ‖KPContActualSectorTestDifferentialDescent.liftExtension a (coefficient W a)
        ((baseReindex (F:=F)).symm x)‖ ^ 2 ≤
      C * ∑ j, ‖covariantCoordinate W a x j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  conv_rhs => rw [← Equiv.sum_comp (coefficientIndex (F:=F)), Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [Fin.sum_univ_three, covariantCoordinate, Equiv.symm_apply_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_pow]
  let p := (baseReindex (F:=F)).symm x
  let v := KPContActualSectorTestDifferentialDescent.liftExtension a (coefficient W a) p
  change ‖v (i,0)‖^2 + ‖v (i,1)‖^2 + ‖v (i,2)‖^2 ≤
    C * ((Real.exp (-p (i,2)))^2 * ‖v (i,1)‖^2 +
      (Real.exp (-p (i,2)))^2 * ‖v (i,2)‖^2 + ‖v (i,0)‖^2)
  have he : Real.exp (-p (i,2)) ^ 2 = (Real.exp (2*p (i,2)))⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    ring
  rw [he]
  have hprod : 1 ≤ C * (Real.exp (2*p (i,2)))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    simpa using hb i
  nlinarith [mul_le_mul_of_nonneg_right hprod (sq_nonneg ‖v (i,1)‖),
    mul_le_mul_of_nonneg_right hprod (sq_nonneg ‖v (i,2)‖),
    mul_le_mul_of_nonneg_right hC (sq_nonneg ‖v (i,0)‖)]
private theorem local_norm_integrable
    (s : KPContSectorLineL2Isometry.BorelL2Sections F ζ hζ U R P H)
    (W : Family (U := U) (H := H)) (hweak : WeakChartData s W)
    (a : KPContActualSectorSmoothTestModules.ActualChart (U := U) (H := H))
    (B : LocalBall (3*d F)) (hB : InteriorBall a B) :
    Integrable (fun x => ‖liftExtension a (coefficient W a)
      ((baseReindex (F:=F)).symm x)‖ ^ 2) (volume.restrict B.carrier) := by
  have hm : Measurable (fun x => liftExtension a (coefficient W a)
      ((baseReindex (F:=F)).symm x)) := by
    have hg : Measurable (liftExtension a (coefficient W a)) := by
      unfold liftExtension
      exact Measurable.dite (W.property.1 a) measurable_const (KPContActualGlobalGreen.isOpen_omega_actual a).measurableSet
    exact hg.comp (baseReindex (F:=F)).symm.continuous.measurable
  have hcont : Continuous (fun x : Space (3*d F) =>
      ∑ i : Fin (d F), Real.exp (2 * ((baseReindex (F:=F)).symm x) (i,2))) := by
    fun_prop
  obtain ⟨C, hb⟩ := hB.1.exists_bound_of_continuousOn hcont.continuousOn
  let D := max 1 C
  have hD : 1 ≤ D := le_max_left _ _
  have hbound (x) (hx : x ∈ B.carrier) (i : Fin (d F)) :
      Real.exp (2 * ((baseReindex (F:=F)).symm x) (i,2)) ≤ D := by
    have hs := Finset.single_le_sum (fun j _ => le_of_lt (Real.exp_pos
      (2 * ((baseReindex (F:=F)).symm x) (j,2)))) (Finset.mem_univ i)
    have hc := hb x (subset_closure hx)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun j _ => le_of_lt (Real.exp_pos _)))] at hc
    exact hs.trans (hc.trans (le_max_right _ _))
  have hi : Integrable (fun x => D * ∑ j, ‖covariantCoordinate W a x j‖ ^ 2)
      (volume.restrict B.carrier) :=
    (integrable_finsetSum _ (fun j _ => local_coordinate_integrable s W hweak a B hB j)).const_mul D
  apply hi.mono' ((hm.norm.pow_const 2).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem B.toOpens.isOpen.measurableSet] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact coframe_decode_bound W a x D hD (hbound x hx)

private theorem ball_around
    (a : KPContActualSectorSmoothTestModules.ActualChart (U:=U) (H:=H))
    (x : Space (3*d F)) (hx : x ∈ coordinateDomain a) :
    ∃ B : LocalBall (3*d F), InteriorBall a B ∧ x ∈ B.carrier := by
  have hd : 0 < d F := by
    have hp := KPArch.complex_places_of_primitive_twelfth_root F ζ hζ
    rw [show d F = Module.finrank ℚ F / 2 from rfl, ← hp.2.1]
    exact hp.2.2
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp ((KPContActualGlobalGreen.isOpen_omega_actual a).preimage (baseReindex (F:=F)).symm.continuous) x hx
  let B : LocalBall (3*d F) := ⟨by omega, x, r/2, by linarith⟩
  refine ⟨B, ⟨?_, ?_⟩, ?_⟩
  · change IsCompact (closure (Metric.ball x (r/2)))
    rw [closure_ball x (by linarith : r/2 ≠ 0)]
    exact isCompact_closedBall _ _
  · change closure (Metric.ball x (r/2)) ⊆ coordinateDomain a
    rw [closure_ball x (by linarith : r/2 ≠ 0)]
    exact (Metric.closedBall_subset_ball (by linarith)).trans hb
  · exact Metric.mem_ball_self B.radius_pos

open KPContActualCotangentCountableShrinking KPContSectorSmoothFramesSupport
open KPCuspGenuineMonodromy KPContSectorPhaseComponentCharts
private theorem chart_around (i : Fin (H.atlas U).componentCount) (p : SymmetricSpace F) :
    ∃ C : ShrunkChart F ζ hζ U R P H, C.component = i ∧ C.center = p ∧ p ∈ C.domain := by
  let O := Classical.choice (orbifoldChart_exists F ζ hζ U R P H i p)
  letI : Finite (MulAction.stabilizer (Component F ζ hζ U R P H i) p) :=
    chart_stabilizer_finite F ζ hζ U R P H i p O
  letI := Fintype.ofFinite (MulAction.stabilizer (Component F ζ hζ U R P H i) p)
  obtain ⟨W,hWo,hpW,hWsub,hWc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := p)) O.isOpen (Set.singleton_subset_iff.mpr O.center_mem)
  let V := ⋂ g : MulAction.stabilizer (Component F ζ hζ U R P H i) p,
    (fun x : SymmetricSpace F => (g.val : KPCuspArithmetic.PGL2 F) • x) ⁻¹' W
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

end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse.Energy
namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse.Energy
open KPContActualSectorChartEquivariantInputs KPContLocalNorm
open KPContActualSectorFormWeakLocalization KPContActualCotangentMeasurableFamilies
open KPContCotangentOverlapRationalBranches KPContCotangentActualOverlap
open KPContActualSectorTestDifferentialDescent KPContActualCotangentChartRestriction
open KPContActualCotangentCountableShrinking KPContSectorSmoothFramesSupport
open KPCuspGenuineMonodromy KPContSectorPhaseComponentCharts
attribute [local instance 2000] KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ} {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ} {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
private theorem subchart_ball (a : KPContActualSectorSmoothTestModules.ActualChart (U:=U) (H:=H))
    (ha : a.center ∈ a.domain) (B : LocalBall (3*d F))
    (hB : fromActual (ζ:=ζ) (hζ:=hζ) a.center ∈ B.carrier) :
    ∃ c : KPContActualSectorSmoothTestModules.ActualChart (U:=U) (H:=H),
      c.component = a.component ∧ c.center = a.center ∧ c.center ∈ c.domain ∧
      c.domain ⊆ a.domain ∧ chart c ⊆ B.carrier := by
  letI : Finite a.Isotropy := (every_shrunkChart_properties F ζ hζ U R P H a).finite_isotropy
  letI := Fintype.ofFinite a.Isotropy
  let W := a.domain ∩ (fromActual (ζ:=ζ) (hζ:=hζ)) ⁻¹' B.carrier
  have hc : Continuous (fromActual (ζ:=ζ) (hζ:=hζ)) := by
    unfold fromActual labeledAInv
    fun_prop
  have hWo : IsOpen W := a.domain_open.inter (B.toOpens.isOpen.preimage hc)
  let V := ⋂ g : a.Isotropy,
    (fun x : SymmetricSpace F => (g.val : KPCuspArithmetic.PGL2 F) • x) ⁻¹' W
  have hVo : IsOpen V := isOpen_iInter_of_finite fun g =>
    hWo.preimage (KPCuspSiegel.continuous_action F g.val.val)
  have hVW : V ⊆ W := by
    intro x hx
    simpa using Set.mem_iInter.mp hx (1 : a.Isotropy)
  have hp : a.center ∈ V := by
    apply Set.mem_iInter.mpr
    intro g
    change g.val • a.center ∈ W
    rw [MulAction.mem_stabilizer_iff.mp g.property]
    exact ⟨ha, hB⟩
  let c : KPContActualSectorSmoothTestModules.ActualChart (U:=U) (H:=H) :=
    ⟨a.component,a.center,a.larger,V,hVo,
      a.closure_compact.of_isClosed_subset isClosed_closure (closure_mono (fun x hx => (hVW hx).1)),
      (closure_mono (fun x hx => (hVW hx).1)).trans a.closure_subset, by
        intro g
        ext x
        constructor
        · rintro ⟨y,hy,rfl⟩
          apply Set.mem_iInter.mpr
          intro h
          simpa only [Set.mem_preimage, Subgroup.coe_mul, ← mul_smul] using Set.mem_iInter.mp hy (h*g)
        · intro hx
          refine ⟨(g.val : KPCuspArithmetic.PGL2 F)⁻¹ • x,?_, smul_inv_smul _ _⟩
          apply Set.mem_iInter.mpr
          intro h
          simpa only [Set.mem_preimage, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_smul]
            using Set.mem_iInter.mp hx (h*g⁻¹)⟩
  refine ⟨c,rfl,rfl,hp,fun x hx => (hVW hx).1, ?_⟩
  intro x hx
  have hh := (hVW hx).2
  change fromActual (ζ:=ζ) (hζ:=hζ) (toActual (ζ:=ζ) (hζ:=hζ) x) ∈ B.carrier at hh
  have he : fromActual (ζ:=ζ) (hζ:=hζ) (toActual (ζ:=ζ) (hζ:=hζ) x) = x := by
    unfold fromActual toActual
    have hi : ∀ z : KPContCotangentActualOverlap.M F, labeledAInv (placeEquiv F ζ hζ) (labeledA (placeEquiv F ζ hζ) z) = z := by
      intro z
      apply PiLp.ext
      intro k
      simp [labeledAInv,labeledA]
    rw [hi,LinearIsometryEquiv.apply_symm_apply]
  rwa [he] at hh
private theorem weight_continuous (a : KPContActualSectorSmoothTestModules.ActualChart (U:=U) (H:=H)) :
    Continuous (weight a) := by
  unfold weight KPArch.volumeDensity KPArch.height toActual labeledA
  apply Continuous.const_mul
  apply continuous_finsetProd
  intro i _
  apply Continuous.pow
  apply Continuous.inv₀
  · fun_prop
  · intro x
    exact Real.exp_ne_zero _

private theorem subchart_integrable
    (s : KPContSectorLineL2Isometry.BorelL2Sections F ζ hζ U R P H)
    (W : Family (U:=U) (H:=H)) (hweak : WeakChartData s W)
    (a c : KPContActualSectorSmoothTestModules.ActualChart (U:=U) (H:=H))
    (B : LocalBall (3*d F)) (hB : InteriorBall a B)
    (hca : c.component = a.component) (hsub : c.domain ⊆ a.domain)
    (hcB : chart c ⊆ B.carrier) :
    IntegrableOn (fun x => (normSquare W x : ℝ)) c.baseDomain
      (KPContActualSectorCotangentL2.muU F ζ hζ U R P) := by
  let g := fun x => ‖liftExtension a (coefficient W a) ((baseReindex (F:=F)).symm x)‖ ^ 2
  obtain ⟨D, hb⟩ := hB.1.exists_bound_of_continuousOn (weight_continuous c).continuousOn
  have hgi : Integrable (fun x => weight c x * g x) (volume.restrict B.carrier) :=
    (local_norm_integrable s W hweak a B hB).bdd_mul
      (weight_continuous c).aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem B.toOpens.isOpen.measurableSet] with x hx
        exact hb x (subset_closure hx))
  have hgc : Integrable g (KPContActualSectorChartEquivariantInputs.measure c) := by
    unfold KPContActualSectorChartEquivariantInputs.measure KPChartL2.weightedMeasure
    apply (integrable_withDensity_iff ((weight_continuous c).measurable.ennreal_ofReal)
      (Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))).mpr
    have hi := hgi.mono_measure (Measure.restrict_mono hcB le_rfl)
    apply hi.congr
    filter_upwards [ae_restrict_mem (scalarData c).open_chart.measurableSet] with x hx
    rw [ENNReal.toReal_ofReal (show 0 ≤ weight c x from le_of_lt ((scalarData c).positive_weight x hx)), mul_comm]
  let emb := fun y : c.domain => fromActual (ζ:=ζ) (hζ:=hζ) y.val
  have hme : Measure.map emb c.liftedMeasure = KPContActualSectorChartEquivariantInputs.measure c := lifted_measure_transport (a:=c)
  have hcomp : Integrable (fun y : c.domain => g (emb y)) c.liftedMeasure := by
    change Integrable (g ∘ emb) c.liftedMeasure
    apply (integrable_map_measure (f:=emb) (g:=g) ?_ ?_).mp
    · exact hme.symm ▸ hgc
    · exact hme.symm ▸ hgc.aestronglyMeasurable
    · apply Continuous.aemeasurable
      exact (by
        have hc : Continuous (fromActual (ζ:=ζ) (hζ:=hζ)) := by
          unfold fromActual labeledAInv
          fun_prop
        exact hc.comp continuous_subtype_val)
  have hnorm : (fun y : c.domain => g (emb y)) = (fun y => (normSquare W (c.toBase y) : ℝ)) := by
    funext y
    let p := labeledAInv (placeEquiv F ζ hζ) y.val
    have hi : labeledA (placeEquiv F ζ hζ) p = y.val := by
      funext k
      simp [p,labeledA,labeledAInv]
    have hp : p ∈ omega a := by
      change labeledA (placeEquiv F ζ hζ) p ∈ a.domain
      rw [hi]
      exact hsub y.property
    have hbx : (baseReindex (F:=F)).symm (emb y) = p :=
      (baseReindex (F:=F)).symm_apply_apply p
    change ‖liftExtension a (coefficient W a) ((baseReindex (F:=F)).symm (emb y))‖^2 = _
    rw [hbx, liftExtension, dif_pos hp]
    have hq : q a p = c.toBase y := by
      change KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component)
        (KPCuspSiegel.projection F _ (labeledA (placeEquiv F ζ hζ) p)) = _
      rw [hi]
      simp only [ShrunkChart.toBase, KPContSectorPhaseComponentCharts.Component]
      rw [hca]
    rw [← hq,normSquare_chart W a ⟨p,hp⟩]
    simp
  rw [hnorm] at hcomp
  rw [IntegrableOn, ← (every_shrunkChart_properties F ζ hζ U R P H c).exact_pushforward]
  apply (integrable_map_measure ((measurable_normSquare W).coe_nnreal_real.aestronglyMeasurable)
    (every_shrunkChart_properties F ζ hζ U R P H c).measurable.aemeasurable).mpr
  exact hcomp

private theorem to_from (y : SymmetricSpace F) :
    toActual (ζ:=ζ) (hζ:=hζ) (fromActual (ζ:=ζ) (hζ:=hζ) y) = y := by
  unfold fromActual toActual
  rw [LinearIsometryEquiv.symm_apply_apply]
  funext k
  simp [labeledA,labeledAInv]

theorem weakChartData_normSquare_locallyIntegrable
    (s : KPContSectorLineL2Isometry.BorelL2Sections F ζ hζ U R P H)
    (W : Family (U:=U) (H:=H)) (hweak : WeakChartData s W) :
    LocallyIntegrable (fun x => (normSquare W x : ℝ))
      (KPContActualSectorCotangentL2.muU F ζ hζ U R P) := by
  intro x
  obtain ⟨⟨i,w⟩,rfl⟩ := (H.atlas U).components.surjective x
  obtain ⟨p,rfl⟩ := Quotient.exists_rep w
  obtain ⟨a,hai,hap,ha⟩ := chart_around (H:=H) i p
  have hac : a.center ∈ a.domain := hap.symm ▸ ha
  have hx : fromActual (ζ:=ζ) (hζ:=hζ) a.center ∈ coordinateDomain a := by
    change labeledA (placeEquiv F ζ hζ) ((baseReindex (F:=F)).symm
      (fromActual (ζ:=ζ) (hζ:=hζ) a.center)) ∈ a.domain
    change toActual (ζ:=ζ) (hζ:=hζ) (fromActual (ζ:=ζ) (hζ:=hζ) a.center) ∈ a.domain
    rw [to_from]
    exact hac
  obtain ⟨B,hB,hmem⟩ := ball_around a _ hx
  obtain ⟨c,hci,hcp,hcm,hsub,hcB⟩ := subchart_ball a hac B hmem
  have hi := subchart_integrable s W hweak a c B hB hci hsub hcB
  have hc := every_shrunkChart_properties F ζ hζ U R P H c
  refine ⟨c.baseDomain, hc.base_open.mem_nhds ?_,hi⟩
  refine ⟨⟨c.center,hcm⟩, ?_⟩
  simp only [ShrunkChart.toBase, KPCuspSiegel.projection, KPContSectorPhaseComponentCharts.Component,
    (H.atlas U).components_formula]
  rw [hci,hai,hcp,hap]

end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse.Energy

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContSectorLineL2Isometry
open KPContActualCotangentMeasurableFamilies
open KPContActualSectorFormWeakLocalization

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

theorem weakChartData_squareFinite_of_zero_off (s : BorelL2Sections F ζ hζ U R P H) (W : Family (U:=U) (H:=H))
    (hweak : WeakChartData s W) (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hK : IsCompact K)
    (hz : ∀ᵐ x ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P, x ∉ K → normSquare W x = 0) :
    squareFinite W := by
  have hlocal := Energy.weakChartData_normSquare_locallyIntegrable s W hweak
  have hi := (hlocal.locallyIntegrableOn K).integrableOn_isCompact hK
  have hInt := hi.integrable_of_ae_notMem_eq_zero (by
    filter_upwards [hz] with x hx hnot
    simp [hx hnot])
  have hf := hInt.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm] at hf
  simpa only [squareFinite, KPContActualSectorCotangentL2.muU, baseMeasure, Real.norm_of_nonneg (NNReal.coe_nonneg _)] using hf

theorem actualWeakH1Loc_compactSupport_squareFinite
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hK : IsCompact K)
    (hsupp : SupportedAE (H := H) u K) (hweak : ActualWeakH1Loc (H := H) u) :
    ∃ (s : BorelL2Sections F ζ hζ U R P H) (r : SquareFiniteFamily (U := U) (H := H)),
      sectorLineIsometry F ζ hζ U R P H u = mk F ζ hζ U R P H s ∧
      WeakChartData s r.val := by
  obtain ⟨s, W, hs, hW⟩ := hweak
  obtain ⟨t, ht, hsupport⟩ := hsupp
  have hst : mk F ζ hζ U R P H s = mk F ζ hζ U R P H t := hs.symm.trans ht
  have hWt : WeakChartData t W := by
    intro a B hB ε
    obtain ⟨h, hzero, hder⟩ := hW a B hB ε
    refine ⟨h, hzero.trans ?_, hder⟩
    have he := KPContActualSectorCoordinateNullEquivalence.scalar_ae_of_mk_eq
      s t hst a B hB
    filter_upwards [he] with x hx
    exact congrArg (fun z => (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * z) hx
  have hz := weakChartData_zero_off_closed t W hWt K hK.isClosed hsupport
  exact ⟨t, ⟨W, weakChartData_squareFinite_of_zero_off t W hWt K hK hz⟩, ht, hWt⟩

end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.WeakSections.FlatTestsAndGraphCauchyBounds
section






noncomputable section
open scoped Classical NumberField ContDiff
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContActualSectorChartEquivariantInputs KPContCotangentOverlapRationalBranches
open KPContCotangentActualOverlap KPContCotangentActualGenuineTwistIsotropy KPCompactInteriorH1

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

theorem smoothChartTest_of_flat
    (a : ActualChart (U := U) (H := H))
    (h : KPCompactInteriorH1.E (3 * d F) → V 1) (hsm : ContDiff ℝ ∞ h)
    (hcompact : HasCompactSupport h) (hs : tsupport h ⊆ chart a)
    (he : ∀ γ x, x ∈ chart a → h (action a γ x) = scalarCocycle a γ x (h x)) :
    ∃ τ : localScalarTests a,
      (∀ x : omega a, τ.val x = (h (baseReindex x.val)) 0) ∧
      (∀ x : KPCompactInteriorH1.E (3 * d F),
        liftExtension a τ.val ((baseReindex (F := F)).symm x) = (h x) 0) ∧
      HasCompactSupport (liftExtension a τ.val) ∧
      tsupport (liftExtension a τ.val) ⊆ omega a := by
  let g : KPContCotangentActualOverlap.M F → ℂ := fun x => (h (baseReindex x)) 0
  let f : omega a → ℂ := fun x => g x.val
  have hg : ContDiff ℝ ∞ g := by
    exact (((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ).contDiff).comp
      (hsm.comp (baseReindex (F := F)).contDiff)
  have hts : tsupport g ⊆ (baseReindex (F := F)) ⁻¹' tsupport h := by
    apply closure_minimal _ ((isClosed_tsupport h).preimage (baseReindex (F := F)).continuous)
    intro x hx
    apply subset_tsupport
    intro hz
    exact hx (by simp [g, hz])
  have hgc : HasCompactSupport g := by
    apply (hcompact.image (baseReindex (F := F)).symm.continuous).of_isClosed_subset
      (isClosed_tsupport g)
    intro x hx
    exact ⟨baseReindex x, hts hx, (baseReindex (F := F)).symm_apply_apply x⟩
  have hgs : tsupport g ⊆ omega a := by
    intro x hx
    have hh := hs (hts hx)
    change (baseReindex (F := F)).symm (baseReindex x) ∈ omega a at hh
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hh
  have hgf : liftExtension a f = g := by
    funext x
    by_cases hx : x ∈ omega a
    · simp [liftExtension, hx, f]
    · have hz : g x = 0 := image_eq_zero_of_notMem_tsupport (fun hh => hx (hgs hh))
      simp [liftExtension, hx, hz]
  have hq : Continuous (q a) := by
    exact continuous_quot_mk.comp
      (KPContActualGlobalGreen.continuous_labeledA_actual.prodMk continuous_const)
  have hqK := hgc.image hq
  have hlocal : localSupport a f ⊆ q a '' tsupport g := by
    apply closure_minimal _ hqK.isClosed
    rintro y ⟨x, ⟨hx, hn⟩, rfl⟩
    exact ⟨x, subset_tsupport g hn, rfl⟩
  have hlocal_chart : localSupport a f ⊆ a.baseDomain := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hlocal hy
    refine ⟨⟨labeledA (placeEquiv F ζ hζ) x, hgs hx⟩, ?_⟩
    rfl
  have hfe : ScalarEquivariant a f := by
    intro γ x hx
    have hx' : baseReindex x ∈ chart a := by
      change (baseReindex (F := F)).symm (baseReindex x) ∈ omega a
      simpa using hx
    have hh := congrArg (fun v : V 1 => v 0) (he γ (baseReindex x) hx')
    have hphase : (isotropyArrow a γ).phase x =
        (KPCuspGenuineMonodromy.chi F ζ hζ γ.val.2 : ℂ) := by
      simp [Arrow.phase, isotropyArrow, isotropyChart]
    dsimp only [f, g]
    rw [hphase]
    change (h (baseReindex ((isotropyArrow a γ).psi
      ((baseReindex (F := F)).symm (baseReindex x))))) 0 =
      (KPCuspGenuineMonodromy.chi F ζ hζ γ.val.2 : ℂ) * (h (baseReindex x)) 0 at hh
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hh
  refine ⟨⟨f, ⟨⟨g, hg.contDiffOn, fun _ => rfl⟩, hfe,
    hqK.of_isClosed_subset isClosed_closure hlocal, hlocal_chart⟩⟩,
    fun _ => rfl, ?_, ?_, ?_⟩
  · intro x
    rw [hgf]
    simp [g]
  · rwa [hgf]
  · rwa [hgf]

end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

namespace DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContActualSectorChartEquivariantInputs KPContCotangentActualOverlap
open KPContActualSectorTestEmbeddings KPContLocalNorm KPContCotangentOverlapRationalBranches

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

end DedekindZetaZeroFree.KPContActualSectorCompactWeakFormConverse

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.SharpTruncation.CuspFramesAndIntrinsicTruncation
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.KPMsGreenFlux.ActualFrames
open KPMsGreenFlux
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

private theorem archProjection_compare (g : Cover F ζ hζ) (w : NumberField.InfinitePlace F) :
    PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g w =
      Matrix.ProjGenLinGroup.map
        (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom
        (KPCuspGenuineMonodromy.archProjection F ζ hζ g w) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective
    (KPAdelicCoverRestrictedProduct.splitScalarSubgroup F ζ hζ) g
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _
      (KPAdelicCoverRestrictedProduct.projection F ζ hζ g)) =
    Matrix.ProjGenLinGroup.map _ (Matrix.ProjGenLinGroup.mk
      (KPAdelicCoverRestrictedProduct.matrixEval F (Sum.inl w)
        (KPAdelicCoverRestrictedProduct.projection F ζ hζ g)))
  rw [Matrix.ProjGenLinGroup.map_mk, Matrix.GeneralLinearGroup.map_comp]
  rfl

private theorem projective_equiv_injective {K L : Type} [Field K] [Field L]
    (e : K ≃+* L) : Function.Injective (Matrix.ProjGenLinGroup.map (n := Fin 2) e.toRingHom) := by
  intro x y h
  have h' := congrArg (Matrix.ProjGenLinGroup.map e.symm.toRingHom) h
  simp only [← MonoidHom.comp_apply, ← Matrix.ProjGenLinGroup.map_comp] at h'
  simpa using h'

private theorem complex_kernel_mem {g : Cover F ζ hζ}
    (hg : PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g = 1) :
    g ∈ KPFiniteCuspAtlas.FiniteCover F ζ hζ := by
  rw [MonoidHom.mem_ker]
  funext w
  apply projective_equiv_injective
    (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w))
  rw [← archProjection_compare g w, hg]
  exact (map_one _).symm

 theorem finiteSubgroup_eq :
    PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ = KPFiniteCuspAtlas.FiniteCover F ζ hζ := by
  obtain ⟨e, he, hi, hs, hker, hrest⟩ :=
    PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  rw [← hker]
  ext g
  constructor
  · intro hg
    exact complex_kernel_mem hg
  · intro hg
    rw [MonoidHom.mem_ker]
    funext w
    rw [archProjection_compare g w]
    have h : KPCuspGenuineMonodromy.archProjection F ζ hζ g = 1 := hg
    rw [h]
    exact map_one _

end DedekindZetaZeroFree.KPMsGreenFlux.ActualFrames

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.Casimir.RadialCovector
section






noncomputable section
open scoped Classical NumberField Topology BigOperators
namespace DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

def normalRadial (c g : Cover F ζ hζ) : ℝ :=
  Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) *
    KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (fun i => KPArch.action
        (KPSmoothLocalQuotientCharts.archProjection F ζ hζ (c⁻¹ * g)
          (KPCusp.complexPlace F i)).out (0,0)))

def normalRadialJet (c : Cover F ζ hζ) (w : NumberField.InfinitePlace F)
    (l : Fin 6) (g : Cover F ζ hζ) : ℝ :=
  deriv (fun t : ℝ => normalRadial c
    (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (KPSmoothActualFlowData.flow F (w,l) t))) 0

end DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.Casimir.BottomRowRadialContraction
section






noncomputable section
open scoped Classical NumberField Topology BigOperators
namespace DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

section JetCalculus

 def bottomRowJet (c d : ℂ) (r : ℝ) : Fin 6 → ℝ :=
  ![-4 * r * (Complex.normSq c - Complex.normSq d) / (Complex.normSq c + Complex.normSq d),
    0,
    -4 * r * (c * star d).re / (Complex.normSq c + Complex.normSq d),
    4 * r * (c * star d).im / (Complex.normSq c + Complex.normSq d),
    -4 * r * (c * star d).re / (Complex.normSq c + Complex.normSq d),
    -4 * r * (c * star d).im / (Complex.normSq c + Complex.normSq d)]

 theorem normSq_hasDerivAt {z : ℝ → ℂ} {v : ℂ} {t : ℝ} (hz : HasDerivAt z v t) :
    HasDerivAt (fun s => Complex.normSq (z s)) (2 * (v * star (z t)).re) t := by
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hz
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hz
  have h := (hre.mul hre).add (him.mul him)
  convert h using 1
  · ext s; simp [Complex.normSq_apply]
  · simp [Complex.mul_re, Complex.star_def]; ring

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
 theorem matrix_path_components (g X : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ i j, HasDerivAt (fun t : ℝ => (g * NormedSpace.exp ((t : ℂ) • X)) i j)
      ((g * X) i j) 0 := by
  letI : @CompleteSpace (Matrix (Fin 2) (Fin 2) ℂ)
      (inferInstance : NormedRing (Matrix (Fin 2) (Fin 2) ℂ)).toUniformSpace := by
    change CompleteSpace (Fin 2 → Fin 2 → ℂ)
    infer_instance
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  simp only [Complex.ofReal_zero, RCLike.ofReal_zero, zero_smul,
    NormedSpace.exp_zero, one_mul, RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
  have hmat := h.const_mul g
  intro i j
  have hi := (ContinuousLinearMap.proj i : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Fin 2 → ℂ).hasFDerivAt.comp_hasDerivAt 0 hmat
  have hj := (ContinuousLinearMap.proj j : (Fin 2 → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt 0 hi
  exact hj

 def matrixHeightSquared (g : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  Complex.normSq g.det / (Complex.normSq (g 1 0) + Complex.normSq (g 1 1))^2

open scoped Matrix.Norms.Operator in
private theorem matrix_det_basis_jet (g : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 6) :
    HasDerivAt (fun t : ℝ => (g * NormedSpace.exp ((t : ℂ) •
      KPSmoothActualFlowData.basisMatrix j)).det) 0 0 := by
  have h := matrix_path_components g (KPSmoothActualFlowData.basisMatrix j)
  have hd := ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, mul_one] at hd
  convert hd using 1
  · ext t; simp only [Matrix.det_fin_two, Pi.sub_apply, Pi.mul_apply]
  · fin_cases j <;> simp [KPSmoothActualFlowData.basisMatrix,
      KPSmoothActualFlowData.sl2Matrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

open scoped Matrix.Norms.Operator in
 theorem matrix_bottom_basis_jet (g : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 6) :
    HasDerivAt (fun t : ℝ => Complex.normSq ((g * NormedSpace.exp ((t : ℂ) •
      KPSmoothActualFlowData.basisMatrix j)) 1 0) +
      Complex.normSq ((g * NormedSpace.exp ((t : ℂ) •
      KPSmoothActualFlowData.basisMatrix j)) 1 1))
    (![2 * (Complex.normSq (g 1 0) - Complex.normSq (g 1 1)), 0,
      2 * (g 1 0 * star (g 1 1)).re, -2 * (g 1 0 * star (g 1 1)).im,
      2 * (g 1 0 * star (g 1 1)).re, 2 * (g 1 0 * star (g 1 1)).im] j) 0 := by
  have h := matrix_path_components g (KPSmoothActualFlowData.basisMatrix j)
  have hd := (normSq_hasDerivAt (h 1 0)).add (normSq_hasDerivAt (h 1 1))
  simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, mul_one] at hd
  convert hd using 1
  fin_cases j <;> simp [KPSmoothActualFlowData.basisMatrix,
    KPSmoothActualFlowData.sl2Matrix, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.star_def] <;> ring

open scoped Matrix.Norms.Operator in
 theorem matrix_height_squared_basis_jet (g : Matrix (Fin 2) (Fin 2) ℂ)
    (hbot : Complex.normSq (g 1 0) + Complex.normSq (g 1 1) ≠ 0) (j : Fin 6) :
    HasDerivAt (fun t : ℝ => matrixHeightSquared
      (g * NormedSpace.exp ((t : ℂ) • KPSmoothActualFlowData.basisMatrix j)))
      (bottomRowJet (g 1 0) (g 1 1) (matrixHeightSquared g) j) 0 := by
  have hdet := normSq_hasDerivAt (matrix_det_basis_jet g j)
  have hden := matrix_bottom_basis_jet g j
  have hd := hdet.div (hden.pow 2) (by simpa using pow_ne_zero 2 hbot)
  simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, mul_one,
    zero_mul, Complex.zero_re, mul_zero, zero_sub] at hd
  convert hd using 1
  · rfl
  · fin_cases j <;> simp [bottomRowJet, matrixHeightSquared] <;> field_simp <;> ring

 theorem gl_bottom_nonzero (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    Complex.normSq (g 1 0) + Complex.normSq (g 1 1) ≠ 0 := by
  have hp := KPArch.actionDenominator_pos g (0,0)
  simpa [KPArch.actionDenominator, KPArch.height, Complex.sq_norm, add_comm] using ne_of_gt hp

 theorem matrix_height_squared_action (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    matrixHeightSquared g = Real.exp (2 * (KPArch.action g (0,0)).2) := by
  rw [two_mul, Real.exp_add, ← pow_two]
  change matrixHeightSquared g = (KPArch.height (KPArch.action g (0,0)))^2
  rw [KPArch.action_height]
  simp [matrixHeightSquared, KPArch.height, div_pow, Complex.sq_norm, add_comm]

private theorem matrix_height_squared_scalar (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (u : ℂˣ) :
    matrixHeightSquared ((g * Matrix.GeneralLinearGroup.scalar (Fin 2) u : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = matrixHeightSquared g := by
  rw [matrix_height_squared_action, matrix_height_squared_action,
    (KPArch.action_laws g (Matrix.GeneralLinearGroup.scalar (Fin 2) u) (0,0)).2,
    KPArch.scalar_action]

private theorem matrix_height_squared_pgl_out (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    matrixHeightSquared (Matrix.ProjGenLinGroup.mk g).out = matrixHeightSquared g := by
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp
    (show Matrix.ProjGenLinGroup.mk g = Matrix.ProjGenLinGroup.mk (Matrix.ProjGenLinGroup.mk g).out from
      (Quotient.out_eq _).symm)
  rw [← hu, matrix_height_squared_scalar]

 def pglHeightSquared (g : Matrix.ProjGenLinGroup (Fin 2) ℂ) : ℝ :=
  Real.exp (2 * (KPArch.action g.out (0,0)).2)

open scoped Matrix.Norms.Operator in
private theorem pgl_height_squared_basis_jet (g : Matrix.ProjGenLinGroup (Fin 2) ℂ) (j : Fin 6) :
    HasDerivAt (fun t : ℝ => pglHeightSquared (g *
      Matrix.ProjGenLinGroup.mk (KPSmoothActualFlowData.matrixExponential ((t : ℂ) •
        KPSmoothActualFlowData.basisMatrix j))))
      (bottomRowJet (g.out 1 0) (g.out 1 1) (pglHeightSquared g) j) 0 := by
  have h := matrix_height_squared_basis_jet (g.out : Matrix (Fin 2) (Fin 2) ℂ)
    (gl_bottom_nonzero g.out) j
  have heq : (fun t : ℝ => pglHeightSquared (g *
      Matrix.ProjGenLinGroup.mk (KPSmoothActualFlowData.matrixExponential ((t : ℂ) •
        KPSmoothActualFlowData.basisMatrix j)))) =
      (fun t : ℝ => matrixHeightSquared ((g.out : Matrix (Fin 2) (Fin 2) ℂ) *
        NormedSpace.exp ((t : ℂ) • KPSmoothActualFlowData.basisMatrix j))) := by
    funext t
    rw [pglHeightSquared, ← matrix_height_squared_action]
    have ho : Matrix.ProjGenLinGroup.mk g.out = g := Quotient.out_eq g
    conv_lhs => rw [← ho, ← map_mul, matrix_height_squared_pgl_out]
    rfl
  rw [heq]
  simpa [pglHeightSquared, ← matrix_height_squared_action] using h

variable (F : Type) [Field F] [NumberField F]
 def globalPglHeightSquared (g : KPSmoothActualFlowData.GInfinity F) : ℝ :=
  ∏ w, pglHeightSquared (g w)

open scoped Matrix.Norms.Operator in
 theorem flow_apply (w v : NumberField.InfinitePlace F) (j : Fin 6) (t : ℝ) :
    KPSmoothActualFlowData.flow F (w,j) t v =
      if v = w then Matrix.ProjGenLinGroup.mk
        (KPSmoothActualFlowData.matrixExponential ((t : ℂ) • KPSmoothActualFlowData.basisMatrix j))
      else 1 := by
  unfold KPSmoothActualFlowData.flow KPSmoothActualFlowData.exponential
  by_cases hv : v = w
  · simp only [hv, ↓reduceIte]
    congr 2
    ext a b
    fin_cases a <;> fin_cases b <;> fin_cases j <;>
      simp [KPSmoothActualFlowData.sl2Matrix, KPSmoothActualFlowData.basisMatrix,
        Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul] <;> ring
  · simp only [hv, ↓reduceIte]
    have hz : KPSmoothActualFlowData.sl2Matrix (fun i => if (v,i) = (w,j) then t else 0) = 0 := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [KPSmoothActualFlowData.sl2Matrix, hv]
    rw [hz]
    have hunit : KPSmoothActualFlowData.matrixExponential (0 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      apply Units.ext
      change NormedSpace.exp (0 : Matrix (Fin 2) (Fin 2) ℂ) = 1
      exact NormedSpace.exp_zero
    rw [hunit, map_one]

private theorem bottomRowJet_mul (c d : ℂ) (r s : ℝ) (j : Fin 6) :
    bottomRowJet c d (r * s) j = r * bottomRowJet c d s j := by
  fin_cases j <;> simp [bottomRowJet] <;> ring

open scoped Matrix.Norms.Operator in
private theorem global_height_squared_basis_jet (g : KPSmoothActualFlowData.GInfinity F)
    (w : NumberField.InfinitePlace F) (j : Fin 6) :
    HasDerivAt (fun t : ℝ => globalPglHeightSquared F (g * KPSmoothActualFlowData.flow F (w,j) t))
      (bottomRowJet ((g w).out 1 0) ((g w).out 1 1) (globalPglHeightSquared F g) j) 0 := by
  let C := ∏ v ∈ Finset.univ.erase w, pglHeightSquared (g v)
  have heq : (fun t : ℝ => globalPglHeightSquared F (g * KPSmoothActualFlowData.flow F (w,j) t)) =
      (fun t : ℝ => C * pglHeightSquared (g w * Matrix.ProjGenLinGroup.mk
        (KPSmoothActualFlowData.matrixExponential ((t : ℂ) • KPSmoothActualFlowData.basisMatrix j)))) := by
    funext t
    rw [globalPglHeightSquared, ← Finset.prod_erase_mul _ _ (Finset.mem_univ w)]
    congr 1
    · apply Finset.prod_congr rfl
      intro v hv
      simp only [Pi.mul_apply, flow_apply, (Finset.mem_erase.mp hv).1, ↓reduceIte, mul_one]
    · simp only [Pi.mul_apply, flow_apply, ↓reduceIte]
  rw [heq]
  have h := (pgl_height_squared_basis_jet (g w) j).const_mul C
  convert h using 1
  rw [globalPglHeightSquared, ← Finset.prod_erase_mul _ _ (Finset.mem_univ w)]
  exact bottomRowJet_mul _ _ _ _ _

variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 theorem projection_insertion (g : KPSmoothActualFlowData.GInfinity F) :
    KPSmoothLocalQuotientCharts.archProjection F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ g) = g := by
  exact PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion F ζ hζ g

 def upstairsHeightSquared (q : Cover F ζ hζ) : ℝ :=
  globalPglHeightSquared F (KPSmoothLocalQuotientCharts.archProjection F ζ hζ q)

open scoped Matrix.Norms.Operator in
private theorem upstairs_height_squared_basis_jet (c g : Cover F ζ hζ)
    (w : NumberField.InfinitePlace F) (j : Fin 6) :
    HasDerivAt (fun t : ℝ => upstairsHeightSquared F ζ hζ
      (c⁻¹ * (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (KPSmoothActualFlowData.flow F (w,j) t))))
      (bottomRowJet ((KPSmoothLocalQuotientCharts.archProjection F ζ hζ (c⁻¹ * g) w).out 1 0)
        ((KPSmoothLocalQuotientCharts.archProjection F ζ hζ (c⁻¹ * g) w).out 1 1)
        (upstairsHeightSquared F ζ hζ (c⁻¹ * g)) j) 0 := by
  simpa only [upstairsHeightSquared, ← mul_assoc, map_mul, projection_insertion] using
    global_height_squared_basis_jet F (KPSmoothLocalQuotientCharts.archProjection F ζ hζ (c⁻¹ * g)) w j

private theorem global_height_literal (ζ₀ : F) (hζ₀ : IsPrimitiveRoot ζ₀ 12) (g : KPSmoothActualFlowData.GInfinity F) :
    globalPglHeightSquared F g =
      Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) *
        KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
          (fun i => KPArch.action (g (KPCusp.complexPlace F i)).out (0,0))) := by
  have hd := (KPArch.complex_places_of_primitive_twelfth_root F ζ₀ hζ₀).2.2
  have hdn : (KPCuspLogShape.dimension F : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hd
  unfold globalPglHeightSquared pglHeightSquared KPCuspLogShape.meanHeight
  rw [← Real.exp_sum, ← Finset.mul_sum]
  congr 1
  let he : NumberField.InfinitePlace F ≃ Fin (KPCuspLogShape.dimension F) :=
    { toFun := fun w => Fintype.equivFin {w : NumberField.InfinitePlace F // w.IsComplex}
        ⟨w, KPHilbert.infinite_isComplex F ζ₀ hζ₀ w⟩
      invFun := KPCusp.complexPlace F
      left_inv := by intro w; exact congrArg Subtype.val (Equiv.symm_apply_apply _ _)
      right_inv := by
        intro i
        exact (Fintype.equivFin {w : NumberField.InfinitePlace F // w.IsComplex}).apply_symm_apply i }
  have hs : (∑ w : NumberField.InfinitePlace F, (KPArch.action (g w).out (0,0)).2) =
      ∑ i : Fin (KPCuspLogShape.dimension F), (KPArch.action (g (KPCusp.complexPlace F i)).out (0,0)).2 := by
    change (∑ w, (KPArch.action (g w).out (0,0)).2) =
      ∑ i, (KPArch.action (g (he.symm i)).out (0,0)).2
    exact (Equiv.sum_comp he.symm (fun w => (KPArch.action (g w).out (0,0)).2)).symm
  rw [hs]
  field_simp

end JetCalculus

private theorem normalRadial_eq_upstairs (c a : Cover F ζ hζ) :
    normalRadial c a = upstairsHeightSquared F ζ hζ (c⁻¹ * a) := by
  unfold normalRadial upstairsHeightSquared
  exact (global_height_literal F ζ hζ
    (KPSmoothLocalQuotientCharts.archProjection F ζ hζ (c⁻¹ * a))).symm

 theorem normalRadialJet_eq_bottomRowJet (c g : Cover F ζ hζ)
    (w : NumberField.InfinitePlace F) (l : Fin 6) :
    normalRadialJet c w l g =
      bottomRowJet ((KPSmoothLocalQuotientCharts.archProjection F ζ hζ (c⁻¹ * g) w).out 1 0)
        ((KPSmoothLocalQuotientCharts.archProjection F ζ hζ (c⁻¹ * g) w).out 1 1)
        (normalRadial c g) l := by
  unfold normalRadialJet
  have hfun : (fun t : ℝ => normalRadial c (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (KPSmoothActualFlowData.flow F (w,l) t))) =
      (fun t : ℝ => upstairsHeightSquared F ζ hζ
        (c⁻¹ * (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (KPSmoothActualFlowData.flow F (w,l) t)))) := by
    funext t
    rw [normalRadial_eq_upstairs]
  rw [hfun, (upstairs_height_squared_basis_jet F ζ hζ c g w l).deriv,
    ← normalRadial_eq_upstairs]

end DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.Casimir.NormalPrincipalCoefficient
section






section
noncomputable section
open scoped Classical NumberField Topology BigOperators
namespace DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

private theorem action_out_mk (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    KPArch.action (Matrix.ProjGenLinGroup.mk g).out (0,0) = KPArch.action g (0,0) := by
  have helper (a b : Matrix.GeneralLinearGroup (Fin 2) ℂ)
      (h : Matrix.ProjGenLinGroup.mk a = Matrix.ProjGenLinGroup.mk b) :
      KPArch.action a (0,0) = KPArch.action b (0,0) := by
    obtain ⟨u, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
    rw [(KPArch.action_laws a (Matrix.GeneralLinearGroup.scalar (Fin 2) u) (0,0)).2,
      KPArch.scalar_action]
  exact helper _ g (Quotient.out_eq _)

 def heightSq (g : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  Complex.normSq g.det / (Complex.normSq (g 1 0) + Complex.normSq (g 1 1))^2

private theorem heightSq_action (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    Real.exp (2 * (KPArch.action g (0,0)).2) = heightSq g.val := by
  rw [two_mul, Real.exp_add, ← pow_two]
  change (KPArch.height (KPArch.action g (0,0)))^2 = heightSq g.val
  rw [KPArch.action_height]
  simp [heightSq, KPArch.height, div_pow, Complex.sq_norm, add_comm]

private theorem normSq_differentiable {z : ℝ → ℂ} (hz : DifferentiableAt ℝ z 0) :
    DifferentiableAt ℝ (fun t => Complex.normSq (z t)) 0 := by
  have hre := Complex.reCLM.differentiableAt.comp 0 hz
  have him := Complex.imCLM.differentiableAt.comp 0 hz
  convert (hre.mul hre).add (him.mul him) using 1
  ext t
  simp [Complex.normSq_apply]

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
private theorem matrix_components_differentiable (g X : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ i j, DifferentiableAt ℝ (fun t : ℝ =>
      (g * NormedSpace.exp ((t : ℂ) • X)) i j) 0 := by
  letI : @CompleteSpace (Matrix (Fin 2) (Fin 2) ℂ)
      (inferInstance : NormedRing (Matrix (Fin 2) (Fin 2) ℂ)).toUniformSpace := by
    change CompleteSpace (Fin 2 → Fin 2 → ℂ)
    infer_instance
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  simp only [zero_smul, NormedSpace.exp_zero, one_mul,
    RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
  have hmat := (h.const_mul g).differentiableAt
  intro i j
  exact (ContinuousLinearMap.proj j : (Fin 2 → ℂ) →L[ℝ] ℂ).differentiableAt.comp 0
    ((ContinuousLinearMap.proj i : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Fin 2 → ℂ).differentiableAt.comp 0 hmat)

open scoped Matrix.Norms.Operator in
private theorem heightSq_differentiable (g : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    DifferentiableAt ℝ (fun t : ℝ => heightSq
      (g.val * NormedSpace.exp ((t : ℂ) • X))) 0 := by
  have h := matrix_components_differentiable g.val X
  have hdet : DifferentiableAt ℝ (fun t : ℝ =>
      (g.val * NormedSpace.exp ((t : ℂ) • X)).det) 0 := by
    convert ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0)) using 1
    ext t
    simp only [Matrix.det_fin_two, Pi.sub_apply, Pi.mul_apply]
  have hden := (normSq_differentiable (h 1 0)).add (normSq_differentiable (h 1 1))
  apply (normSq_differentiable hdet).div (hden.pow 2)
  have hp := KPArch.actionDenominator_pos g (0,0)
  have hbot : Complex.normSq (g 1 0) + Complex.normSq (g 1 1) ≠ 0 := by
    simpa [KPArch.actionDenominator, KPArch.height, Complex.sq_norm, add_comm] using ne_of_gt hp
  simpa using pow_ne_zero 2 hbot

open scoped Matrix.Norms.Operator in
private theorem local_height_differentiable (g : Matrix.ProjGenLinGroup (Fin 2) ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    DifferentiableAt ℝ (fun t : ℝ => Real.exp (2 * (KPArch.action
      (g * Matrix.ProjGenLinGroup.mk (KPSmoothActualFlowData.matrixExponential
        ((t : ℂ) • X))).out (0,0)).2)) 0 := by
  have he (t : ℝ) : Real.exp (2 * (KPArch.action
      (g * Matrix.ProjGenLinGroup.mk (KPSmoothActualFlowData.matrixExponential
        ((t : ℂ) • X))).out (0,0)).2) =
      heightSq (g.out.val * NormedSpace.exp ((t : ℂ) • X)) := by
    have ho : Matrix.ProjGenLinGroup.mk g.out = g := Quotient.out_eq g
    have hm : g * Matrix.ProjGenLinGroup.mk (KPSmoothActualFlowData.matrixExponential
        ((t : ℂ) • X)) = Matrix.ProjGenLinGroup.mk
        (g.out * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X)) := by
      exact (congrArg (fun q => q * Matrix.ProjGenLinGroup.mk
        (KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X))) ho).symm.trans
        ((Matrix.ProjGenLinGroup.mk (n := Fin 2) (R := ℂ)).map_mul _ _).symm
    rw [hm, action_out_mk, heightSq_action]
    rfl
  simp_rw [he]
  exact heightSq_differentiable g.out X

private theorem normalRadial_product (c g : Cover F ζ hζ)
    (hd : KPCuspLogShape.dimension F ≠ 0) :
    normalRadial c g = ∏ i : Fin (KPCuspLogShape.dimension F),
      Real.exp (2 * (KPArch.action
        (KPSmoothLocalQuotientCharts.archProjection F ζ hζ (c⁻¹ * g)
          (KPCusp.complexPlace F i)).out (0,0)).2) := by
  have hdr : (KPCuspLogShape.dimension F : ℝ) ≠ 0 := by exact_mod_cast hd
  unfold normalRadial KPCuspLogShape.meanHeight
  rw [show 2 * (KPCuspLogShape.dimension F : ℝ) *
      ((∑ i, (KPArch.action
        (KPSmoothLocalQuotientCharts.archProjection F ζ hζ (c⁻¹ * g)
          (KPCusp.complexPlace F i)).out (0,0)).2) / (KPCuspLogShape.dimension F : ℝ)) =
      ∑ i, 2 * (KPArch.action
        (KPSmoothLocalQuotientCharts.archProjection F ζ hζ (c⁻¹ * g)
          (KPCusp.complexPlace F i)).out (0,0)).2 by
    rw [← Finset.mul_sum]; field_simp]
  exact Real.exp_sum _ _

theorem normalRadial_hasDerivAt (c g : Cover F ζ hζ)
    (w : NumberField.InfinitePlace F) (l : Fin 6) :
    HasDerivAt (fun t : ℝ => normalRadial c
      (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (KPSmoothActualFlowData.flow F (w,l) t))) (normalRadialJet c w l g) 0 := by
  apply DifferentiableAt.hasDerivAt
  by_cases hd : KPCuspLogShape.dimension F = 0
  · simp only [normalRadial, hd, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero]
    exact differentiableAt_const 1
  · simp_rw [normalRadial_product _ _ hd]
    apply DifferentiableAt.fun_finsetProd
    intro i hi
    have he (t : ℝ) : KPSmoothLocalQuotientCharts.archProjection F ζ hζ
        (c⁻¹ * (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (KPSmoothActualFlowData.flow F (w,l) t))) (KPCusp.complexPlace F i) =
        KPSmoothLocalQuotientCharts.archProjection F ζ hζ (c⁻¹ * g) (KPCusp.complexPlace F i) *
          KPSmoothActualFlowData.flow F (w,l) t (KPCusp.complexPlace F i) := by
      rw [← mul_assoc, map_mul]
      rw [show KPSmoothLocalQuotientCharts.archProjection F ζ hζ
          (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F (w,l) t)) =
          KPSmoothActualFlowData.flow F (w,l) t from
        PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion F ζ hζ _]
      rfl
    simp_rw [he, flow_apply]
    by_cases hv : KPCusp.complexPlace F i = w
    · simp only [hv, ↓reduceIte]
      exact local_height_differentiable _ _
    · simp only [hv, ↓reduceIte, mul_one]
      exact differentiableAt_const _

end DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient

end

end

section
noncomputable section
open scoped Classical NumberField Topology BigOperators
namespace DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}

 theorem action_out (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (z : KPArch.H3) :
    KPArch.action (Matrix.ProjGenLinGroup.mk g).out z = KPArch.action g z := by
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp (Quotient.out_eq (Matrix.ProjGenLinGroup.mk g))
  conv_rhs => rw [← hu]
  rw [(KPArch.action_laws _ (Matrix.GeneralLinearGroup.scalar (Fin 2) u) z).2,
    KPArch.scalar_action]

 theorem su_origin (k : KPCplxCharacterHaar.ComplexSU2) :
    KPArch.action (KPCplxCharacterHaar.complexSU2Embedding k) (0,0) = (0,0) := by
  have hm := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1
  have h01 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 1) hm
  have h11 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 1 1) hm
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply,
    Fin.reduceEq, if_false, if_true] at h01 h11
  have hn : ‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 +
      ‖(k : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2 = 1 := by
    change _ * (starRingEnd ℂ) _ + _ * (starRingEnd ℂ) _ = 1 at h11
    simpa only [Complex.mul_conj, Complex.add_re, Complex.ofReal_re, Complex.one_re,
      Complex.normSq_eq_norm_sq] using congrArg Complex.re h11
  have hd := (Matrix.mem_specialUnitaryGroup_iff.mp k.property).2
  apply Prod.ext <;>
    simp [KPArch.action, KPArch.actionDenominator, KPArch.height,
      KPCplxCharacterHaar.complexSU2Embedding, hd, add_comm, hn, h01]
  exact h01

 theorem finite_projection (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    KPSmoothLocalQuotientCharts.archProjection F ζ hζ c.val = 1 := by
  have hc := c.property
  change KPCuspGenuineMonodromy.archProjection F ζ hζ c.val = 1 at hc
  have he (g : Cover F ζ hζ) (w : NumberField.InfinitePlace F) :
      KPSmoothLocalQuotientCharts.archProjection F ζ hζ g w =
      Matrix.ProjGenLinGroup.map
        (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom
        (KPCuspGenuineMonodromy.archProjection F ζ hζ g w) := by
    induction g using Quotient.inductionOn with
    | h g => rfl
  funext w
  rw [he, hc]
  exact map_one _

 theorem balanced_height (p : KPCuspCharts.Cross F) (k : K F) (r : ℝ)
    (i : Fin (KPCuspLogShape.dimension F)) :
    (KPArch.action ((balancedArch (ζ := ζ) (hζ := hζ) p k r)
      (KPCusp.complexPlace F i)).out (0,0)).2 =
        KPMsFixedHaarDisintegration.logHeight (F := F) r + p.2.val i := by
  have hi : (Fintype.equivFin {v : NumberField.InfinitePlace F // v.IsComplex})
      ⟨KPCusp.complexPlace F i,
        KPHilbert.infinite_isComplex F ζ hζ (KPCusp.complexPlace F i)⟩ = i := by
    simpa only [KPCusp.complexPlace] using
      (Fintype.equivFin {v : NumberField.InfinitePlace F // v.IsComplex}).apply_symm_apply i
  obtain ⟨a, ha⟩ := (k (KPCusp.complexPlace F i)).property
  change Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding a) = _ at ha
  unfold balancedArch
  simp only [hi, ← ha, ← map_mul, action_out, KPArch.action_laws, su_origin]
  let t := KPMsFixedHaarDisintegration.logHeight (F := F) r + p.2.val i
  let u : ℂˣ := Units.mk0 (Real.exp t : ℂ) (by exact_mod_cast Real.exp_ne_zero t)
  have h := KPCuspLogShape.upper_action_snd
    (KPCplxCharacterHaar.upperUnipotent (p.1 i) * KPCplxCharacterHaar.diagonal u)
    (by simp [KPCplxCharacterHaar.upperUnipotent, KPCplxCharacterHaar.diagonal,
      Matrix.mul_apply, Fin.sum_univ_two]) (u : ℂ) u.ne_zero
    (by simp [KPCplxCharacterHaar.upperUnipotent, KPCplxCharacterHaar.diagonal,
      Matrix.mul_apply, Fin.sum_univ_two]) (0,0)
  rw [← (KPArch.action_laws _ _ (0,0)).2]
  change (KPArch.action (KPCplxCharacterHaar.upperUnipotent (p.1 i) *
    KPCplxCharacterHaar.diagonal u) (0,0)).2 = t
  rw [h]
  change (0 : ℝ) + Real.log ‖(Real.exp t : ℂ)‖ = t
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.log_exp, zero_add]

theorem normalRadial_cuspLift (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (j : Cusps A) (p : KPCuspCharts.Cross F) (k : K F) (r : ℝ) (hr : 0 < r) :
    normalRadial (cuspRepresentative A j) (cuspLift A j p k r) = r := by
  have hp : KPSmoothLocalQuotientCharts.archProjection F ζ hζ
      ((cuspRepresentative A j)⁻¹ * cuspLift A j p k r) =
      balancedArch (ζ := ζ) (hζ := hζ) p k r := by
    have hi : KPSmoothLocalQuotientCharts.archProjection F ζ hζ
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (balancedArch (ζ := ζ) (hζ := hζ) p k r)) =
          balancedArch (ζ := ζ) (hζ := hζ) p k r :=
      PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion F ζ hζ _
    simp only [cuspLift, ← mul_assoc, map_mul, map_inv, inv_mul_cancel, one_mul,
      hi, finite_projection, mul_one]
  unfold normalRadial
  simp only [hp]
  have hd : 0 < KPCuspLogShape.dimension F :=
    (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).2.2
  have hdr : (KPCuspLogShape.dimension F : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have hb : ∑ i, p.2.val i = 0 := p.2.property
  unfold KPCuspLogShape.meanHeight
  simp only [balanced_height, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hb, add_zero]
  rw [mul_div_cancel_left₀ _ hdr]
  unfold KPMsFixedHaarDisintegration.logHeight
  rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hdr), Real.exp_log hr]

end DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient

end

end

section
noncomputable section
open scoped Classical NumberField ENNReal NNReal Topology BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsGreenFlux
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

namespace NormalCoefficientCalculus

section GlobalHeight

variable (F : Type) [Field F] [NumberField F]

open scoped Matrix.Norms.Operator in
theorem flow_apply (w v : NumberField.InfinitePlace F) (j : Fin 6) (t : ℝ) :
    KPSmoothActualFlowData.flow F (w,j) t v =
      if v = w then Matrix.ProjGenLinGroup.mk
        (KPSmoothActualFlowData.matrixExponential ((t : ℂ) • KPSmoothActualFlowData.basisMatrix j))
      else 1 := by
  unfold KPSmoothActualFlowData.flow KPSmoothActualFlowData.exponential
  by_cases hv : v = w
  · simp only [hv, ↓reduceIte]
    congr 2
    ext a b
    fin_cases a <;> fin_cases b <;> fin_cases j <;>
      simp [KPSmoothActualFlowData.sl2Matrix, KPSmoothActualFlowData.basisMatrix,
        Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul] <;> ring
  · simp only [hv, ↓reduceIte]
    have hz : KPSmoothActualFlowData.sl2Matrix (fun i => if (v,i) = (w,j) then t else 0) = 0 := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [KPSmoothActualFlowData.sl2Matrix, hv]
    rw [hz]
    have hunit : KPSmoothActualFlowData.matrixExponential (0 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      apply Units.ext
      change NormedSpace.exp (0 : Matrix (Fin 2) (Fin 2) ℂ) = 1
      exact NormedSpace.exp_zero
    rw [hunit, map_one]

variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

end GlobalHeight

end NormalCoefficientCalculus

end DedekindZetaZeroFree.KPMsGreenFlux

end

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.Iwasawa.FieldJets
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Matrix.Norms.Operator Classical
namespace DedekindZetaZeroFree.KPMsGreenFlux.FramedConormal.NativeShellStokes.IwasawaFieldJets
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming matrix_path_components → matrix_path_components
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming matrix_bottom_basis_jet → matrix_bottom_basis_jet
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming matrix_height_squared_basis_jet → matrix_height_squared_basis_jet
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming matrixHeightSquared → matrixHeightSquared
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming matrix_height_squared_action → matrix_height_squared_action
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming gl_bottom_nonzero → gl_bottom_nonzero
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming bottomRowJet → bottomRowJet

def bottomDenominator (g : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  Complex.normSq (g 1 0) + Complex.normSq (g 1 1)

def bottomDenominatorJet (g : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 6) : ℝ :=
  ![2 * (Complex.normSq (g 1 0) - Complex.normSq (g 1 1)), 0,
    2 * (g 1 0 * star (g 1 1)).re, -2 * (g 1 0 * star (g 1 1)).im,
    2 * (g 1 0 * star (g 1 1)).re, 2 * (g 1 0 * star (g 1 1)).im] i

def horizontalNumerator (g : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  g 0 0 * star (g 1 0) + g 0 1 * star (g 1 1)

def horizontalNumeratorJet (g : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 6) : ℂ :=
  let h := g * KPSmoothActualFlowData.basisMatrix i
  h 0 0 * star (g 1 0) + g 0 0 * star (h 1 0) +
    (h 0 1 * star (g 1 1) + g 0 1 * star (h 1 1))

def horizontalFieldJet (g : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 6) : ℂ :=
  (horizontalNumeratorJet g i * (bottomDenominator g : ℂ) -
    horizontalNumerator g * (bottomDenominatorJet g i : ℂ)) /
      (bottomDenominator g : ℂ)^2

def verticalFieldJet (g : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 6) : ℝ :=
  -bottomDenominatorJet g i / bottomDenominator g

 theorem horizontalNumerator_hasDerivAt (g : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 6) :
    HasDerivAt (fun t : ℝ => horizontalNumerator
      (g * NormedSpace.exp ((t : ℂ) • KPSmoothActualFlowData.basisMatrix i)))
      (horizontalNumeratorJet g i) 0 := by
  have h := matrix_path_components g (KPSmoothActualFlowData.basisMatrix i)
  have hd := ((h 0 0).mul (h 1 0).star).add ((h 0 1).mul (h 1 1).star)
  convert hd using 1
  · funext t
    rfl
  · simp only [horizontalNumeratorJet, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, mul_one]

 theorem bottomDenominator_hasDerivAt (g : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 6) :
    HasDerivAt (fun t : ℝ => bottomDenominator
      (g * NormedSpace.exp ((t : ℂ) • KPSmoothActualFlowData.basisMatrix i)))
      (bottomDenominatorJet g i) 0 :=
  matrix_bottom_basis_jet g i

private theorem actual_horizontal_formula (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    (KPArch.action g (0,0)).1 = horizontalNumerator g / (bottomDenominator g : ℂ) := by
  simp [KPArch.action, KPArch.actionDenominator, KPArch.height,
    horizontalNumerator, bottomDenominator, Complex.sq_norm, add_comm]

theorem actual_horizontal_field_hasDerivAt
    (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (i : Fin 6) :
    HasDerivAt (fun t : ℝ => (KPArch.action
      (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • KPSmoothActualFlowData.basisMatrix i)) (0,0)).1)
      (horizontalFieldJet g i) 0 := by
  have hD := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (bottomDenominator_hasDerivAt g i)
  have hN := horizontalNumerator_hasDerivAt g i
  have hn : (bottomDenominator g : ℂ) ≠ 0 := by
    exact_mod_cast gl_bottom_nonzero g
  have h := hN.div hD (by simpa using hn)
  convert h using 1
  · funext t
    exact actual_horizontal_formula _
  · simp only [horizontalFieldJet, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero,
      mul_one, Complex.ofRealCLM_apply, Function.comp_def]

private theorem actual_vertical_formula (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    (KPArch.action g (0,0)).2 = Real.log (matrixHeightSquared g) / 2 := by
  rw [matrix_height_squared_action]
  rw [Real.log_exp]
  ring

theorem actual_vertical_field_hasDerivAt
    (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (i : Fin 6) :
    HasDerivAt (fun t : ℝ => (KPArch.action
      (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • KPSmoothActualFlowData.basisMatrix i)) (0,0)).2)
      (verticalFieldJet g i) 0 := by
  have hs := matrix_height_squared_basis_jet (g : Matrix (Fin 2) (Fin 2) ℂ) (gl_bottom_nonzero g) i
  have hn : matrixHeightSquared g ≠ 0 := by
    rw [matrix_height_squared_action]
    exact Real.exp_ne_zero _
  have hd := (hs.log (by simpa using hn)).div_const 2
  convert hd using 1
  · funext t
    exact actual_vertical_formula _
  · simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, mul_one]
    unfold verticalFieldJet bottomDenominatorJet bottomDenominator
    fin_cases i <;> simp [bottomRowJet] <;> field_simp <;> ring

theorem actual_six_field_hasDerivAt
    (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (i : Fin 6) :
    HasDerivAt (fun t : ℝ => KPArch.action
      (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • KPSmoothActualFlowData.basisMatrix i)) (0,0))
      (horizontalFieldJet g i, verticalFieldJet g i) 0 := by
  exact (actual_horizontal_field_hasDerivAt g i).prodMk (actual_vertical_field_hasDerivAt g i)
 theorem pgl_action_out (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (z : KPArch.H3) :
    KPArch.action (Matrix.ProjGenLinGroup.mk g).out z = KPArch.action g z := by
  obtain ⟨a,ha⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp
    (show Matrix.ProjGenLinGroup.mk g = Matrix.ProjGenLinGroup.mk (Matrix.ProjGenLinGroup.mk g).out from
      (Quotient.out_eq _).symm)
  rw [← ha, (KPArch.action_laws g (Matrix.GeneralLinearGroup.scalar (Fin 2) a) z).2,
    KPArch.scalar_action]

open _root_.DedekindZetaZeroFree.KPArch renaming action_contDiff → action_contDiff

open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming flow_apply → flow_apply
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming projection_insertion → projection_insertion

end DedekindZetaZeroFree.KPMsGreenFlux.FramedConormal.NativeShellStokes.IwasawaFieldJets

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspGeometry.ConormalFirstJet
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology BigOperators
namespace DedekindZetaZeroFree.KPMsSameContinuationGreen.ConormalFirstJet
open KPMsGreenFlux
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming bottomRowJet → bottomRowJet
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming normalRadialJet_eq_bottomRowJet → normalRadialJet_eq_bottomRowJet

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
 def lift (u : Cover F ζ hζ → ℂ) (g : Cover F ζ hζ) : KPSmoothActualFlowData.LieCoordinates F → ℂ :=
  fun a => u (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
    (KPSmoothActualFlowData.exponential F a))

 theorem rightDerivative_eq_fderiv (u : Cover F ζ hζ → ℂ) (hu : Smooth F ζ hζ u)
  (g : Cover F ζ hζ) (w : NumberField.InfinitePlace F) (j : Fin 6) :
  rightDerivative F ζ hζ w j u g =
  fderiv ℝ (lift u g) 0 (Pi.single (w,j) 1) := by
  have hs : DifferentiableAt ℝ (lift u g) 0 :=
    ((hu.2 g).differentiable (by simp) 0)
  have hd : HasDerivAt (fun t : ℝ => (Pi.single (w,j) t : KPSmoothActualFlowData.LieCoordinates F))
    (Pi.single (w,j) 1) 0 := by
    apply hasDerivAt_pi.mpr
    intro b
    by_cases hb : b = (w,j)
    · subst b; convert hasDerivAt_id (0 : ℝ) using 1 <;> try simp
      rfl
    · simpa [Pi.single_apply, hb] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hs' : HasFDerivAt (lift u g) (fderiv ℝ (lift u g) 0) (Pi.single (w,j) 0) := by
    simpa using hs.hasFDerivAt
  have h := hs'.comp_hasDerivAt 0 hd
  have heq : (fun t : ℝ => lift u g (Pi.single (w,j) t)) =
    (fun t : ℝ => u (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (KPSmoothActualFlowData.flow F (w,j) t))) := by
    funext t
    unfold lift KPSmoothActualFlowData.flow
    congr 4
    funext b
    by_cases hb : b = (w,j) <;> simp [hb]
  change HasDerivAt (fun t => lift u g (Pi.single (w,j) t)) _ 0 at h
  rw [heq] at h
  simpa [rightDerivative] using h.deriv

 theorem exponential_direction_hasDerivAt (u : Cover F ζ hζ → ℂ)
  (hu : Smooth F ζ hζ u) (g : Cover F ζ hζ) (a : KPSmoothActualFlowData.LieCoordinates F) :
  HasDerivAt (fun t : ℝ => lift u g (t • a)) (fderiv ℝ (lift u g) 0 a) 0 := by
  have hd := (hasDerivAt_id (0 : ℝ)).smul_const a
  have hdiff : DifferentiableAt ℝ (lift u g) 0 :=
    ((hu.2 g).differentiable (by simp) 0)
  have hs : HasFDerivAt (lift u g) (fderiv ℝ (lift u g) 0) ((0 : ℝ) • a) := by
    simpa using hdiff.hasFDerivAt
  convert hs.comp_hasDerivAt 0 hd using 1 <;> try simp
  rfl

end DedekindZetaZeroFree.KPMsSameContinuationGreen.ConormalFirstJet

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.QuotientFlows.WeakDivergence
section








section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology ENNReal NNReal BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

namespace CutoffApproximation

def coreCutoff
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (D : KPMsFixedHaarDisintegration.Disintegration A R P)
    (Y ε : ℝ) (x : X F ζ hζ) : ℝ :=
  if x ∈ quotientCore A P Y then 1
  else max 0 (min 1 ((Y + ε - D.modulus (P.projection U x)) / ε))

def cutoffIntegral
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (D : KPMsFixedHaarDisintegration.Disintegration A R P)
    (Y ε : ℝ) (f : X F ζ hζ → ℂ) : ℂ :=
  ∫ x, (coreCutoff A R P D Y ε x : ℂ) * f x ∂ R.quotientHaar

end CutoffApproximation
end DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes

end

end

section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology ENNReal NNReal BigOperators Matrix.Norms.Operator
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

 def basisFlip (j : Fin 6) : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (if j.val < 2 then !![0,1;1,0] else !![-1,0;0,1]) (by
      split <;> simp [Matrix.det_fin_two])
private theorem basisFlip_inv (j : Fin 6) : (basisFlip j)⁻¹ = basisFlip j := by
  apply inv_eq_of_mul_eq_one_left
  apply Units.ext
  fin_cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [basisFlip, Matrix.mul_apply, Fin.sum_univ_two]
private theorem basisFlip_conj (j : Fin 6) (t : ℂ) :
    ((basisFlip j).val * (t • KPSmoothActualFlowData.basisMatrix j) *
      ((basisFlip j)⁻¹).val) = -t • KPSmoothActualFlowData.basisMatrix j := by
  rw [basisFlip_inv]
  fin_cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [basisFlip, KPSmoothActualFlowData.basisMatrix, KPSmoothActualFlowData.sl2Matrix,
      Matrix.mul_apply, Fin.sum_univ_two]
private theorem basisFlip_exp (j : Fin 6) (t : ℂ) :
    basisFlip j * KPSmoothActualFlowData.matrixExponential (t • KPSmoothActualFlowData.basisMatrix j) *
      (basisFlip j)⁻¹ =
        KPSmoothActualFlowData.matrixExponential (-t • KPSmoothActualFlowData.basisMatrix j) := by
  apply Units.ext
  simp only [Units.val_mul, KPSmoothActualFlowData.matrixExponential, IsUnit.unit_spec]
  rw [← basisFlip_conj j t]
  exact (NormedSpace.exp_units_conj (basisFlip j) (t • KPSmoothActualFlowData.basisMatrix j)).symm
 def flowFlip (w : NumberField.InfinitePlace F) (j : Fin 6) :
    KPSmoothActualFlowData.GInfinity F :=
  fun v => if v = w then Matrix.ProjGenLinGroup.mk (basisFlip j) else 1
private theorem flowFlip_conj (w : NumberField.InfinitePlace F) (j : Fin 6) (t : ℝ) :
    flowFlip w j * KPSmoothActualFlowData.flow F (w,j) t * (flowFlip w j)⁻¹ =
      KPSmoothActualFlowData.flow F (w,j) (-t) := by
  ext v
  simp only [Pi.mul_apply, Pi.inv_apply, flowFlip,
    NormalCoefficientCalculus.flow_apply]
  split_ifs with hv
  · simp only [← map_inv, ← map_mul, basisFlip_exp, Complex.ofReal_neg]
  · simp
 def archHom : KPSmoothActualFlowData.GInfinity F →* Cover F ζ hζ where
  toFun := KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
  map_one' := (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1
  map_mul' := (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1
private theorem flow_inv (w : NumberField.InfinitePlace F) (j : Fin 6) (t : ℝ) :
    KPSmoothActualFlowData.flow F (w,j) (-t) = (KPSmoothActualFlowData.flow F (w,j) t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← (KPSmoothActualFlowData.flow_properties F (w,j)).2.1]
  simp [(KPSmoothActualFlowData.flow_properties F (w,j)).1]
private theorem flow_modular_one (w : NumberField.InfinitePlace F) (j : Fin 6) (t : ℝ) :
    letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
    letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
    Measure.modularCharacter (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (KPSmoothActualFlowData.flow F (w,j) t)) = 1 := by
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  let χ := Measure.modularCharacter (G := Cover F ζ hζ)
  let h := archHom (F := F) (ζ := ζ) (hζ := hζ)
  have hc : h (flowFlip w j) * h (KPSmoothActualFlowData.flow F (w,j) t) *
      (h (flowFlip w j))⁻¹ = (h (KPSmoothActualFlowData.flow F (w,j) t))⁻¹ := by
    rw [← map_inv h, ← map_mul h, ← map_mul h, flowFlip_conj, flow_inv, map_inv h]
  have he := congrArg χ hc
  simp only [map_mul, map_inv] at he
  have hp : 0 < χ (h (flowFlip w j)) := Measure.modularCharacterFun_pos _
  have hp' : 0 < χ (h (KPSmoothActualFlowData.flow F (w,j) t)) := Measure.modularCharacterFun_pos _
  have he' : χ (h (KPSmoothActualFlowData.flow F (w,j) t)) =
      (χ (h (KPSmoothActualFlowData.flow F (w,j) t)))⁻¹ := by
    calc
      _ = χ (h (flowFlip w j)) * χ (h (KPSmoothActualFlowData.flow F (w,j) t)) *
          (χ (h (flowFlip w j)))⁻¹ := by
        rw [mul_right_comm, mul_inv_cancel₀ (ne_of_gt hp), one_mul]
      _ = _ := he
  have hsq : χ (h (KPSmoothActualFlowData.flow F (w,j) t)) *
      χ (h (KPSmoothActualFlowData.flow F (w,j) t)) = 1 := by
    conv_lhs => arg 2; rw [he']
    exact mul_inv_cancel₀ (ne_of_gt hp')
  change χ (h (KPSmoothActualFlowData.flow F (w,j) t)) = 1
  apply NNReal.eq
  change (χ (h (KPSmoothActualFlowData.flow F (w,j) t)) : ℝ) = 1
  have hreal : (χ (h (KPSmoothActualFlowData.flow F (w,j) t)) : ℝ) ^ 2 = 1 := by
    rw [pow_two]
    exact_mod_cast hsq
  have hpos : (0 : ℝ) < χ (h (KPSmoothActualFlowData.flow F (w,j) t)) := by exact_mod_cast hp'
  nlinarith
set_option synthInstance.maxHeartbeats 120000 in
private theorem ambient_flow_measurePreserving
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (w : NumberField.InfinitePlace F) (j : Fin 6) (t : ℝ) :
    MeasurePreserving (fun g : Cover F ζ hζ => g *
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F (w,j) t))
      R.adelicHaar R.adelicHaar := by
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  letI := ActualQuotient.actual_cover_secondCountable F ζ hζ
  letI : BorelSpace (Cover F ζ hζ) := ⟨rfl⟩
  letI := R.adelic_isHaar
  refine ⟨(continuous_id.mul continuous_const).measurable, ?_⟩
  rw [Measure.map_right_mul_eq_modularCharacterFun_smul]
  change (Measure.modularCharacter (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
    (KPSmoothActualFlowData.flow F (w,j) t)) : ℝ≥0) • R.adelicHaar = _
  rw [flow_modular_one, one_smul]

theorem quotient_flow_measurePreserving
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (w : NumberField.InfinitePlace F) (j : Fin 6) (t : ℝ) :
    MeasurePreserving (KPSmoothActualFlowData.rightTranslate F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F (w,j) t)))
      R.quotientHaar R.quotientHaar := by
  have hq_meas : Measurable (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) :=
    continuous_quotient_mk'.measurable
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable (Matrix (Fin 2) (Fin 2) F) :=
    inferInstanceAs (Countable (Fin 2 → Fin 2 → F))
  letI : Countable (KubotaRankTwo.GL2 F) := Units.val_injective.countable
  letI : Countable (KPRationalAdelicSplitting.RationalPGL2 F) :=
    (Quotient.mk'_surjective (s := QuotientGroup.leftRel
      (KPRationalAdelicSplitting.rationalScalars F))).countable
  letI : Countable (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ) :=
    Set.Countable.to_subtype (Set.countable_range (KPSmoothLocalQuotientCharts.rationalSplit F ζ hζ))
  letI : IsTopologicalGroup (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  letI : BorelSpace (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) := ⟨rfl⟩
  letI := R.adelic_isHaar
  set c := KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
    (KPSmoothActualFlowData.flow F (w,j) t) with hc
  have hmulc_meas : Measurable (fun g : Cover F ζ hζ => g * c) :=
    (continuous_id.mul continuous_const).measurable
  have hmp : MeasurePreserving (fun g : Cover F ζ hζ => g * c)
      R.adelicHaar R.adelicHaar := ambient_flow_measurePreserving R w j t
  have hmp_inv : MeasurePreserving (fun g : Cover F ζ hζ => g * c⁻¹)
      R.adelicHaar R.adelicHaar := by
    have hi : c⁻¹ = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (KPSmoothActualFlowData.flow F (w,j) (-t)) := by
      change ((archHom (F := F) (ζ := ζ) (hζ := hζ))
        (KPSmoothActualFlowData.flow F (w,j) t))⁻¹ = _
      rw [← map_inv, ← flow_inv]
      rfl
    rw [hi]
    exact ambient_flow_measurePreserving R w j (-t)
  have hD' : IsFundamentalDomain (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ)
      ((fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) '' R.domain) R.adelicHaar := by
    refine IsFundamentalDomain.image_of_equiv (ν := R.adelicHaar) (μ := R.adelicHaar)
      R.domain_fundamental (Equiv.mulRight c) ?_ (Equiv.refl _) ?_
    · exact hmp_inv.quasiMeasurePreserving
    · intro g x
      show ((g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) * x) * c =
        (g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) * (x * c)
      rw [mul_assoc]
  have hmap_mulc :
      Measure.map (fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c)
        (R.adelicHaar.restrict R.domain) =
      R.adelicHaar.restrict
        ((fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) '' R.domain) := by
    let e : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ ≃ᵐ
        KPSmoothLocalQuotientCharts.ActualCover F ζ hζ :=
      (Homeomorph.mulRight c).toMeasurableEquiv
    have he : ⇑e = (fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) := rfl
    have hmap_e : Measure.map (⇑e) R.adelicHaar = R.adelicHaar := by
      rw [he]; exact hmp.map_eq
    have hpre : ⇑e ⁻¹'
        ((fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) '' R.domain)
        = R.domain := by
      rw [he]
      ext x
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨y, hy, hyx⟩
        have : y = x := mul_right_cancel hyx
        rwa [← this]
      · intro hx
        exact ⟨x, hx, rfl⟩
    have h := MeasurableEquiv.restrict_map e R.adelicHaar
      ((fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) '' R.domain)
    rw [hmap_e, hpre] at h
    rw [h, he]
  have hcont : Continuous (KPSmoothActualFlowData.rightTranslate F ζ hζ c) :=
    (continuous_id.mul continuous_const).quotient_map' _
  have ht_meas : Measurable (KPSmoothActualFlowData.rightTranslate F ζ hζ c) := hcont.borel_measurable
  have hdom_eq : Measure.map (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ)
        (R.adelicHaar.restrict
          ((fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) '' R.domain)) =
      Measure.map (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ)
        (R.adelicHaar.restrict R.domain) := by
    ext A hA
    have hA₀ : MeasurableSet (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ ⁻¹' A) := hq_meas hA
    rw [Measure.map_apply hq_meas hA, Measure.map_apply hq_meas hA,
      Measure.restrict_apply hA₀, Measure.restrict_apply hA₀]
    refine IsFundamentalDomain.measure_set_eq hD' R.domain_fundamental hA₀ (fun γ => ?_)
    ext x
    simp only [Set.mem_preimage]
    have hsmul : (γ • x : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) =
        (γ : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) * x := rfl
    rw [hsmul]
    have h : KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        ((γ : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) * x) =
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ x := by
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      simpa using (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ).inv_mem γ.property
    rw [h]
  have hcomp : KPSmoothActualFlowData.rightTranslate F ζ hζ c ∘ KPSmoothLocalQuotientCharts.quotientMap F ζ hζ =
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ ∘
        (fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) := by
    funext g
    rfl
  refine ⟨ht_meas, ?_⟩
  rw [← R.quotient_normalization]
  rw [Measure.map_map ht_meas hq_meas, hcomp,
    ← Measure.map_map hq_meas hmulc_meas, hmap_mulc, hdom_eq]

end DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes

end

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.Iwasawa.FullAngularCuspCoordinates
section






open _root_.DedekindZetaZeroFree.KPMsFixedHaarDisintegration renaming toRawTransport → toRawTransport
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.ComponentFiber renaming spherical_fiber_formula → spherical_fiber_formula
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming archEquiv → archEquiv
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming placeEquiv → placeEquiv
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming basepoint_eq → basepoint_eq

open _root_.DedekindZetaZeroFree.KPArithmeticAction renaming origin_fixed_row → origin_fixed_row
open _root_.DedekindZetaZeroFree.KPArithmeticAction renaming normalized_representative → normalized_representative
open _root_.DedekindZetaZeroFree.KPArithmeticAction renaming normalizedMatrixGL → normalizedMatrixGL
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming su_origin → su_origin

noncomputable section
open scoped Classical ENNReal NNReal
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsGreenFlux.FiniteSlabFullAngularHaar
open KPCompactStabilizerHaarSources
local instance (d : ℕ) : BorelSpace (G d) := ⟨rfl⟩
local instance (d : ℕ) : LocallyCompactSpace (G d) := groupLocallyCompact d
local instance (d : ℕ) : SecondCountableTopology (G d) := groupSecondCountable d
local instance (d : ℕ) : BorelSpace (KPCompactStabilizerHaarSources.K d) := ⟨rfl⟩
local instance (d : ℕ) : CompactSpace (KPCompactStabilizerHaarSources.K d) := stabilizerCompactSpace d
local instance (d : ℕ) : SecondCountableTopology (KPCompactStabilizerHaarSources.K d) := stabilizerSecondCountable d
local instance (d : ℕ) : ContinuousSMul (G d) (KPArch.Space d) :=
  KPArithmeticAction.productContinuousSMul d

private theorem normalized_origin_unitary (a : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hfix : KPArch.action a (0,0) = (0,0))
    (hdet : ‖(a : Matrix (Fin 2) (Fin 2) ℂ).det‖ = 1) :
    (a : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  obtain ⟨ht,hb⟩ := origin_fixed_row a hfix
  rw [hdet] at ht hb
  have hn := congrArg Prod.fst hfix
  have hz : a 0 0 * star (a 1 0) + a 0 1 * star (a 1 1) = 0 := by
    simp only [KPArch.action, KPArch.actionDenominator, KPArch.height, Real.exp_zero,
      mul_zero, zero_add, one_pow, Complex.ofReal_one, mul_one] at hn
    have hh : (‖a 1 1‖ ^ 2 + ‖a 1 0‖ ^ 2 : ℝ) ≠ 0 := by linarith
    simpa only [add_comm] using
      (div_eq_zero_iff).mp hn |>.resolve_right (by exact_mod_cast hh)
  have hzc : a 1 0 * star (a 0 0) + a 1 1 * star (a 0 1) = 0 := by
    have h := congrArg star hz
    simpa only [star_add, star_mul, star_star, star_zero, mul_comm] using h
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply,
      ↓reduceIte]
  · change a 0 0 * star (a 0 0) + a 0 1 * star (a 0 1) = 1
    simpa only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_add, Complex.ofReal_inj, Complex.ofReal_one] using
      congrArg Complex.ofReal ht
  · change a 0 0 * star (a 1 0) + a 0 1 * star (a 1 1) = 0
    exact hz
  · change a 1 0 * star (a 0 0) + a 1 1 * star (a 0 1) = 0
    exact hzc
  · change a 1 0 * star (a 1 0) + a 1 1 * star (a 1 1) = 1
    simpa only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_add, Complex.ofReal_inj, Complex.ofReal_one] using
      congrArg Complex.ofReal hb

 theorem compactSubgroup_eq_origin_stabilizer :
    KPCplxPrincipalSeriesCharts.compactSubgroup =
      MulAction.stabilizer (Matrix.ProjGenLinGroup (Fin 2) ℂ) ((0,0) : KPArch.H3) := by
  ext g
  constructor
  · rintro ⟨k,rfl⟩
    exact su_origin k
  · intro hg
    obtain ⟨a,rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
    obtain ⟨A,hA⟩ := normalized_representative a hg
    let b := normalizedMatrixGL A
    have hb : KPArch.action b (0,0) = (0,0) := by
      change Matrix.ProjGenLinGroup.mk b • ((0,0) : KPArch.H3) = (0,0)
      rw [hA]
      exact hg
    have hd : ‖(b : Matrix (Fin 2) (Fin 2) ℂ).det‖ = 1 := A.property.1
    let u : Matrix.unitaryGroup (Fin 2) ℂ := ⟨b, normalized_origin_unitary b hb hd⟩
    obtain ⟨c,hc⟩ := Matrix.exists_circle_smul_mem_specialUnitaryGroup u
    let k : KPCplxCharacterHaar.ComplexSU2 := ⟨(c : ℂ) • u.val,hc⟩
    refine ⟨k, ?_⟩
    change Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding k) =
      Matrix.ProjGenLinGroup.mk a
    rw [← hA, Matrix.ProjGenLinGroup.mk_eq_mk_iff]
    refine ⟨Units.mk0 ((c : ℂ)⁻¹) (inv_ne_zero (Circle.coe_ne_zero c)), ?_⟩
    apply Units.ext
    rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Units.val_mk0]
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, mul_one]
    change (c : ℂ)⁻¹ • ((c : ℂ) • (b : Matrix (Fin 2) (Fin 2) ℂ)) = _
    rw [inv_smul_smul₀ (Circle.coe_ne_zero c)]

 def endpointCompactEquiv (d : ℕ) :
    (Fin d → KPCplxPrincipalSeriesCharts.compactSubgroup) ≃ₜ*
      KPCompactStabilizerHaarSources.K d where
  toMulEquiv :=
    { toFun k := ⟨fun i => (k i).val, by
        change (fun i => (k i).val) • o d = o d
        funext i
        exact (show (k i).val ∈
          MulAction.stabilizer (Matrix.ProjGenLinGroup (Fin 2) ℂ) ((0,0) : KPArch.H3) by
            rw [← compactSubgroup_eq_origin_stabilizer]; exact (k i).property)⟩
      invFun k := fun i => ⟨k.val i, by
        rw [compactSubgroup_eq_origin_stabilizer]
        have h := congrFun k.property i
        exact h⟩
      left_inv k := by ext i; rfl
      right_inv k := by ext i; rfl
      map_mul' k l := rfl }
  continuous_toFun :=
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)).subtype_mk _
  continuous_invFun := continuous_pi fun i =>
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _

local instance (d : ℕ) : MeasurableSpace (Fin d → KPCplxPrincipalSeriesCharts.compactSubgroup) := borel _
local instance (d : ℕ) : BorelSpace (Fin d → KPCplxPrincipalSeriesCharts.compactSubgroup) := ⟨rfl⟩
local instance (d : ℕ) : CompactSpace (Fin d → KPCplxPrincipalSeriesCharts.compactSubgroup) :=
  (endpointCompactEquiv d).symm.toHomeomorph.compactSpace

section NumberField
open scoped NumberField
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

 def endpointPlaceEquiv : KPMsGreenFlux.K F ≃ₜ*
    (Fin (KPCuspLogShape.dimension F) → KPCplxPrincipalSeriesCharts.compactSubgroup) where
  toMulEquiv :=
    { toFun k := fun i => k (KPCusp.complexPlace F i)
      invFun k := fun w => k (placeEquiv F ζ hζ w)
      left_inv k := by
        funext w
        exact congrArg k ((placeEquiv F ζ hζ).left_inv w)
      right_inv k := by
        funext i
        exact congrArg k ((placeEquiv F ζ hζ).right_inv i)
      map_mul' k l := rfl }
  continuous_toFun := continuous_pi fun i => continuous_apply _
  continuous_invFun := continuous_pi fun w => continuous_apply _

local instance : BorelSpace (KPSmoothActualFlowData.GInfinity F) := ⟨rfl⟩
local instance : BorelSpace (KPMsGreenFlux.K F) := ⟨rfl⟩

end NumberField

end DedekindZetaZeroFree.KPMsGreenFlux.FiniteSlabFullAngularHaar

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.MaassSelberg.GreenIdentityAndConstantFlux
section






noncomputable section
open scoped Classical NumberField ENNReal NNReal Topology BigOperators
open MeasureTheory

namespace DedekindZetaZeroFree.KPMsGreenConstantFlux

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev Cover := KPMsFixedHaarDisintegration.Cover F ζ hζ
abbrev X := KPMsFixedHaarDisintegration.X F ζ hζ
abbrev K := NumberField.InfinitePlace F → KPCplxPrincipalSeriesCharts.compactSubgroup

instance : MeasurableSpace (K F) := borel _
instance : BorelSpace (K F) := ⟨rfl⟩

def compactInsertion (k : K F) : Cover F ζ hζ :=
  KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (fun w => (k w).val)

def rightDerivative (w : NumberField.InfinitePlace F) (j : Fin 6)
    (f : Cover F ζ hζ → ℂ) (g : Cover F ζ hζ) : ℂ :=
  deriv (fun t : ℝ => f (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
    (KPSmoothActualFlowData.flow F (w,j) t))) 0

def casimir (f : Cover F ζ hζ → ℂ) (g : Cover F ζ hζ) : ℂ :=
  ∑ w : NumberField.InfinitePlace F, -((1 : ℂ) / 4) *
    (rightDerivative F ζ hζ w 0 (rightDerivative F ζ hζ w 0 f) g -
     rightDerivative F ζ hζ w 1 (rightDerivative F ζ hζ w 1 f) g +
     2 * (rightDerivative F ζ hζ w 2 (rightDerivative F ζ hζ w 4 f) g +
          rightDerivative F ζ hζ w 4 (rightDerivative F ζ hζ w 2 f) g -
          rightDerivative F ζ hζ w 3 (rightDerivative F ζ hζ w 5 f) g -
          rightDerivative F ζ hζ w 5 (rightDerivative F ζ hζ w 3 f) g))

def Smooth (f : Cover F ζ hζ → ℂ) : Prop :=
  Continuous f ∧ ∀ g, ContDiff ℝ (⊤ : ℕ∞)
    (fun a : KPSmoothActualFlowData.LieCoordinates F =>
      f (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (KPSmoothActualFlowData.exponential F a)))

def KFinite (f : Cover F ζ hζ → ℂ) : Prop :=
  Module.Finite ℂ (Submodule.span ℂ
    (Set.range (fun k : K F => fun g => f (g * compactInsertion F ζ hζ k))))

section Atlas
variable {F ζ hζ} {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

abbrev Cusps := KPMsFixedHaarDisintegration.CuspIndex A

def cuspRepresentative (j : Cusps A) : Cover F ζ hζ :=
  KPRationalAdelicSplitting.rationalPGLHom F ζ hζ
    (KPRationalAdelicSplitting.rationalPGLQuotient F
      ((A.cuspAtlas j.1).representative j.2).out)

def constantTerm (dn : Measure (KPCompactFourier.AdditiveQuotient F))
    (j : Cusps A) (f : Cover F ζ hζ → ℂ) (g : Cover F ζ hζ) : ℂ :=
  ∫ q, f (cuspRepresentative A j *
    KPGlobalTorusFunctionData.N F ζ hζ (KPCompactFourier.representative F q) *
    (cuspRepresentative A j)⁻¹ * g) ∂dn

def balancedArch (p : KPCuspCharts.Cross F) (k : K F) (r : ℝ) :
    KPSmoothActualFlowData.GInfinity F := fun w =>
  let i := (Fintype.equivFin {v : NumberField.InfinitePlace F // v.IsComplex})
    ⟨w, KPHilbert.infinite_isComplex F ζ hζ w⟩
  Matrix.ProjGenLinGroup.mk
    (KPCplxCharacterHaar.upperUnipotent (p.1 i) *
      KPCplxCharacterHaar.diagonal (Units.mk0
        (Real.exp (KPMsFixedHaarDisintegration.logHeight (F := F) r + p.2.val i) : ℂ)
        (by exact_mod_cast Real.exp_ne_zero _))) * (k w).val

def cuspLift (j : Cusps A) (p : KPCuspCharts.Cross F) (k : K F) (r : ℝ) :
    Cover F ζ hζ :=
  cuspRepresentative A j *
    KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (balancedArch (ζ := ζ) (hζ := hζ) p k r) *
    (A.representative j.1).val

def angularValue (f : Cover F ζ hζ → ℂ)
    (ω : KPMsFixedHaarDisintegration.Omega A) (k : K F) (r : ℝ) : ℂ :=
  f (cuspLift A ω.1 ((0 : KPCuspCharts.Horizontal F), ω.2.out) k r)

def endSet (j : Cusps A) (Y : ℝ) :
    Set (KPMsFixedHaarDisintegration.Spherical F ζ hζ U) :=
  KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j.1) ''
    KPFiniteCuspAtlas.endSet F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
      ((A.cuspAtlas j.1).representative j.2)
      (KPMsFixedHaarDisintegration.logHeight (F := F) Y)

def truncate (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (dn : Measure (KPCompactFourier.AdditiveQuotient F)) (Y : ℝ)
    (f : Cover F ζ hζ → ℂ) (g : Cover F ζ hζ) : ℂ :=
  f g - ∑ j : Cusps A,
    if P.projection U (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) ∈ endSet A j Y
    then constantTerm A dn j f g else 0

def quotientFunction (f : Cover F ζ hζ → ℂ) (x : X F ζ hζ) : ℂ := f x.out

def Eigenfunction (s : ℂ) (f : Cover F ζ hζ → ℂ) : Prop :=
  (∀ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, ∀ g,
    f (γ.val * g) = f g) ∧
  (∀ u : U.toOpenSubgroup, ∀ g, f (g * u.val.val) = f g) ∧
  (∀ ε : rootsOfUnity 3 F, ∀ g,
    f (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * g) =
      (KPSmoothLocalQuotientCharts.ordinaryGenuine F ζ hζ ε : ℂ) * f g) ∧
  Smooth F ζ hζ f ∧ KFinite F ζ hζ f ∧
  ∀ g, casimir F ζ hζ f g =
    KPContinuation.spectralCoordinate (KPCuspLogShape.dimension F : ℤ) s * f g

def TwoWaves (dn : Measure (KPCompactFourier.AdditiveQuotient F))
    (s : ℂ) (f : Cover F ζ hζ → ℂ)
    (plus minus : KPMsFixedHaarDisintegration.Omega A → K F → ℂ) : Prop :=
  ∀ ω k r, KPMsFixedHaarDisintegration.AdmissibleCutoff A r →
    constantTerm A dn ω.1 f (cuspLift A ω.1 (0, ω.2.out) k r) =
      Complex.exp (((2 : ℂ) / 3 + s) * (Real.log r : ℂ)) * plus ω k +
      Complex.exp (((1 : ℂ) / 3 - s) * (Real.log r : ℂ)) * minus ω k

def RapidTails (dn : Measure (KPCompactFourier.AdditiveQuotient F))
    (Y₀ : ℝ) (f : Cover F ζ hζ → ℂ) : Prop :=
  ∀ (word : List (KPSmoothActualFlowData.B F)) (N : ℕ)
      (B : Set (KPCuspCharts.Cross F)), IsCompact B →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j p, p ∈ B → ∀ k r, Y₀ ≤ r → 0 < r →
      let df := word.foldr (fun b v => rightDerivative F ζ hζ b.1 b.2 v) f
      let nc := fun ρ => df (cuspLift A j p k ρ) -
        constantTerm A dn j df (cuspLift A j p k ρ)
      ‖nc r‖ + ‖deriv nc r‖ ≤ C * r ^ (-(N : ℤ))

theorem radial_coefficient_identification (w : ℝ → ℂ)
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (Set.Ioi 0)) (r : ℝ) (hr : 0 < r) :
    KPIncomingCasimir.radialLaplacian (KPCuspLogShape.dimension F)
      (fun t => w (Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t)))
      (KPMsFixedHaarDisintegration.logHeight (F := F) r) =
        -(4 * (KPCuspLogShape.dimension F : ℂ) * (r : ℂ) ^ 2) * deriv (deriv w) r := by
  let d := KPCuspLogShape.dimension F
  by_cases hd : d = 0
  · simp [KPIncomingCasimir.radialLaplacian, d, hd, KPMsFixedHaarDisintegration.logHeight]
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  let c : ℝ := 2 * (d : ℝ)
  let e : ℝ → ℝ := fun t => Real.exp (c * t)
  have he (t : ℝ) : HasDerivAt e (c * e t) t := by
    simpa [e, mul_comm] using ((hasDerivAt_id t).const_mul c).exp
  have hw1 (x : ℝ) (hx : 0 < x) : HasDerivAt w (deriv w x) x :=
    ((hw.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have hw' : ContDiffOn ℝ (⊤ : ℕ∞) (deriv w) (Set.Ioi 0) :=
    hw.deriv_of_isOpen isOpen_Ioi (by simp)
  have hw2 (x : ℝ) (hx : 0 < x) : HasDerivAt (deriv w) (deriv (deriv w) x) x :=
    ((hw'.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have hfirst : deriv (fun t => w (e t)) = fun t => (c * e t) • deriv w (e t) := by
    funext t
    exact ((hw1 (e t) (Real.exp_pos _)).scomp t (he t)).deriv
  have hsecond (t : ℝ) : deriv (fun t => (c * e t) • deriv w (e t)) t =
      (c * (c * e t)) • deriv w (e t) +
        (c * e t) • ((c * e t) • deriv (deriv w) (e t)) := by
    simpa only [Pi.smul_def', Function.comp_def, add_comm] using
      (((he t).const_mul c).smul ((hw2 (e t) (Real.exp_pos _)).scomp t (he t))).deriv
  have her : e (KPMsFixedHaarDisintegration.logHeight (F := F) r) = r := by
    dsimp [e, c, KPMsFixedHaarDisintegration.logHeight, d]
    rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hdR), Real.exp_log hr]
  change -((d : ℂ)⁻¹ * deriv (deriv (fun t => w (e t))) _) +
    2 * deriv (fun t => w (e t)) _ = _
  rw [hfirst, hsecond]
  dsimp only
  simp only [her]
  simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
  dsimp [c]
  push_cast
  field_simp
  ring

def wronskian (u v : ℝ → ℂ) (r : ℝ) : ℂ :=
  star (deriv u r) * v r - star (u r) * deriv v r

def constantFlux (dn : Measure (KPCompactFourier.AdditiveQuotient F))
    (β : Measure (KPMsFixedHaarDisintegration.Omega A))
    (dk : Measure (K F)) (u v : Cover F ζ hζ → ℂ) (Y : ℝ) : ℂ :=
  ∫ ω, ∫ k, wronskian
    (fun r => constantTerm A dn ω.1 u (cuspLift A ω.1 (0,ω.2.out) k r))
    (fun r => constantTerm A dn ω.1 v (cuspLift A ω.1 (0,ω.2.out) k r)) Y ∂dk ∂β

def angularPairing (β : Measure (KPMsFixedHaarDisintegration.Omega A))
    (dk : Measure (K F))
    (p q : KPMsFixedHaarDisintegration.Omega A → K F → ℂ) : ℂ :=
  ∫ ω, ∫ k, star (p ω k) * q ω k ∂dk ∂β

def fourWaveFlux (β : Measure (KPMsFixedHaarDisintegration.Omega A))
    (dk : Measure (K F)) (z t : ℂ) (Y : ℝ)
    (puPlus puMinus pvPlus pvMinus : KPMsFixedHaarDisintegration.Omega A → K F → ℂ) : ℂ :=
  (z - t) * Complex.exp (((1 : ℂ) / 3 + z + t) * (Real.log Y : ℂ)) *
    angularPairing A β dk puPlus pvPlus +
  ((1 : ℂ) / 3 + z + t) * Complex.exp ((z - t) * (Real.log Y : ℂ)) *
    angularPairing A β dk puPlus pvMinus -
  ((1 : ℂ) / 3 + z + t) * Complex.exp ((t - z) * (Real.log Y : ℂ)) *
    angularPairing A β dk puMinus pvPlus +
  (t - z) * Complex.exp ((-(1 : ℂ) / 3 - z - t) * (Real.log Y : ℂ)) *
    angularPairing A β dk puMinus pvMinus

private theorem ray_deriv {f g : ℝ → ℂ} {Y : ℝ}
    (hf : DifferentiableAt ℝ f Y) (hg : HasDerivAt g (deriv g Y) Y)
    (hfg : ∀ r, Y ≤ r → f r = g r) : deriv f Y = deriv g Y := by
  have h := (hg.hasDerivWithinAt (s := Set.Ici Y)).congr (fun r hr => hfg r hr) (hfg Y le_rfl)
  have hh := ((uniqueDiffOn_Ici Y) Y (Set.mem_Ici.mpr le_rfl)).eq hf.hasDerivAt.hasDerivWithinAt h
  simpa using congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) hh
private theorem wave_deriv (a : ℂ) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => Complex.exp (a * (Real.log x : ℂ)))
      (a * Complex.exp (a * (Real.log r : ℂ)) / (r : ℂ)) r := by
  convert (((Real.hasDerivAt_log hr.ne').ofReal_comp).const_mul a).cexp using 1 <;> simp <;> ring
private theorem exp_product (a b : ℂ) (Y : ℝ) (hY : 0 < Y) :
    Complex.exp (a * (Real.log Y : ℂ)) * Complex.exp (b * (Real.log Y : ℂ)) / (Y : ℂ) =
      Complex.exp ((a + b - 1) * (Real.log Y : ℂ)) := by
  have h : Complex.exp (Real.log Y : ℂ) = (Y : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hY]
  rw [← h, ← Complex.exp_add, ← Complex.exp_sub]
  congr 1
  ring
private theorem expansion (z t : ℂ) (Y : ℝ) (hY : 0 < Y)
    (p q a b : ℂ) :
    wronskian
      (fun r => Complex.exp (((2 : ℂ)/3 + star z) * (Real.log r : ℂ)) * p +
        Complex.exp (((1 : ℂ)/3 - star z) * (Real.log r : ℂ)) * q)
      (fun r => Complex.exp (((2 : ℂ)/3 + t) * (Real.log r : ℂ)) * a +
        Complex.exp (((1 : ℂ)/3 - t) * (Real.log r : ℂ)) * b) Y =
    (z-t) * Complex.exp (((1 : ℂ)/3+z+t)*(Real.log Y : ℂ)) * (star p*a) +
    ((1 : ℂ)/3+z+t)*Complex.exp ((z-t)*(Real.log Y : ℂ)) * (star p*b) -
    ((1 : ℂ)/3+z+t)*Complex.exp ((t-z)*(Real.log Y : ℂ)) * (star q*a) +
    (t-z)*Complex.exp ((-(1 : ℂ)/3-z-t)*(Real.log Y : ℂ)) * (star q*b) := by
  dsimp [wronskian]
  have du := ((wave_deriv ((2 : ℂ)/3+star z) Y hY).mul_const p |>.add
        ((wave_deriv ((1 : ℂ)/3-star z) Y hY).mul_const q)).deriv
  have dv := ((wave_deriv ((2 : ℂ)/3+t) Y hY).mul_const a |>.add
        ((wave_deriv ((1 : ℂ)/3-t) Y hY).mul_const b)).deriv
  simp only [Pi.add_def, Complex.star_def] at du dv
  rw [du, dv]
  simp only [star_add, star_mul, star_div₀, star_sub, star_star, star_ofNat,
    star_div₀, star_one, Complex.star_def, ← Complex.exp_conj, map_add, map_sub,
    map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, map_star,
    map_one, RingHomCompTriple.comp_apply, starRingEnd_self_apply, RingHom.id_apply]
  have hp := exp_product ((2 : ℂ)/3+z) ((2 : ℂ)/3+t) Y hY
  have hq := exp_product ((2 : ℂ)/3+z) ((1 : ℂ)/3-t) Y hY
  have ha := exp_product ((1 : ℂ)/3-z) ((2 : ℂ)/3+t) Y hY
  have hb := exp_product ((1 : ℂ)/3-z) ((1 : ℂ)/3-t) Y hY
  have e1 : (2 : ℂ)/3+z+((2 : ℂ)/3+t)-1 = (1 : ℂ)/3+z+t := by ring
  have e2 : (2 : ℂ)/3+z+((1 : ℂ)/3-t)-1 = z-t := by ring
  have e3 : (1 : ℂ)/3-z+((2 : ℂ)/3+t)-1 = t-z := by ring
  have e4 : (1 : ℂ)/3-z+((1 : ℂ)/3-t)-1 = -(1 : ℂ)/3-z-t := by ring
  rw [e1] at hp; rw [e2] at hq; rw [e3] at ha; rw [e4] at hb
  rw [← hp, ← hq, ← ha, ← hb]
  ring
private theorem nested_four {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f1 f2 f3 f4 : α → β → ℂ) (c1 c2 c3 c4 : ℂ)
    (h1 : Integrable (Function.uncurry f1) (μ.prod ν))
    (h2 : Integrable (Function.uncurry f2) (μ.prod ν))
    (h3 : Integrable (Function.uncurry f3) (μ.prod ν))
    (h4 : Integrable (Function.uncurry f4) (μ.prod ν)) :
    (∫ a, ∫ b, c1*f1 a b+c2*f2 a b-c3*f3 a b+c4*f4 a b ∂ν ∂μ) =
    c1*(∫ a, ∫ b, f1 a b ∂ν ∂μ)+c2*(∫ a, ∫ b, f2 a b ∂ν ∂μ)-
    c3*(∫ a, ∫ b, f3 a b ∂ν ∂μ)+c4*(∫ a, ∫ b, f4 a b ∂ν ∂μ) := by
  rw [integral_integral (((h1.const_mul c1).add (h2.const_mul c2)).sub
      (h3.const_mul c3) |>.add (h4.const_mul c4))]
  have e1 := integral_add (((h1.const_mul c1).add (h2.const_mul c2)).sub (h3.const_mul c3))
    (h4.const_mul c4)
  have e2 := integral_sub ((h1.const_mul c1).add (h2.const_mul c2)) (h3.const_mul c3)
  have e3 := integral_add (h1.const_mul c1) (h2.const_mul c2)
  simp only [Pi.add_apply, Pi.sub_apply, Function.uncurry] at e1 e2 e3
  rw [e1, e2, e3]
  simp only [integral_const_mul, integral_integral h1, integral_integral h2,
    integral_integral h3, integral_integral h4]

theorem constant_flux_four_waves
    (dn : Measure (KPCompactFourier.AdditiveQuotient F))
    (β : Measure (KPMsFixedHaarDisintegration.Omega A)) (dk : Measure (K F))
    [IsFiniteMeasure β] [IsProbabilityMeasure dk]
    (z t : ℂ) (u v : Cover F ζ hζ → ℂ) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y)
    (puPlus puMinus pvPlus pvMinus : KPMsFixedHaarDisintegration.Omega A → K F → ℂ)
    (hcu : TwoWaves A dn (star z) u puPlus puMinus)
    (hcv : TwoWaves A dn t v pvPlus pvMinus)
    (hdu : ∀ (ω : KPMsFixedHaarDisintegration.Omega A) (k : K F), DifferentiableAt ℝ
      (fun r => constantTerm A dn ω.1 u (cuspLift A ω.1 (0,ω.2.out) k r)) Y)
    (hdv : ∀ (ω : KPMsFixedHaarDisintegration.Omega A) (k : K F), DifferentiableAt ℝ
      (fun r => constantTerm A dn ω.1 v (cuspLift A ω.1 (0,ω.2.out) k r)) Y)
    (hpuPlus : MemLp (Function.uncurry puPlus) 2 (β.prod dk))
    (hpuMinus : MemLp (Function.uncurry puMinus) 2 (β.prod dk))
    (hpvPlus : MemLp (Function.uncurry pvPlus) 2 (β.prod dk))
    (hpvMinus : MemLp (Function.uncurry pvMinus) 2 (β.prod dk)) :
    constantFlux A dn β dk u v Y =
      fourWaveFlux A β dk z t Y puPlus puMinus pvPlus pvMinus := by
  have hmono (r : ℝ) (hr : Y ≤ r) : KPMsFixedHaarDisintegration.AdmissibleCutoff A r := by
    refine ⟨lt_of_lt_of_le hY.1 hr, hY.2.trans ?_⟩
    exact div_le_div_of_nonneg_right (Real.log_le_log hY.1 hr) (by positivity)
  have hpoint (ω : KPMsFixedHaarDisintegration.Omega A) (k : K F) :
      wronskian
        (fun r => constantTerm A dn ω.1 u (cuspLift A ω.1 (0,ω.2.out) k r))
        (fun r => constantTerm A dn ω.1 v (cuspLift A ω.1 (0,ω.2.out) k r)) Y =
      (z-t)*Complex.exp (((1 : ℂ)/3+z+t)*(Real.log Y : ℂ))*(star (puPlus ω k)*pvPlus ω k)+
      ((1 : ℂ)/3+z+t)*Complex.exp ((z-t)*(Real.log Y : ℂ))*(star (puPlus ω k)*pvMinus ω k)-
      ((1 : ℂ)/3+z+t)*Complex.exp ((t-z)*(Real.log Y : ℂ))*(star (puMinus ω k)*pvPlus ω k)+
      (t-z)*Complex.exp ((-(1 : ℂ)/3-z-t)*(Real.log Y : ℂ))*(star (puMinus ω k)*pvMinus ω k) := by
    have eu := hcu ω k Y hY
    have ev := hcv ω k Y hY
    have du := ray_deriv (hdu ω k)
      (((wave_deriv ((2 : ℂ)/3+star z) Y hY.1).mul_const (puPlus ω k)).add
        ((wave_deriv ((1 : ℂ)/3-star z) Y hY.1).mul_const (puMinus ω k))
        |>.differentiableAt.hasDerivAt)
      (fun r hr => hcu ω k r (hmono r hr))
    have dv := ray_deriv (hdv ω k)
      (((wave_deriv ((2 : ℂ)/3+t) Y hY.1).mul_const (pvPlus ω k)).add
        ((wave_deriv ((1 : ℂ)/3-t) Y hY.1).mul_const (pvMinus ω k))
        |>.differentiableAt.hasDerivAt)
      (fun r hr => hcv ω k r (hmono r hr))
    rw [wronskian, du, dv, eu, ev]
    exact expansion z t Y hY.1 _ _ _ _
  unfold constantFlux fourWaveFlux angularPairing
  simp_rw [hpoint]
  exact nested_four β dk _ _ _ _ _ _ _ _
    (hpuPlus.star.integrable_mul hpvPlus)
    (hpuPlus.star.integrable_mul hpvMinus)
    (hpuMinus.star.integrable_mul hpvPlus)
    (hpuMinus.star.integrable_mul hpvMinus)

def nonconstantFlux
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (D : KPMsFixedHaarDisintegration.Disintegration A R P)
    (dn : Measure (KPCompactFourier.AdditiveQuotient F)) (dk : Measure (K F))
    (u v : Cover F ζ hζ → ℂ) (Y : ℝ) : ℂ :=
  ∫ ω, ∫ x, ∫ k, wronskian
    (fun r => u (cuspLift A x.1 x.2.out k r) -
      constantTerm A dn x.1 u (cuspLift A x.1 x.2.out k r))
    (fun r => v (cuspLift A x.1 x.2.out k r) -
      constantTerm A dn x.1 v (cuspLift A x.1 x.2.out k r)) Y
    ∂dk ∂D.unipotent ω ∂KPMsFixedHaarDisintegration.probability A D.beta

end Atlas
end DedekindZetaZeroFree.KPMsGreenConstantFlux

namespace DedekindZetaZeroFree

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspFrames.CubicCoveredRayCoordinates
section









open _root_.DedekindZetaZeroFree.KPMsGreenFlux.FiniteSlabFullAngularHaar renaming compactSubgroup_eq_origin_stabilizer → compactSubgroup_eq_origin_stabilizer
open _root_.DedekindZetaZeroFree.KPContSectorArchSphericalFibers renaming mem_KInfinity_iff_stab → mem_KInfinity_iff_stab
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualFrames renaming archBasepoint_rational_mul → archBasepoint_rational_mul
noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.KPMsGreenFlux.ActualFrames
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

 theorem balancedArch_eq_section (p : KPCuspCharts.Cross F) (t : ℝ)
    (r : ℝ) (hr : KPMsFixedHaarDisintegration.logHeight (F := F) r = t) :
    balancedArch (ζ := ζ) (hζ := hζ) p 1 r =
      KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ (KPCuspCharts.toArch F (p,t)) := by
  funext w
  simp only [balancedArch, Pi.one_apply, OneMemClass.coe_one, mul_one, hr,
    KPContSectorArchSphericalFibers.iwasawaSection]
  congr 1
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [KPCplxCharacterHaar.upperUnipotent, KPCplxCharacterHaar.diagonal,
      KPContSectorArchSphericalFibers.sectionGL, KPArithmeticAction.hyperbolicGLSection,
      KPContSectorArchSphericalFibers.infinitePlaceEquiv, KPCuspCharts.toArch,
      KPArch.height, Matrix.mul_apply, Fin.sum_univ_two] <;> rfl

theorem admissibleFrame_eq_actualCuspLift
    (Y : ℝ) (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y)
    (j : Cusps A) (x : X F ζ hζ) (g : Cover F ζ hζ)
    (hg : AdmissibleFrame A j Y x g) :
    ∃ (p : KPCuspCharts.Cross F) (k : K F) (r : ℝ)
      (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup),
      Y < r ∧ 0 < r ∧ g = KPBoundedCuspFrames.actualCuspLift A j p k r *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val.val := by
  obtain ⟨a,p,t,ε,u,ht,ha,he⟩ := hg.2
  let r := Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t)
  have hd : 0 < (2 * (KPCuspLogShape.dimension F : ℝ)) := by
    have h := KPCuspLogShape.dimension_pos F hF
    positivity
  have hr : KPMsFixedHaarDisintegration.logHeight (F := F) r = t := by
    unfold KPMsFixedHaarDisintegration.logHeight r
    rw [Real.log_exp]
    have hdne : (KPCuspLogShape.dimension F : ℝ) ≠ 0 := by
      have hp := KPCuspLogShape.dimension_pos F hF
      exact_mod_cast ne_of_gt hp
    field_simp [hdne]
  have hYr : Y < r := by
    have hlog : Real.log Y < 2 * (KPCuspLogShape.dimension F : ℝ) * t := by
      simpa only [mul_comm t] using (div_lt_iff₀ hd).mp ht
    have hx := Real.exp_lt_exp.mpr hlog
    rwa [Real.exp_log hY.1] at hx
  let a₀ := archRational F ((A.cuspAtlas j.1).representative j.2) *
    balancedArch (ζ := ζ) (hζ := hζ) p 1 r
  have hbase : KPMsFixedHaarDisintegration.archBasepoint F a₀ =
      KPMsFixedHaarDisintegration.archBasepoint F a := by
    dsimp only [a₀]
    rw [archBasepoint_rational_mul, balancedArch_eq_section p t r hr,
      KPContSectorArchSphericalFibers.archBasepoint_iwasawaSection]
    exact ha.symm
  obtain ⟨κ,hκ⟩ := (KPContSectorArchSphericalFibers.archBasepoint_eq_iff F a₀ a).mp hbase
  let k : K F := fun w => ⟨κ.val w, by
    rw [compactSubgroup_eq_origin_stabilizer]
    have hw := (mem_KInfinity_iff_stab F κ.val).mp κ.property
    have hi := (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ).left_inv w
    have hww : KPCusp.complexPlace F (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ w) = w := hi
    have hkw := hw (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ w)
    rw [hww] at hkw
    exact hkw⟩
  have hk : balancedArch (ζ := ζ) (hζ := hζ) p k r =
      balancedArch (ζ := ζ) (hζ := hζ) p 1 r * κ.val := by
    funext w
    simp only [balancedArch, Pi.mul_apply, Pi.one_apply, OneMemClass.coe_one, mul_one]
    rfl
  refine ⟨p,k,r,ε,u,hYr,Real.exp_pos _,?_⟩
  rw [KPBoundedCuspFrames.actualCuspLift_arch_finite_formula, hk, ← mul_assoc]
  change g = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (a₀ * κ.val) *
    (A.representative j.1).val * KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val.val
  rw [← hκ]
  exact he

end DedekindZetaZeroFree.KPMsGreenFlux.ActualFrames

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.AutomorphicFlowWordCalculus
section







noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory Filter
namespace DedekindZetaZeroFree.KPMsGreenFlux.IntrinsicAveraging
open KPSmoothActualFlowData
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

def pullback (f : X F ζ hζ → ℂ) (g : Cover F ζ hζ) : ℂ :=
  f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)

theorem pullback_rational (f : X F ζ hζ → ℂ)
    (γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ) (g : Cover F ζ hζ) :
    pullback f (γ.val * g) = pullback f g := by
  apply congrArg f
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  simpa using γ.property

theorem pullback_word (f : X F ζ hζ → ℂ) (word : List (B F)) :
    word.foldr (fun b v => rightDerivative F ζ hζ b.1 b.2 v) (pullback f) =
      pullback (wordDerivative F ζ hζ word f) := by
  funext g
  induction word generalizing g with
  | nil => rfl
  | cons b word ih =>
    change deriv _ 0 = deriv _ 0
    congr 1
    funext t
    exact ih _

theorem word_flow_hasDerivAt (f : X F ζ hζ → ℂ)
    (hf : SmoothAutomorphic F ζ hζ f) (word : List (B F)) (b : B F)
    (g : Cover F ζ hζ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => pullback (wordDerivative F ζ hζ word f)
      (g * archimedeanInsertion F ζ hζ (flow F b s)))
      (pullback (wordDerivative F ζ hζ (b :: word) f)
        (g * archimedeanInsertion F ζ hζ (flow F b t))) t := by
  let y := g * archimedeanInsertion F ζ hζ (flow F b t)
  have hd : HasDerivAt (fun s : ℝ => pullback (wordDerivative F ζ hζ word f)
      (y * archimedeanInsertion F ζ hζ (flow F b s)))
      (pullback (wordDerivative F ζ hζ (b :: word) f) y) (t - t) := by
    rw [sub_self]
    exact KPMsClearedTruncationL2.ActualWordLinearity.word_hasDerivAt_flow
      F ζ hζ f hf word b (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ y)
  have hd' := hd.comp_sub_const t t
  convert hd' using 1
  funext s
  dsimp [y]
  rw [mul_assoc, ← (archimedean_insertion_properties F ζ hζ).2.1,
    ← (flow_properties F b).2.1, add_sub_cancel]

end DedekindZetaZeroFree.KPMsGreenFlux.IntrinsicAveraging

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.FiniteLevelFlowJets
section







noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology
open MeasureTheory Filter
namespace DedekindZetaZeroFree.KPMsGreenFlux.IntrinsicAveraging
open KPSmoothActualFlowData
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

def wordIntegrand (j : Cusps A) (f : X F ζ hζ → ℂ) (word : List (B F))
    (q : KPCompactFourier.AdditiveQuotient F) (g : Cover F ζ hζ) : ℂ :=
  pullback (wordDerivative F ζ hζ word f)
    (cuspRepresentative A j * KPGlobalTorusFunctionData.N F ζ hζ
      (KPCompactFourier.representative F q) * (cuspRepresentative A j)⁻¹ * g)

theorem wordIntegrand_flow_hasDerivAt
    (j : Cusps A) (f : X F ζ hζ → ℂ) (hf : SmoothAutomorphic F ζ hζ f)
    (word : List (B F)) (b : B F) (g : Cover F ζ hζ) (q) (t : ℝ) :
    HasDerivAt (fun s : ℝ => wordIntegrand A j f word q
      (g * archimedeanInsertion F ζ hζ (flow F b s)))
      (wordIntegrand A j f (b :: word) q
        (g * archimedeanInsertion F ζ hζ (flow F b t))) t := by
  simpa only [wordIntegrand, mul_assoc] using word_flow_hasDerivAt f hf word b
    (cuspRepresentative A j * KPGlobalTorusFunctionData.N F ζ hζ
      (KPCompactFourier.representative F q) * (cuspRepresentative A j)⁻¹ * g) t

end DedekindZetaZeroFree.KPMsGreenFlux.IntrinsicAveraging

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.SharpTruncation.FrameSpectralEquations
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology BigOperators
open MeasureTheory

namespace DedekindZetaZeroFree.KPMsGreenFlux.IntrinsicFrameSpectral

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

 theorem smooth_intrinsic_scalar
    (f : Cover F ζ hζ → ℂ) (hs : Smooth F ζ hζ f)
    (hr : ∀ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, ∀ g,
      f (γ.val * g) = f g) :
    ∃ f₀ : X F ζ hζ → ℂ, KPSmoothActualFlowData.SmoothAutomorphic F ζ hζ f₀ ∧
      IntrinsicAveraging.pullback f₀ = f := by
  let f₀ : X F ζ hζ → ℂ := Quotient.lift f (by
    intro a b hab
    have hm := QuotientGroup.rightRel_apply.mp hab
    have he := hr ⟨b * a⁻¹, hm⟩ a
    simpa using he.symm)
  have hp : IntrinsicAveraging.pullback f₀ = f := rfl
  refine ⟨f₀, ⟨?_, ?_⟩, hp⟩
  · letI := QuotientGroup.rightRel (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ)
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact hs.1
  · intro x
    induction x using Quotient.inductionOn with
    | h g => exact hs.2 g

 theorem finitePart_eq_chart : KPGlobalTorusFunctionData.finitePart F ζ hζ =
    KPSmoothLocalQuotientCharts.finiteSubgroup F ζ hζ := by
  unfold KPGlobalTorusFunctionData.finitePart KPSmoothLocalQuotientCharts.finiteSubgroup
  congr 1
  ext x
  simp [KPSmoothLocalQuotientCharts.finiteTuples, Subgroup.mem_iInf, MonoidHom.mem_ker]

end DedekindZetaZeroFree.KPMsGreenFlux.IntrinsicFrameSpectral

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.BoundaryFlux.AngularConormalDescent
section










noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology ENNReal NNReal BigOperators
open MeasureTheory
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.IntrinsicFrameSpectral renaming finitePart_eq_chart → finitePart_eq_chart
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming finite_projection → finite_projection
open _root_.DedekindZetaZeroFree.KPBoundedCuspFrames renaming rationalHom_product → rationalHom_product
open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming projective_action_mk → projective_action_mk
open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming projective_action_mul → projective_action_mul
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualFrames renaming insertion_commutes → insertion_commutes
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualFrames renaming finiteSubgroup_eq → finiteSubgroup_eq
namespace DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

 theorem intrinsic_level
    (f : Cover F ζ hζ → ℂ) (ha : AutomorphicAtLevel (U := U) f)
    (f₀ : X F ζ hζ → ℂ) (hp : IntrinsicAveraging.pullback f₀ = f) :
    ∃ J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      ∀ g (b : KPGlobalTorusFunctionData.globalLevel F ζ hζ J),
        f₀ (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (g * b.val)) =
          f₀ (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) := by
  have hfin : KPGlobalTorusFunctionData.finitePart F ζ hζ =
      KPFiniteCuspAtlas.FiniteCover F ζ hζ :=
    (finitePart_eq_chart (F := F) (ζ := ζ) (hζ := hζ)).trans finiteSubgroup_eq
  let e := MulEquiv.subgroupCongr hfin
  have he : Continuous e := continuous_subtype_val.subtype_mk _
  let J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ :=
    ⟨U.toOpenSubgroup.comap e.toMonoidHom he,
      (Homeomorph.setCongr (congrArg (fun H : Subgroup (Cover F ζ hζ) =>
        (H : Set (Cover F ζ hζ))) hfin)).isCompact_preimage.mpr U.isCompact⟩
  refine ⟨J, ?_⟩
  intro g b
  obtain ⟨a,ha',hab⟩ := b.property
  have hU : e a ∈ U.toOpenSubgroup := ha'
  have hab' : (e a).val = b.val := hab
  change IntrinsicAveraging.pullback f₀ (g * b.val) = IntrinsicAveraging.pullback f₀ g
  rw [hp, ← hab']
  exact ha.right_level ⟨e a,hU⟩ g

 theorem rightDerivative_finite_right
    (f : Cover F ζ hζ → ℂ) (b : KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (hf : ∀ g, f (g * b.val) = f g)
    (w : NumberField.InfinitePlace F) (i : Fin 6) (g : Cover F ζ hζ) :
    rightDerivative F ζ hζ w i f (g * b.val) = rightDerivative F ζ hζ w i f g := by
  unfold rightDerivative
  congr 1
  funext t
  rw [mul_assoc, ← (insertion_commutes (F := F) (ζ := ζ) (hζ := hζ)
    (KPSmoothActualFlowData.flow F (w,i) t) b).eq, ← mul_assoc, hf]

 theorem normalRadial_finite_right
    (c g : Cover F ζ hζ) (b : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    NormalCoefficient.normalRadial c (g * b.val) =
      NormalCoefficient.normalRadial c g := by
  simp only [NormalCoefficient.normalRadial, mul_assoc, map_mul, finite_projection, mul_one]

 theorem normalRadialJet_finite_right
    (c g : Cover F ζ hζ) (b : KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (w : NumberField.InfinitePlace F) (i : Fin 6) :
    NormalCoefficient.normalRadialJet c w i (g * b.val) =
      NormalCoefficient.normalRadialJet c w i g := by
  unfold NormalCoefficient.normalRadialJet
  congr 1
  funext t
  rw [mul_assoc, ← (insertion_commutes (F := F) (ζ := ζ) (hζ := hζ)
    (KPSmoothActualFlowData.flow F (w,i) t) b).eq, ← mul_assoc, normalRadial_finite_right]

private theorem normalRadial_central_left (c g : Cover F ζ hζ) (ε : rootsOfUnity 3 F) :
    NormalCoefficient.normalRadial c (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * g) =
      NormalCoefficient.normalRadial c g := by
  have hfin : KPSmoothLocalQuotientCharts.archProjection F ζ hζ
      (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε) = 1 :=
    finite_projection (KPCuspGenuineMonodromy.central F ζ hζ ε)
  simp only [NormalCoefficient.normalRadial, map_mul, hfin, one_mul]

 theorem normalRadialJet_central_left (c g : Cover F ζ hζ)
    (ε : rootsOfUnity 3 F) (w : NumberField.InfinitePlace F) (i : Fin 6) :
    NormalCoefficient.normalRadialJet c w i
      (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * g) =
        NormalCoefficient.normalRadialJet c w i g := by
  unfold NormalCoefficient.normalRadialJet
  congr 1
  funext t
  rw [mul_assoc, normalRadial_central_left]

 theorem continuous_core_integrable
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (Y : ℝ) (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y)
    (f : X F ζ hζ → ℂ) (hc : Continuous f) :
    IntegrableOn f (quotientCore A P Y) R.quotientHaar := by
  let : BorelSpace (X F ζ hζ) := ⟨rfl⟩
  obtain ⟨hk,hm,hfin⟩ := TruncatedL2Geometry.quotientCore_compact_measurable_finite A R P Y hY
  let : IsFiniteMeasure (R.quotientHaar.restrict (quotientCore A P Y)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfin⟩
  obtain ⟨C,hC⟩ := hk.bddAbove_image hc.norm.continuousOn
  apply memLp_one_iff_integrable.mp
  apply MemLp.of_bound hc.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem hm] with x hx
  exact hC ⟨x,hx,rfl⟩

end DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes

end

end
