module

public import BitTapeRetryMean

@[expose] public section

/-! A countable partition of stopping histories can select a different
continuation on each piece. A common expected bound on continuations
still applies after selection, at the actual unread offset. -/
noncomputable section
namespace BitTape.Fair
open MeasureTheory BitZFair
open scoped ENNReal Function

theorem Determined.map {q : ℕ} {E : Set Stream} (h : Determined q E) :
    (law.restrict E).map (drop q)=law E • law := by
  ext S hs
  rw [Measure.map_apply (measurable_drop q) hs,Measure.restrict_apply (measurable_drop q hs),
    Set.inter_comm,h.mass hs,smul_apply,smul_eq_mul]

theorem Determined.integral {q : ℕ} {E : Set Stream} (h : Determined q E)
    {f : Stream → ℝ≥0∞} (a : Measurable f) :
    (∫⁻ w, E.indicator (fun v => f (drop q v)) w ∂law) = law E * ∫⁻ w, f w ∂law := by
  rw [lintegral_indicator h.measurable,←lintegral_map a (measurable_drop q),h.map,
    lintegral_smul_measure,smul_eq_mul]

variable {ι : Type} [Countable ι] {H : ι → Set Stream} {q : ι → ℕ}
theorem select (hd : Pairwise (Disjoint on H)) (hp : ∀ i, Determined (q i) (H i))
    {f : ι → Stream → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) {b : ℝ≥0∞}
    (hb : ∀ i, (∫⁻ w,f i w ∂law) ≤ b) :
    ∃ g : Stream → ℝ≥0∞, Measurable g ∧ (∫⁻ w, g w ∂law) ≤ b ∧
      ∀ i w, w∈H i → f i (drop (q i) w) ≤ g w := by
  classical
  let p := fun i => (H i).indicator (fun w => f i (drop (q i) w))
  have m : ∀ i,Measurable (p i) := fun i =>
    ((hf i).comp (measurable_drop _)).indicator (hp i).measurable
  refine ⟨fun w => ∑' i,p i w,Measurable.tsum m,?_,?_⟩
  · rw [lintegral_tsum (fun i => (m i).aemeasurable)]
    calc
      _ = ∑' i,law (H i) * ∫⁻ w,f i w ∂law := tsum_congr fun i => (hp i).integral (hf i)
      _ ≤ ∑' i,law (H i)*b := tsum_le_tsum fun i => mul_le_mul_of_nonneg_left (hb i) (by positivity)
      _ ≤ b := by
        rw [ENNReal.tsum_mul_right,←measure_iUnion hd (fun i => (hp i).measurable)]
        exact (mul_le_mul_of_nonneg_right (prob_le_one (μ:=law) (s:=⋃ i,H i)) (show 0 ≤ b by positivity)).trans_eq (one_mul _)
  · intro i w h
    have e : f i (drop (q i) w)=p i w := (Set.indicator_of_mem h (fun z => f i (drop (q i) z))).symm
    rw [e]
    exact le_tsum (fun i => p i w) i

theorem drop_ae {P : Stream → Prop} (h : ∀ᵐ w ∂law,P w) (p : ℕ) :
    ∀ᵐ w ∂law, P (drop p w) :=
  ae_of_ae_map (measurable_drop p).aemeasurable (by rwa [drop_law] : ∀ᵐ v ∂law.map (drop p), P v)

theorem select_ae {P : ι → Stream → Prop} (h : ∀ i,∀ᵐ w ∂law,P i w) (q : ι → ℕ) :
    ∀ᵐ w ∂law,∀ i, P i (drop (q i) w) :=
  ae_all_iff.mpr fun i => drop_ae (h i) (q i)

end BitTape.Fair
#print axioms BitTape.Fair.select
#print axioms BitTape.Fair.select_ae
