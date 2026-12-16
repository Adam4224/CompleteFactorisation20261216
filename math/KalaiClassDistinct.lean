module

public import KalaiAcceptedIdeal
public import PrivateRepresentative

@[expose] public section

/-! Astra 6.2. Minimal norms in the printed reduced ideals and uniqueness
of the centered pair within an actual invertible ideal class. -/

noncomputable section
namespace KalaiClassDistinct
open KalaiAcceptedIdeal

variable {D : ℤ}

private theorem eq_norm_form (x : Accepted D) (z : Zsqrtd D) (hz : z ∈ x.ideal) :
    ∃ m : ℤ, z.re = (x.a : ℤ) * m + x.r * z.im ∧
      z.norm = (x.a : ℤ) *
        ((x.a : ℤ) * m ^ 2 + 2 * x.r * m * z.im + x.c * z.im ^ 2) := by
  obtain ⟨m, hm⟩ := (QuadraticIdeals.coordinates D x.a x.r x.divides z).mp hz
  have heq : z.re = (x.a : ℤ) * m + x.r * z.im := by
    linarith only [hm]
  refine ⟨m, heq, ?_⟩
  rw [Zsqrtd.norm_def, heq]
  linear_combination -(z.im ^ 2) * x.equation

private theorem form_lower (x : Accepted D) (m n : ℤ) :
    (x.a : ℤ) * (m ^ 2 - |m| * |n| + n ^ 2) + (x.c - x.a) * n ^ 2 ≤
      (x.a : ℤ) * m ^ 2 + 2 * x.r * m * n + x.c * n ^ 2 := by
  have hr : |2 * x.r| ≤ (x.a : ℤ) := abs_le.mpr ⟨x.lower.le, x.upper⟩
  have hc : -((x.a : ℤ) * |m| * |n|) ≤ 2 * x.r * m * n := calc
    _ ≤ -(|2 * x.r| * |m| * |n|) :=
      neg_le_neg (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hr (abs_nonneg _)) (abs_nonneg _))
    _ = -|2 * x.r * m * n| := by simp only [abs_mul]
    _ ≤ _ := neg_abs_le _
  linarith only [hc]

private theorem norm_second (x : Accepted D) {z : Zsqrtd D} (hz : z ∈ x.ideal)
    (hn : z.im ≠ 0) : (x.a : ℤ) * x.c ≤ z.norm := by
  obtain ⟨m, _, heq⟩ := eq_norm_form x z hz
  let n := z.im
  have hn2 : 1 ≤ n ^ 2 := (one_le_sq_iff_one_le_abs n).mpr (Int.one_le_abs hn)
  have hcross : 1 ≤ m ^ 2 - |m| * |n| + n ^ 2 := by
    have h := sq_nonneg (|m| - |n|)
    have hm2 := sq_nonneg m
    rw [show (|m| - |n|) ^ 2 = |m| ^ 2 - 2 * |m| * |n| + |n| ^ 2 by ring,
      sq_abs, sq_abs] at h
    have htwo : 1 ≤ 2 * (m ^ 2 - |m| * |n| + n ^ 2) := by
      linarith only [h, hm2, hn2]
    omega
  have hq := form_lower x m n
  have hc := mul_le_mul_of_nonneg_left hn2 (sub_nonneg.mpr x.reduced)
  have ha : (0 : ℤ) ≤ x.a := Int.natCast_nonneg _
  have hm := mul_le_mul_of_nonneg_left hcross ha
  have h := show x.c ≤ (x.a : ℤ) * m ^ 2 + 2 * x.r * m * n + x.c * n ^ 2 by
    linarith only [hq, hc, hm]
  rw [heq]
  exact mul_le_mul_of_nonneg_left h ha

theorem minimum_norm (x : Accepted D) {z : Zsqrtd D} (hz : z ∈ x.ideal) (hnz : z ≠ 0) :
    (x.a : ℤ) ^ 2 ≤ z.norm := by
  by_cases hn : z.im = 0
  · obtain ⟨m, hm, heq⟩ := eq_norm_form x z hz
    have hm0 : m ≠ 0 := by
      intro h
      apply hnz
      apply Zsqrtd.ext
      · simpa [h, hn] using hm
      · exact hn
    have hm2 := (one_le_sq_iff_one_le_abs m).mpr (Int.one_le_abs hm0)
    simp only [hn, mul_zero, pow_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at heq
    rw [heq, ← mul_assoc, ← pow_two]
    exact (mul_one _).symm.le.trans
      (mul_le_mul_of_nonneg_left hm2 (sq_nonneg (x.a : ℤ)))
  · have h : (x.a : ℤ) ^ 2 ≤ (x.a : ℤ) * x.c := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left x.reduced (Int.natCast_nonneg _)
    exact h.trans (norm_second x hz hn)

theorem shortest_nonhorizontal (x : Accepted D) {z : Zsqrtd D} (hz : z ∈ x.ideal)
    (hn : z.im ≠ 0) (he : z.norm = (x.a : ℤ) ^ 2) :
    (x.a : ℤ) = x.c ∧ (z.im = 1 ∨ z.im = -1) := by
  have ha : 0 < (x.a : ℤ) := Int.natCast_pos.mpr x.positive
  have hc := norm_second x hz hn
  rw [he, pow_two] at hc
  have hceq := le_antisymm x.reduced (le_of_mul_le_mul_left hc ha)
  refine ⟨hceq, ?_⟩
  obtain ⟨m, _, hform⟩ := eq_norm_form x z hz
  let n := z.im
  have hq : (x.a : ℤ) * m ^ 2 + 2 * x.r * m * n + x.c * n ^ 2 = x.a := by
    apply mul_left_cancel₀ ha.ne'
    rw [← hform, he, pow_two]
  have hlo := form_lower x m n
  rw [hq, ← hceq, sub_self, zero_mul, add_zero] at hlo
  have hm : m ^ 2 - |m| * |n| + n ^ 2 ≤ 1 :=
    le_of_mul_le_mul_left (by simpa only [mul_one] using hlo) ha
  have hident : 4 * (m ^ 2 - |m| * |n| + n ^ 2) =
      (2 * |m| - |n|) ^ 2 + 3 * n ^ 2 := by
    rw [show (2 * |m| - |n|) ^ 2 = 4 * |m| ^ 2 - 4 * |m| * |n| + |n| ^ 2 by ring,
      sq_abs, sq_abs]
    ring
  have hsq : n ^ 2 ≤ 1 := by
    have h : 3 * n ^ 2 ≤ 4 := by linarith only [hident, hm, sq_nonneg (2 * |m| - |n|)]
    omega
  have habs : |n| ≤ 1 := by
    apply le_of_not_gt
    intro h
    have h' : 1 < |n| ^ 2 := by nlinarith only [h, abs_nonneg n]
    rw [sq_abs] at h'
    omega
  have h := abs_le.mp habs
  change n = 1 ∨ n = -1
  omega

private theorem positive_boundary_unique {a r s : ℤ} (ha : 0 < a)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hr' : 2 * r ≤ a) (hs' : 2 * s ≤ a)
    (h : a ∣ r + s) : r = s := by
  obtain ⟨k, hk⟩ := h
  have hkn : 0 ≤ k := by
    by_contra! neg
    have hneg := mul_neg_of_pos_of_neg ha neg
    linarith only [hk, hr, hs, hneg]
  have hku : k ≤ 1 := by
    by_contra! large
    have hlarge := mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ k by omega) ha.le
    linarith only [hk, ha, hr', hs', hlarge]
  interval_cases k <;> simp at hk <;> linarith only [hk, hr, hs, hr', hs']

private theorem horizontal_span {a : ℕ} (z : Zsqrtd D) (hi : z.im = 0)
    (hn : z.norm = (a : ℤ) ^ 2) :
    Ideal.span {z} = Ideal.span {(a : Zsqrtd D)} := by
  rw [Zsqrtd.norm_def, hi] at hn
  have hre : z.re = (a : ℤ) ∨ z.re = -(a : ℤ) := by
    have heq : (z.re - (a : ℤ)) * (z.re + (a : ℤ)) = 0 := by nlinarith only [hn]
    exact (mul_eq_zero.mp heq).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  rcases hre with h | h
  · have hz : z = (a : Zsqrtd D) := by
      apply Zsqrtd.ext
      · simpa only [Zsqrtd.re_natCast] using h
      · simpa only [Zsqrtd.im_natCast] using hi
    rw [hz]
  · have hz : z = -(a : Zsqrtd D) := by
      apply Zsqrtd.ext
      · change z.re = -((a : Zsqrtd D).re)
        simpa only [Zsqrtd.re_natCast] using h
      · change z.im = -((a : Zsqrtd D).im)
        simpa only [Zsqrtd.im_natCast, neg_zero] using hi
    rw [hz, Ideal.span_singleton_neg]

private theorem scalar_mem (x : Accepted D) : (x.a : Zsqrtd D) ∈ x.ideal :=
  (le_sup_left : Ideal.span {(x.a : Zsqrtd D)} ≤ x.ideal)
    (Ideal.subset_span (Set.mem_singleton _))

private theorem shift_mem (x : Accepted D) : QuadraticIdeals.shift D x.r ∈ x.ideal :=
  (le_sup_right : Ideal.span {QuadraticIdeals.shift D x.r} ≤ x.ideal)
    (Ideal.subset_span (Set.mem_singleton _))

/-- Distinct accepted pairs cannot represent the same class. The proof
compares minimum norms in cleared ideals, then applies the two boundary
conventions to the remaining shortest horizontal or nonhorizontal choices. -/
theorem class_injective [IsDomain (Zsqrtd D)] (hD : D ≤ 0) :
    Function.Injective (Accepted.classOf (D := D)) := by
  intro x y hxy
  let R := Zsqrtd D
  have hxa : (x.a : R) ≠ 0 := Nat.cast_ne_zero.mpr x.positive.ne'
  have hp : 0 < (x.a : ℤ) := Int.natCast_pos.mpr x.positive
  have hq : 0 < (y.a : ℤ) := Int.natCast_pos.mpr y.positive
  have hprod : x.ideal * PrivateIdealNorm.conjugate x.ideal = Ideal.span {(x.a : R)} := by
    simpa only [PrivateIdealNorm.witness, Int.cast_natCast] using x.norm_witness
  obtain ⟨_, z, _, _, hscale⟩ :=
    PrivateRepresentative.clear (x.a : R) x.integral_eq y.integral_eq hprod hxy
  have hscale' : Ideal.span {((x.a : ℤ) : R)} * y.ideal = Ideal.span {z} * x.ideal := by
    simpa only [Int.cast_natCast] using hscale
  have hn := PrivateIdealNorm.cleared hD x.ideal y.ideal z hp.le hq.le
    x.norm_witness y.norm_witness hscale'
  have hz : z.norm = (x.a : ℤ) * (y.a : ℤ) := by
    apply mul_right_cancel₀ hp.ne'
    nlinarith only [hn]
  have hzp : 0 < z.norm := hz ▸ mul_pos hp hq
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hzp
  have zm : z ∈ y.ideal := by
    have hmem : z * (x.a : R) ∈ Ideal.span {z} * x.ideal :=
      Ideal.mem_span_singleton_mul.mpr ⟨_, scalar_mem x, rfl⟩
    rw [← hscale] at hmem
    obtain ⟨w, hw, he⟩ := Ideal.mem_span_singleton_mul.mp hmem
    have hzw : w = z := mul_left_cancel₀ hxa (he.trans (mul_comm _ _))
    exact hzw ▸ hw
  have hmem : (x.a : R) * (y.a : R) ∈ Ideal.span {z} * x.ideal := by
    rw [← hscale]
    exact Ideal.mem_span_singleton_mul.mpr ⟨_, scalar_mem y, rfl⟩
  obtain ⟨w, wm, hw⟩ := Ideal.mem_span_singleton_mul.mp hmem
  have hwstar : w = star z := by
    apply mul_left_cancel₀ hz0
    rw [hw, ← Zsqrtd.norm_eq_mul_conj, hz]
    push_cast
    rfl
  have hwnorm : w.norm = (x.a : ℤ) * (y.a : ℤ) := by rw [hwstar, Zsqrtd.norm_conj, hz]
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, Zsqrtd.norm_zero] at hwnorm
    linarith only [hwnorm, mul_pos hp hq]
  have hle := minimum_norm x wm hw0
  have hge := minimum_norm y zm hz0
  rw [hwnorm, pow_two] at hle
  rw [hz, pow_two, mul_comm (x.a : ℤ)] at hge
  have hae : (x.a : ℤ) = y.a :=
    le_antisymm (le_of_mul_le_mul_left hle hp) (le_of_mul_le_mul_left hge hq)
  have ha : x.a = y.a := by exact_mod_cast hae
  have hzx : z.norm = (x.a : ℤ) ^ 2 := by rw [hz, ← hae, pow_two]
  by_cases hi : z.im = 0
  · rw [horizontal_span z hi hzx] at hscale
    exact Accepted.ideal_injective ((Ideal.span_singleton_mul_right_injective hxa hscale).symm)
  · have hwi : w.im ≠ 0 := by
      have imEq := congrArg Zsqrtd.im hwstar
      change w.im = -z.im at imEq
      rwa [imEq, neg_ne_zero]
    have hwn : w.norm = (x.a : ℤ) ^ 2 := by rw [hwnorm, ← hae, pow_two]
    have hzy : z.norm = (y.a : ℤ) ^ 2 := by rw [hz, hae, pow_two]
    obtain ⟨hcx, _⟩ := shortest_nonhorizontal x wm hwi hwn
    obtain ⟨hcy, hzi⟩ := shortest_nonhorizontal y zm hi hzy
    have hmem' : z * QuadraticIdeals.shift D x.r ∈ Ideal.span {(x.a : R)} * y.ideal := by
      rw [hscale]
      exact Ideal.mem_span_singleton_mul.mpr ⟨_, shift_mem x, rfl⟩
    obtain ⟨v, _, hv⟩ := Ideal.mem_span_singleton_mul.mp hmem'
    have him : (x.a : ℤ) * v.im = z.re + z.im * x.r := by
      have him := congrArg (fun t : Zsqrtd D => t.im) hv
      change (x.a : ℤ) * v.im + 0 * v.re = z.re * 1 + z.im * x.r at him
      simpa only [zero_mul, add_zero, mul_one] using him
    obtain ⟨m, hm, _⟩ := eq_norm_form y z zm
    have hsum : (x.a : ℤ) ∣ x.r + y.r := by
      rw [← hae] at hm
      rcases hzi with h | h
      · refine ⟨v.im - m, ?_⟩
        rw [h, one_mul] at him
        rw [h, mul_one] at hm
        linarith only [hm, him]
      · refine ⟨m - v.im, ?_⟩
        rw [h, neg_one_mul] at him
        rw [h, mul_neg_one] at hm
        linarith only [hm, him]
    have hr := positive_boundary_unique hp (x.boundary hcx) (y.boundary hcy) x.upper
      (hae ▸ y.upper) hsum
    exact Accepted.ext ha hr (hcx.symm.trans (hae.trans hcy))

end KalaiClassDistinct

#print axioms KalaiClassDistinct.minimum_norm
#print axioms KalaiClassDistinct.shortest_nonhorizontal
#print axioms KalaiClassDistinct.class_injective
