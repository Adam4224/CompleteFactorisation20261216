-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0408
public import DZ436.P0404
public import DZ436.P0379
public import DZ436.P0302
public import DZ436.P0397
public import Mathlib
public import DZ436.P0385
public import DZ436.P0394
public import DZ436.P0422

@[expose] public section

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.Coefficients.DivisorRectanglesAndEpsilonEnergyBounds
section









section

noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.OriginFinite
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

def divisorBin (P : ℝ) : Finset (Ideal (𝓞 F)) :=
  (boundedNormIdeals F (2 * P)).filter (ErrorRectangles.InBin P)

def quotientCoefficient (C : Context Q) (u : Ideal (𝓞 F)) : ℂ :=
  C.lam (C.d * u) / (Real.sqrt (norm u) : ℂ)

def weightedDivisorBlock (C : Context Q) (e f g a : Ideal (𝓞 F)) : ℂ :=
  C.pairSum fun p hp =>
    if f ∣ p.1 ∧ g ∣ p.2 then
      quotientCoefficient C p.1 * star (quotientCoefficient C p.2) *
        C.primitive p hp e * C.primitive p hp a
    else 0

private lemma bin_unique {X P R : ℝ} {f : Ideal (𝓞 F)}
    (hP : P ∈ ErrorRectangles.scales X) (hR : R ∈ ErrorRectangles.scales X)
    (hp : ErrorRectangles.InBin P f) (hr : ErrorRectangles.InBin R f) : P = R := by
  have power {S : ℝ} (hS : S ∈ ErrorRectangles.scales X) : ∃ i : ℕ, S = 2 ^ i := by
    rcases Finset.mem_insert.mp hS with h | h
    · exact ⟨0, by simpa using h⟩
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact ⟨i, hi.symm⟩
  obtain ⟨i, rfl⟩ := power hP
  obtain ⟨j, rfl⟩ := power hR
  have step {i j : ℕ} (hij : i < j) : 2 * (2 : ℝ) ^ i ≤ (2 : ℝ) ^ j := by
    calc
      _ = (2 : ℝ) ^ (i+1) := by rw [pow_succ'];
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hij
  have nonone {j : ℕ} (hj : 0 < j) : (2 : ℝ) ^ j ≠ 1 := by
    have hh : (2 : ℝ) ≤ 2 ^ j := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj)
    linarith
  rcases lt_trichotomy i j with hij | hij | hij
  · have hj := nonone (by omega : 0 < j)
    have hl : (2 : ℝ) ^ j < norm f := by simpa [hj] using hr.2.1
    have hh := step hij
    linarith [hp.2.2]
  · rw [hij]
  · have hi := nonone (by omega : 0 < i)
    have hl : (2 : ℝ) ^ i < norm f := by simpa [hi] using hp.2.1
    have hh := step hij
    linarith [hr.2.2]

private lemma product_unique {u v a b x y : Ideal (𝓞 F)}
    (huv : u ⊔ v = ⊤) (ha : a ∣ u) (hb : b ∣ v) (hx : x ∣ u) (hy : y ∣ v)
    (heq : a*b = x*y) : a = x ∧ b = y := by
  have hrel : IsRelPrime u v := by
    intro z hz hz'
    apply Ideal.isUnit_iff.mpr
    apply top_unique
    rw [← huv]
    exact sup_le (Ideal.dvd_iff_le.mp hz) (Ideal.dvd_iff_le.mp hz')
  have hax : a ∣ x := (hrel.of_dvd_left ha |>.of_dvd_right hy).dvd_of_dvd_mul_right
    (heq ▸ dvd_mul_right a b)
  have hxa : x ∣ a := (hrel.of_dvd_left hx |>.of_dvd_right hb).dvd_of_dvd_mul_right
    (heq.symm ▸ dvd_mul_right x y)
  have hby : b ∣ y := (hrel.symm.of_dvd_left hb |>.of_dvd_right hx).dvd_of_dvd_mul_left
    (heq ▸ dvd_mul_left b a)
  have hyb : y ∣ b := (hrel.symm.of_dvd_left hy |>.of_dvd_right ha).dvd_of_dvd_mul_left
    (heq.symm ▸ dvd_mul_left y x)
  exact ⟨dvd_antisymm hax hxa, dvd_antisymm hby hyb⟩

private lemma bin_filter_eq (C : Context Q) {B : ℝ} {p : Ideal (𝓞 F) × Ideal (𝓞 F)}
    (hp : p ∈ C.pairs) {P : ℝ × ℝ} (hP : P ∈ Origin.rectangles C B)
    (i : Fin 2) :
    (divisorBin (F := F) (if i = 0 then P.1 else P.2)).filter
        (fun f => f ∣ (if i = 0 then p.1 else p.2)) =
      (idealDivisors (if i = 0 then p.1 else p.2)).filter
        (ErrorRectangles.InBin (if i = 0 then P.1 else P.2)) := by
  have hpv := (Finset.mem_filter.mp hp).2
  have h0 : (if i = 0 then p.1 else p.2) ≠ ⊥ := by split_ifs <;> exact (by first | exact hpv.hu0 | exact hpv.hv0)
  ext f
  simp only [divisorBin, Finset.mem_filter, mem_boundedNormIdeals,
    mem_idealDivisors h0]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.2.2.2, h.2⟩, h.1⟩⟩

private lemma sum_if_out {α : Type*} (s : Finset α) (P : Prop) [Decidable P]
    (f : α → ℂ) : (if P then ∑ i ∈ s, f i else 0) = ∑ i ∈ s, if P then f i else 0 := by
  split_ifs <;> simp [*]

private lemma density_rectangles (C : Context Q) (B : ℝ)
    (hgeometry : Origin.ShortGeometry C B)
    {p : Ideal (𝓞 F) × Ideal (𝓞 F)} (hp : p ∈ C.pairs)
    {e : Ideal (𝓞 F)} (he : e ∈ C.mobiusDivisors) :
    Context.originDivisors (p.1 * p.2) (C.Z1 B e) =
      ∑ P ∈ Origin.rectangles C B,
        ∑ f ∈ divisorBin (F := F) P.1, ∑ g ∈ divisorBin (F := F) P.2,
          if f ∣ p.1 ∧ g ∣ p.2 ∧ norm (f*g) ≤ C.Z1 B e then
            (UniqueFactorizationMonoid.moebius (f*g) : ℂ) else 0 := by
  have hpv := (Finset.mem_filter.mp hp).2
  rw [Context.originDivisors, Finset.sum_filter,
    LargeDirectDictionary.sum_divisors_mul _ _ hpv.hu0 hpv.hv0 hpv.huv]
  have hrestrict : ∀ P ∈ Origin.rectangles C B,
      (∑ f ∈ divisorBin (F := F) P.1, ∑ g ∈ divisorBin (F := F) P.2,
        if f ∣ p.1 ∧ g ∣ p.2 ∧ norm (f*g) ≤ C.Z1 B e then
          (UniqueFactorizationMonoid.moebius (f*g) : ℂ) else 0) =
      ∑ f ∈ idealDivisors p.1, ∑ g ∈ idealDivisors p.2,
        if ErrorRectangles.InBin P.1 f ∧ ErrorRectangles.InBin P.2 g ∧
            norm (f*g) ≤ C.Z1 B e then
          (UniqueFactorizationMonoid.moebius (f*g) : ℂ) else 0 := by
    intro P hP
    have h1 := bin_filter_eq C hp hP (0 : Fin 2)
    have h2 := bin_filter_eq C hp hP (1 : Fin 2)
    simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false] at h1 h2
    calc
      _ = ∑ f ∈ (divisorBin (F := F) P.1).filter (fun f => f ∣ p.1),
          ∑ g ∈ (divisorBin (F := F) P.2).filter (fun g => g ∣ p.2),
            if norm (f*g) ≤ C.Z1 B e then (UniqueFactorizationMonoid.moebius (f*g) : ℂ) else 0 := by
        simp only [Finset.sum_filter, ← sum_if_out]
        apply Finset.sum_congr rfl
        intro f hf
        by_cases h : f ∣ p.1 <;> simp [h, ite_and]
      _ = _ := by
        rw [h1, h2]
        simp only [Finset.sum_filter, ← sum_if_out]
        apply Finset.sum_congr rfl
        intro f hf
        by_cases h : ErrorRectangles.InBin P.1 f <;> simp [h, ite_and]
  rw [Finset.sum_congr rfl hrestrict]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f hf
  conv_rhs =>
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g hg
  by_cases hshort : norm (f*g) ≤ C.Z1 B e
  · have had := (mem_idealDivisors hpv.hu0).mp hf
    have hbd := (mem_idealDivisors hpv.hv0).mp hg
    have hfg : f*g ∈ idealDivisors (p.1*p.2) :=
      (mem_idealDivisors (mul_ne_zero hpv.hu0 hpv.hv0)).mpr (mul_dvd_mul had hbd)
    obtain ⟨x, y, hxy, hx, hy, P, hP, hPx, hPy⟩ := hgeometry e he p hp (f*g) hfg hshort
    obtain ⟨rfl, rfl⟩ := product_unique hpv.huv had hbd hx hy hxy
    symm
    rw [Finset.sum_eq_single P]
    · simp [hshort, hPx, hPy]
    · intro R hR hne
      have hRs := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1
      have hPs := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1
      by_cases hRf : ErrorRectangles.InBin R.1 f
      · by_cases hRg : ErrorRectangles.InBin R.2 g
        · exact (hne (Prod.ext (bin_unique hRs.1 hPs.1 hRf hPx)
            (bin_unique hRs.2 hPs.2 hRg hPy))).elim
        · simp [hRg]
      · simp [hRf]
    · intro hnmem
      exact (hnmem hP).elim
  · simp [hshort]

private lemma coefficient_quotient (C : Context Q) (p : Ideal (𝓞 F) × Ideal (𝓞 F)) :
    C.coefficient p / (Real.sqrt (norm (p.1*p.2)) : ℂ) =
      quotientCoefficient C p.1 * star (quotientCoefficient C p.2) := by
  have hnorm : norm (p.1*p.2) = norm p.1 * norm p.2 := by simp [norm, map_mul]
  rw [hnorm, Real.sqrt_mul (by unfold norm; positivity)]
  simp only [quotientCoefficient, Context.coefficient, star_div₀,
    Complex.star_def, map_mul, Complex.conj_ofReal, div_mul_div_comm, Complex.ofReal_mul]

private lemma pairSum_mul (C : Context Q) (z : ℂ)
    (f : (p : Ideal (𝓞 F) × Ideal (𝓞 F)) → C.ValidPair p → ℂ) :
    C.pairSum (fun p hp => z * f p hp) = z * C.pairSum f := by
  unfold Context.pairSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  split_ifs <;> simp

private lemma pairSum_sum {α : Type*} (C : Context Q) (s : Finset α)
    (f : α → (p : Ideal (𝓞 F) × Ideal (𝓞 F)) → C.ValidPair p → ℂ) :
    C.pairSum (fun p hp => ∑ i ∈ s, f i p hp) =
      ∑ i ∈ s, C.pairSum (f i) := by
  unfold Context.pairSum
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  split_ifs <;> simp

private lemma moebius_norm_le (d : Ideal (𝓞 F)) :
    ‖(UniqueFactorizationMonoid.moebius d : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree d
  · rw [h.moebius_eq]
    push_cast
    simp
  · rw [UniqueFactorizationMonoid.moebius_of_not_squarefree h]
    simp

theorem finite_coefficient_rectangles (C : Context Q) (B : ℝ) (unit : Bool)
    (hN : 1 ≤ C.N) (hn : 1 ≤ norm C.d) (hnN : norm C.d ≤ 2 * C.N)
    (hgeometry : Origin.ShortGeometry C B) :
    ‖Origin.coefficientForm C B unit‖ ≤
      ∑ e ∈ C.mobiusDivisors, ∑ P ∈ Origin.rectangles C B,
        ∑ f ∈ divisorBin (F := F) P.1, ∑ g ∈ divisorBin (F := F) P.2,
          ∑ a ∈ C.reflectedRows B unit, ‖weightedDivisorBlock C e f g a‖ := by
  let w : Ideal (𝓞 F) → Ideal (𝓞 F) → Ideal (𝓞 F) → ℂ := fun e f g =>
    if norm (f*g) ≤ C.Z1 B e then
      (UniqueFactorizationMonoid.moebius e : ℂ) / (norm e : ℂ) *
        (UniqueFactorizationMonoid.moebius (f*g) : ℂ) else 0
  have heq : Origin.coefficientForm C B unit =
      ∑ e ∈ C.mobiusDivisors, ∑ P ∈ Origin.rectangles C B,
        ∑ f ∈ divisorBin (F := F) P.1, ∑ g ∈ divisorBin (F := F) P.2,
          ∑ a ∈ C.reflectedRows B unit, w e f g * weightedDivisorBlock C e f g a := by
    unfold Origin.coefficientForm
    have hrewrite : C.pairSum (fun p hp =>
        (C.coefficient p / (Real.sqrt (norm (p.1*p.2)) : ℂ)) *
          ∑ e ∈ C.mobiusDivisors,
            ((UniqueFactorizationMonoid.moebius e : ℂ) * C.primitive p hp e / (norm e : ℂ)) *
              ∑ a ∈ C.reflectedRows B unit,
                C.primitive p hp a * Context.originDivisors (p.1*p.2) (C.Z1 B e)) =
      C.pairSum (fun p hp =>
        (quotientCoefficient C p.1 * star (quotientCoefficient C p.2)) *
          ∑ e ∈ C.mobiusDivisors,
            ((UniqueFactorizationMonoid.moebius e : ℂ) * C.primitive p hp e / (norm e : ℂ)) *
              ∑ a ∈ C.reflectedRows B unit, C.primitive p hp a *
                ∑ P ∈ Origin.rectangles C B,
                  ∑ f ∈ divisorBin (F := F) P.1, ∑ g ∈ divisorBin (F := F) P.2,
                    if f ∣ p.1 ∧ g ∣ p.2 ∧ norm (f*g) ≤ C.Z1 B e then
                      (UniqueFactorizationMonoid.moebius (f*g) : ℂ) else 0) := by
      unfold Context.pairSum
      apply Finset.sum_congr rfl
      intro p hp
      split_ifs with hpv
      · dsimp only
        rw [coefficient_quotient C p]
        congr 1
        apply Finset.sum_congr rfl
        intro e he
        rw [density_rectangles C B hgeometry hp he]
      · rfl
    rw [hrewrite]
    simp only [Finset.mul_sum, pairSum_sum]
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro P hP
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f hf
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g hg
    apply Finset.sum_congr rfl
    intro a ha
    unfold weightedDivisorBlock
    rw [← pairSum_mul]
    unfold Context.pairSum
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hpv : C.ValidPair p
    · simp only [dif_pos hpv]
      by_cases hdiv : f ∣ p.1 ∧ g ∣ p.2
      · by_cases hshort : norm (f*g) ≤ C.Z1 B e
        · simp only [if_pos hdiv, if_pos (And.intro hdiv.1 (And.intro hdiv.2 hshort)), w, if_pos hshort]
          ring
        · simp [hshort, hdiv, w]
      · simp [hdiv, w, show ¬(f ∣ p.1 ∧ g ∣ p.2 ∧ norm (f*g) ≤ C.Z1 B e) by tauto]
    · simp [hpv]
  have hw : ∀ e ∈ C.mobiusDivisors, ∀ f g, ‖w e f g‖ ≤ 1 := by
    intro e he f g
    have hen : 1 ≤ norm e := by
      unfold norm
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr
        (Ideal.absNorm_eq_zero_iff.not.mpr (ne_bot_of_mem_idealDivisors he))
    dsimp [w]
    split_ifs
    · rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ norm e)]
      calc
        _ ≤ (1 / norm e) * 1 := mul_le_mul
          (div_le_div_of_nonneg_right (moebius_norm_le e) (by linarith))
          (moebius_norm_le (f*g)) (norm_nonneg _) (by positivity)
        _ ≤ 1 := by rw [mul_one]; exact (div_le_one (by linarith)).mpr hen
    · simp
  rw [heq]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro e he
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro P hP
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro f hf
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro g hg
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a ha
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw e he f g)

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.OriginFinite

end

end

section

noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.OriginFinite
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

def divisorIncidence (C : Context Q) (f : Ideal (𝓞 F)) : ℝ :=
  ∑ u ∈ C.columns.filter (fun u => f ∣ u),
    (2 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors u).toFinset.card *
      ‖quotientCoefficient C u‖ ^ 2

private lemma col_data (C : Context Q) {u : Ideal (𝓞 F)} (hu : u ∈ C.columns) :
    u ≠ ⊥ ∧ Squarefree u ∧ u ⊔ c = ⊤ ∧ Squarefree (C.d * u) ∧
      (C.d * u) ⊔ c = ⊤ ∧ Q.cls (C.d * u) = C.g := by
  obtain ⟨ha, hb, hg⟩ := Finset.mem_filter.mp hu
  obtain ⟨hs, hc, -⟩ := (Sieve.mem_idealAdmissibleFinset F c _ _).mp ha
  obtain ⟨hds, hdc, -, -⟩ := (Sieve.mem_paperShell F c _ _).mp hb
  exact ⟨hs.ne_zero, hs, hc, hds, hdc, hg⟩

private lemma valid_iff (C : Context Q) {u v : Ideal (𝓞 F)}
    (hu : u ∈ C.columns) (hv : v ∈ C.columns) :
    C.ValidPair (u,v) ↔ u ⊔ v = ⊤ ∧ (u ≠ ⊤ ∨ v ≠ ⊤) := by
  obtain ⟨hu0, hus, huc, hdus, hduc, hgu⟩ := col_data C hu
  obtain ⟨hv0, hvs, hvc, hdvs, hdvc, hgv⟩ := col_data C hv
  constructor
  · intro h
    refine ⟨h.huv, ?_⟩
    by_contra hn
    push Not at hn
    exact h.offDiagonal (by simp [hn.1, hn.2])
  · rintro ⟨huv, hoff⟩
    have hdu := IsRelPrime.of_squarefree_mul hdus
    have hdv := IsRelPrime.of_squarefree_mul hdvs
    have hduv : C.d ⊔ u * v = ⊤ :=
      Ideal.isUnit_iff.mp ((hdu.mul_right hdv)
        (Ideal.dvd_iff_le.mpr le_sup_left) (Ideal.dvd_iff_le.mpr le_sup_right))
    have hclass : Q.cls (C.d * u) = Q.cls (C.d * v) := hgu.trans hgv.symm
    have hquot : Q.cls u = Q.cls v := by
      letI := Q.instGroup
      apply mul_left_cancel (a := Q.cls C.d)
      rw [← Q.cls_mul C.d u C.hdc huc, ← Q.cls_mul C.d v C.hdc hvc]
      exact hclass
    refine ⟨hu0, hv0, hus, hvs, huc, hvc, hdus, hdvs, hduc, hdvc,
      huv, hduv, hclass, hquot, ?_⟩
    intro htop
    have hut : u = ⊤ := top_unique (htop.symm.trans_le Ideal.mul_le_left)
    have hvt : v = ⊤ := top_unique (htop.symm.trans_le Ideal.mul_le_right)
    rcases hoff with h | h <;> contradiction

private lemma core_rows (C : Context Q) (B : ℝ) (unit : Bool)
    (hunit : unit = true → B = 1) (hB : 1 ≤ B) :
    C.reflectedCoreRows B unit ⊆ Sieve.idealAdmissibleFinset F c (2 * B) := by
  intro r hr
  cases unit
  · obtain ⟨hr, -⟩ := Finset.mem_filter.mp hr
    obtain ⟨hs, hc, -, hn⟩ := (Sieve.mem_paperShell F c B _).mp hr
    exact (Sieve.mem_idealAdmissibleFinset F c _ _).mpr ⟨hs, hc, hn⟩
  · have hBeq := hunit rfl
    have hrt : r = ⊤ := Finset.mem_singleton.mp (Finset.mem_filter.mp hr).1
    subst r
    apply (Sieve.mem_idealAdmissibleFinset F c _ _).mpr
    refine ⟨by simpa only [← Ideal.one_eq_top] using squarefree_one, by simp, ?_⟩
    simp [hBeq]

 def block (C : Context Q) (U V : Finset (Ideal (𝓞 F)))
    (x y : Ideal (𝓞 F) → ℂ) (r : Ideal (𝓞 F)) : ℂ :=
  ∑ u ∈ U, ∑ v ∈ V, if u ⊔ v = ⊤ then
    x u * star (y v) * (Q.χ u) r * star ((Q.χ v) r) else 0

private lemma block_split (C : Context Q) (f g : Ideal (𝓞 F))
    (x y : Ideal (𝓞 F) → ℂ) (r : Ideal (𝓞 F)) :
    (∑ p ∈ C.pairs, if f ∣ p.1 ∧ g ∣ p.2 then
      x p.1 * star (y p.2) * (Q.χ p.1) r * star ((Q.χ p.2) r) else 0) =
    block C (C.columns.filter (fun u => f ∣ u ∧ u ≠ ⊤))
      (C.columns.filter (fun v => g ∣ v)) x y r +
    block C (C.columns.filter (fun u => f ∣ u ∧ u = ⊤))
      (C.columns.filter (fun v => g ∣ v ∧ v ≠ ⊤)) x y r := by
  simp only [Context.pairs, Finset.sum_filter, Finset.sum_product, block]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  have hi (v) (hv : v ∈ C.columns) := valid_iff C hu hv
  have hout (P : Prop) [Decidable P] (z : Ideal (𝓞 F) → ℂ) :
      (if P then ∑ v ∈ C.columns, z v else 0) =
        ∑ v ∈ C.columns, if P then z v else 0 := by split_ifs <;> simp
  rw [hout, hout, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  rw [hi v hv]
  by_cases hf : f ∣ u <;> by_cases hg : g ∣ v <;>
    by_cases hut : u = ⊤ <;> by_cases hvt : v = ⊤ <;>
    by_cases hc : u ⊔ v = ⊤ <;> simp [hf, hg, hut, hvt, hc]

private lemma weighted_phase (C : Context Q)
    (phase : Ideal (𝓞 F) → Ideal (𝓞 F) → ℂ)
    (hsplit : ∀ e ∈ C.mobiusDivisors, ∀ t ∈ squarefreeBadPool c,
      ∀ p ∈ C.pairs, ∀ hp : Context.ValidPair C p, ∀ r, r ⊔ c = ⊤ →
      C.primitive p hp e * C.primitive p hp (t * r) =
        (phase p.1 (e * t) * (Q.χ p.1) r) *
          star (phase p.2 (e * t) * (Q.χ p.2) r))
    (e t f g r : Ideal (𝓞 F)) (he : e ∈ C.mobiusDivisors)
    (ht : t ∈ squarefreeBadPool c) (hrc : r ⊔ c = ⊤) :
    weightedDivisorBlock C e f g (t*r) =
      ∑ p ∈ C.pairs, if f ∣ p.1 ∧ g ∣ p.2 then
        (quotientCoefficient C p.1 * phase p.1 (e*t)) *
          star (quotientCoefficient C p.2 * phase p.2 (e*t)) *
            (Q.χ p.1) r * star ((Q.χ p.2) r) else 0 := by
  unfold weightedDivisorBlock Context.pairSum
  apply Finset.sum_congr rfl
  intro p hp
  have hpv := (Finset.mem_filter.mp hp).2
  rw [dif_pos hpv]
  dsimp only
  split_ifs with h
  · rw [mul_assoc, hsplit e he t ht p hp hpv r hrc]
    simp only [star_mul]
    ring
  · rfl

private lemma column_operator (D : Sieve.AllIndexNormalizedFamilyData Q)
    (C : Context Q) (hCD : C.D = D) (hN : 1 ≤ C.N)
    (K : ℝ) (hop : ∀ C : Context Q, C.D = D → 1 ≤ C.N →
      ∀ B P : ℝ, 1 ≤ B → 1 ≤ P → ∀ f : Ideal (𝓞 F),
      f ≠ ⊥ → Squarefree f → f ⊔ c = ⊤ → P ≤ norm f →
      ∀ R V : Finset (Ideal (𝓞 F)), R ⊆ Sieve.idealAdmissibleFinset F c (2*B) →
      V ⊆ C.columns → ∀ r v z : Ideal (𝓞 F) → ℂ,
      (∀ a ∈ R, ‖r a‖ ≤ 1) → (∀ u ∈ V, ‖v u‖ ≤ 1) →
      (∑ a ∈ R, ‖∑ u ∈ V, if f ∣ u then r a * (z u * (Q.χ u) a) * v u else 0‖^2) ≤
      K * ErrorRectangles.U Q B (C.N / (norm C.d * P)) *
        ∑ u ∈ V, if f ∣ u then ‖z u‖^2 else 0)
    (B P : ℝ) (hB : 1 ≤ B) (hP : 1 ≤ P) (f : Ideal (𝓞 F))
    (hf : ErrorRectangles.InBin P f) (R V : Finset (Ideal (𝓞 F)))
    (hR : R ⊆ Sieve.idealAdmissibleFinset F c (2*B))
    (hV : V ⊆ C.columns) (hdvd : ∀ u ∈ V, f ∣ u) :
    ∀ z : Ideal (𝓞 F) → ℂ,
      (∑ a ∈ R, ‖∑ u ∈ V, z u * (Q.χ u) a‖^2) ≤
        K * ErrorRectangles.U Q B (C.N / (norm C.d * P)) * ∑ u ∈ V, ‖z u‖^2 := by
  intro z
  by_cases hempty : V = ∅
  · simp [hempty]
  obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hs := (Sieve.mem_idealAdmissibleFinset F c _ u).mp (Finset.mem_filter.mp (hV hu)).1
  have hfsf : Squarefree f := hs.1.squarefree_of_dvd (hdvd u hu)
  have hfc : f ⊔ c = ⊤ := eq_top_iff.mpr
    (hs.2.1 ▸ sup_le_sup_right (Ideal.dvd_iff_le.mp (hdvd u hu)) c)
  have hPf : P ≤ norm f := by
    by_cases hp : P = 1
    · simpa [hp] using hf.2.1
    · exact (by simpa [hp] using hf.2.1 : P < norm f).le
  have hh := hop C hCD hN B P hB hP f hf.1 hfsf hfc hPf R V hR hV
    (fun _ => 1) (fun _ => 1) z (by simp) (by simp)
  have hsum (z : Ideal (𝓞 F) → ℂ) : (∑ u ∈ V, if f ∣ u then z u else 0) = ∑ u ∈ V, z u := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [if_pos (hdvd u hu)]
  have hsumR (z : Ideal (𝓞 F) → ℝ) : (∑ u ∈ V, if f ∣ u then z u else 0) = ∑ u ∈ V, z u := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [if_pos (hdvd u hu)]
  simpa only [one_mul, mul_one, hsum, hsumR] using hh

private lemma block_bound (C : Context Q) (R U V : Finset (Ideal (𝓞 F)))
    (f g : Ideal (𝓞 F)) (hU : U ⊆ C.columns.filter (fun u => f ∣ u))
    (hV : V ⊆ C.columns.filter (fun v => g ∣ v))
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hUA : ∀ z : Ideal (𝓞 F) → ℂ, (∑ r ∈ R, ‖∑ u ∈ U, z u * (Q.χ u) r‖^2) ≤ A * ∑ u ∈ U, ‖z u‖^2)
    (hVB : ∀ z : Ideal (𝓞 F) → ℂ, (∑ r ∈ R, ‖∑ v ∈ V, z v * (Q.χ v) r‖^2) ≤ B * ∑ v ∈ V, ‖z v‖^2)
    (w : Ideal (𝓞 F) → ℂ) (hw : ∀ u ∈ C.columns, ‖w u‖ ≤ 1) :
    (∑ r ∈ R, ‖block C U V (fun u => quotientCoefficient C u * w u)
      (fun u => quotientCoefficient C u * w u) r‖) ≤
      Real.sqrt (A*B) * Real.sqrt (divisorIncidence C f * divisorIncidence C g) := by
  have hzero (U : Finset (Ideal (𝓞 F))) (hU : U ⊆ C.columns) : ∀ u ∈ U, u ≠ ⊥ := by
    intro u hu
    exact (col_data C (hU hu)).1
  have hh := LargeDual.finite_coprime_sum_bound R U V
    (hzero U (hU.trans (Finset.filter_subset _ _)))
    (hzero V (hV.trans (Finset.filter_subset _ _))) A B hA hB hUA hVB
    (fun u => quotientCoefficient C u * w u) (fun u => quotientCoefficient C u * w u)
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  have he (U : Finset (Ideal (𝓞 F))) (f : Ideal (𝓞 F))
      (hU : U ⊆ C.columns.filter (fun u => f ∣ u)) :
      (∑ u ∈ U, (2:ℝ)^(UniqueFactorizationMonoid.normalizedFactors u).toFinset.card *
        ‖quotientCoefficient C u * w u‖^2) ≤ divisorIncidence C f := by
    calc
      _ ≤ ∑ u ∈ U, (2:ℝ)^(UniqueFactorizationMonoid.normalizedFactors u).toFinset.card *
          ‖quotientCoefficient C u‖^2 := by
        apply Finset.sum_le_sum
        intro u hu
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [norm_mul, mul_pow]
        apply mul_le_of_le_one_right (sq_nonneg _)
        have hh := hw u (Finset.mem_filter.mp (hU hu)).1
        nlinarith [norm_nonneg (w u)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hU (by intros; positivity)
  exact mul_le_mul (he U f hU) (he V g hV) (by positivity) (by unfold divisorIncidence; positivity)

theorem supported_rectangle_bound
    (D : Sieve.AllIndexNormalizedFamilyData Q) (J : ℕ) (hJ : 0 < J) :
    ∃ L : ℝ, 0 < L ∧
      ∀ C : Context Q, C.D = D →
      ∀ B : ℝ, ∀ unit : Bool, (unit = true → B = 1) →
        1 ≤ C.M → 1 ≤ C.N → 1 ≤ B → B ≤ C.K → C.K ≤ C.M →
        1 ≤ norm C.d → norm C.d ≤ 2 * C.N →
        Origin.SupportedTransport C B unit J →
      ∀ e ∈ C.mobiusDivisors,
      ∀ P ∈ Origin.rectangles C B,
      ∀ f g : Ideal (𝓞 F),
        ErrorRectangles.InBin P.1 f → ErrorRectangles.InBin P.2 g →
        (∑ a ∈ C.reflectedRows B unit, ‖weightedDivisorBlock C e f g a‖) ≤
          L * Real.sqrt
            (ErrorRectangles.U Q B (C.N / (norm C.d * P.1)) *
              ErrorRectangles.U Q B (C.N / (norm C.d * P.2))) *
            Real.sqrt (divisorIncidence C f * divisorIncidence C g) := by
  by_cases hcore : D.bad = c
  · obtain ⟨K, hK, hop⟩ := DivisiblePrefix.realized_divisible_column_U D hcore
    refine ⟨2 * K * (((squarefreeBadPool c).card : ℝ) + 1), by positivity, ?_⟩
    intro C hCD B unit hunit hM hN hB hBK hKM hn hnN htransport e he P hP f g hf hg
    have hK0 : 0 ≤ K := by linarith
    have hR := core_rows C B unit hunit hB
    obtain ⟨hP1, hP2, -⟩ := ErrorRectangles.rectangle_endpoints C P (Finset.mem_filter.mp hP).1
    let U1 := C.columns.filter (fun u => f ∣ u ∧ u ≠ ⊤)
    let U2 := C.columns.filter (fun u => f ∣ u ∧ u = ⊤)
    let V1 := C.columns.filter (fun u => g ∣ u)
    let V2 := C.columns.filter (fun u => g ∣ u ∧ u ≠ ⊤)
    have hU1 : U1 ⊆ C.columns.filter (fun u => f ∣ u) := by
      intro u hu; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.1⟩
    have hU2 : U2 ⊆ C.columns.filter (fun u => f ∣ u) := by
      intro u hu; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.1⟩
    have hV1 : V1 ⊆ C.columns.filter (fun u => g ∣ u) := Finset.Subset.refl _
    have hV2 : V2 ⊆ C.columns.filter (fun u => g ∣ u) := by
      intro u hu; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.1⟩
    have hOp (P : ℝ) (hP : 1 ≤ P) (f : Ideal (𝓞 F)) (hf : ErrorRectangles.InBin P f)
        (V : Finset (Ideal (𝓞 F))) (hV : V ⊆ C.columns.filter (fun u => f ∣ u)) :=
      column_operator D C hCD hN K hop B P hB hP f hf (C.reflectedCoreRows B unit) V hR
        (hV.trans (Finset.filter_subset _ _)) (fun u hu => (Finset.mem_filter.mp (hV hu)).2)
    have hA : 0 ≤ K * ErrorRectangles.U Q B (C.N / (norm C.d * P.1)) :=
      mul_nonneg hK0 (Real.sSup_nonneg' ⟨0, Or.inl rfl, le_rfl⟩)
    have hB' : 0 ≤ K * ErrorRectangles.U Q B (C.N / (norm C.d * P.2)) :=
      mul_nonneg hK0 (Real.sSup_nonneg' ⟨0, Or.inl rfl, le_rfl⟩)
    obtain ⟨phase, hphase, hsplit⟩ := LargeDual.supported_primitive_phase_core C
    let score := Real.sqrt (ErrorRectangles.U Q B (C.N / (norm C.d * P.1)) *
        ErrorRectangles.U Q B (C.N / (norm C.d * P.2))) *
      Real.sqrt (divisorIncidence C f * divisorIncidence C g)
    have hs : 0 ≤ score := by dsimp [score]; positivity
    have hroot : Real.sqrt ((K * ErrorRectangles.U Q B (C.N / (norm C.d * P.1))) *
        (K * ErrorRectangles.U Q B (C.N / (norm C.d * P.2)))) =
        K * Real.sqrt (ErrorRectangles.U Q B (C.N / (norm C.d * P.1)) *
          ErrorRectangles.U Q B (C.N / (norm C.d * P.2))) := by
      rw [show (K * ErrorRectangles.U Q B (C.N / (norm C.d * P.1))) *
        (K * ErrorRectangles.U Q B (C.N / (norm C.d * P.2))) =
        K^2 * (ErrorRectangles.U Q B (C.N / (norm C.d * P.1)) *
          ErrorRectangles.U Q B (C.N / (norm C.d * P.2))) by ring,
        Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK0]
    have htbound (t : Ideal (𝓞 F)) (ht : t ∈ squarefreeBadPool c) :
        (∑ r ∈ C.reflectedCoreRows B unit, ‖weightedDivisorBlock C e f g (t*r)‖) ≤
          2 * K * score := by
      let w := fun u => phase u (e*t)
      have hw : ∀ u ∈ C.columns, ‖w u‖ ≤ 1 := fun u hu => hphase u hu _
      have h1 := block_bound C (C.reflectedCoreRows B unit) U1 V1 f g hU1 hV1 _ _ hA hB'
        (hOp P.1 hP1 f hf U1 hU1) (hOp P.2 hP2 g hg V1 hV1) w hw
      have h2 := block_bound C (C.reflectedCoreRows B unit) U2 V2 f g hU2 hV2 _ _ hA hB'
        (hOp P.1 hP1 f hf U2 hU2) (hOp P.2 hP2 g hg V2 hV2) w hw
      rw [hroot] at h1 h2
      calc
        _ ≤ ∑ r ∈ C.reflectedCoreRows B unit,
            (‖block C U1 V1 (fun u => quotientCoefficient C u * w u)
              (fun u => quotientCoefficient C u * w u) r‖ +
            ‖block C U2 V2 (fun u => quotientCoefficient C u * w u)
              (fun u => quotientCoefficient C u * w u) r‖) := by
          apply Finset.sum_le_sum
          intro r hr
          have hrc := ((Sieve.mem_idealAdmissibleFinset F c _ _).mp (hR hr)).2.1
          rw [weighted_phase C phase hsplit e t f g r he ht hrc,
            block_split C f g (fun u => quotientCoefficient C u * phase u (e*t))
              (fun u => quotientCoefficient C u * phase u (e*t)) r]
          exact norm_add_le _ _
        _ ≤ 2 * K * score := by
          rw [Finset.sum_add_distrib]
          dsimp [score]
          nlinarith
    calc
      _ ≤ ∑ tr ∈ C.reflectedRowIndices B unit,
          ‖weightedDivisorBlock C e f g (tr.1 * tr.2)‖ := by
        exact Finset.sum_image_le_of_nonneg (by intros; positivity)
      _ ≤ ∑ tr ∈ (squarefreeBadPool c) ×ˢ C.reflectedCoreRows B unit,
          ‖weightedDivisorBlock C e f g (tr.1 * tr.2)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
      _ ≤ ∑ t ∈ squarefreeBadPool c, 2 * K * score := by
        rw [Finset.sum_product]
        exact Finset.sum_le_sum htbound
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        change ((squarefreeBadPool c).card : ℝ) * (2 * K * score) ≤ _
        dsimp [score]
        nlinarith [mul_nonneg hK0 hs]
  · refine ⟨1, zero_lt_one, ?_⟩
    intro C hCD
    exact False.elim (hcore (hCD ▸ C.core))

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.OriginFinite

end

end

section

noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.Origin
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

def divisorBin (P : ℝ) : Finset (Ideal (𝓞 F)) :=
  (boundedNormIdeals F (2 * P)).filter (ErrorRectangles.InBin P)

def divisorIncidence (C : Context Q) (f : Ideal (𝓞 F)) : ℝ :=
  ∑ u ∈ C.columns.filter (fun u => f ∣ u),
    (2 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors u).toFinset.card *
      ‖C.lam (C.d * u) / (Real.sqrt (norm u) : ℂ)‖ ^ 2

def binIncidence (C : Context Q) (P : ℝ) : ℝ :=
  ∑ f ∈ divisorBin (F := F) P, divisorIncidence C f

lemma divisorIncidence_nonneg (C : Context Q) (f : Ideal (𝓞 F)) :
    0 ≤ divisorIncidence C f := by
  unfold divisorIncidence
  positivity

lemma binIncidence_nonneg (C : Context Q) (P : ℝ) :
    0 ≤ binIncidence C P := by
  exact Finset.sum_nonneg fun f _ => divisorIncidence_nonneg C f

lemma binIncidence_le (C : Context Q) (P : ℝ) :
    binIncidence C P ≤ incidenceEnergy C := by
  unfold binIncidence divisorIncidence incidenceEnergy
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u hu
  have hu0 : u ≠ ⊥ := by
    have hm := (Sieve.mem_idealAdmissibleFinset F c _ u).mp
      (Finset.mem_filter.mp hu).1
    exact hm.1.ne_zero
  have hsub : (divisorBin (F := F) P).filter (fun f => f ∣ u) ⊆ idealDivisors u := by
    intro f hf
    exact (mem_idealDivisors hu0).mpr (Finset.mem_filter.mp hf).2
  have hc : (((divisorBin (F := F) P).filter (fun f => f ∣ u)).card : ℝ) ≤
      ((idealDivisors u).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ ((idealDivisors u).card : ℝ) *
        ((2 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors u).toFinset.card *
          ‖C.lam (C.d * u) / (Real.sqrt (norm u) : ℂ)‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

lemma divisorBin_count :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ P : ℝ, 1 ≤ P →
      ((divisorBin (F := F) P).card : ℝ) ≤ H * P := by
  obtain ⟨H, hH, _, hcount⟩ := DedekindZetaZeroFree.LargeSieve.exists_ideal_count_bound_finset F
  refine ⟨2 * H, by linarith, ?_⟩
  intro P hP
  have hc := hcount (2 * P) (by linarith) (divisorBin (F := F) P)
    (fun f hf => mem_boundedNormIdeals.mp (Finset.mem_filter.mp hf).1)
  nlinarith

lemma bin_cauchy (C : Context Q) (P : ℝ × ℝ) :
    (∑ f ∈ divisorBin (F := F) P.1, ∑ g ∈ divisorBin (F := F) P.2,
      Real.sqrt (divisorIncidence C f * divisorIncidence C g)) ≤
      Real.sqrt (((divisorBin (F := F) P.1).card : ℝ) *
        ((divisorBin (F := F) P.2).card : ℝ)) *
        Real.sqrt (binIncidence C P.1 * binIncidence C P.2) := by
  let S := (divisorBin (F := F) P.1) ×ˢ (divisorBin (F := F) P.2)
  have hc := Real.sum_sqrt_mul_sqrt_le (f := fun _ : Ideal (𝓞 F) × Ideal (𝓞 F) => (1 : ℝ))
    (g := fun fg => divisorIncidence C fg.1 * divisorIncidence C fg.2) S
    (fun _ => zero_le_one)
    (fun fg => mul_nonneg (divisorIncidence_nonneg C fg.1) (divisorIncidence_nonneg C fg.2))
  simp only [Real.sqrt_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one,
    S, Finset.card_product, Nat.cast_mul, Finset.sum_product] at hc
  simpa only [binIncidence, Finset.sum_mul_sum] using hc

lemma rectangle_score_le (C : Context Q) (B : ℝ) (P : ℝ × ℝ)
    (hP : P ∈ rectangles C B) :
    Real.sqrt (P.1 * P.2) *
      Real.sqrt (ErrorRectangles.U Q B (C.N / (norm C.d * P.1)) *
        ErrorRectangles.U Q B (C.N / (norm C.d * P.2))) ≤ envelope C B := by
  unfold envelope ErrorRectangles.finiteSup
  apply le_csSup
  · apply Set.Finite.bddAbove
    apply Set.Finite.union (Set.finite_singleton 0)
    convert (rectangles C B).finite_toSet.image (fun P =>
      Real.sqrt (P.1 * P.2) *
        Real.sqrt (ErrorRectangles.U Q B (C.N / (norm C.d * P.1)) *
          ErrorRectangles.U Q B (C.N / (norm C.d * P.2)))) using 1
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨P, hP, hx⟩ => ⟨P, hP, hx.symm⟩,
      fun ⟨P, hP, hx⟩ => ⟨P, hP, hx.symm⟩⟩
  · exact Or.inr ⟨P, hP, rfl⟩

lemma rectangles_count (C : Context Q) (B : ℝ) :
    ((rectangles C B).card : ℝ) ≤
      ((ErrorRectangles.scales (C.N / norm C.d)).card : ℝ) ^ 2 := by
  have hc : (rectangles C B).card ≤
      ((ErrorRectangles.scales (C.N / norm C.d)) ×ˢ
        (ErrorRectangles.scales (C.N / norm C.d))).card := by
    exact Finset.card_le_card (fun _ h =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1)
  rw [Finset.card_product, ← pow_two] at hc
  exact_mod_cast hc

lemma bin_cauchy_count (H : ℝ) (hH : 0 ≤ H)
    (hcount : ∀ P : ℝ, 1 ≤ P → ((divisorBin (F := F) P).card : ℝ) ≤ H * P)
    (C : Context Q) (P : ℝ × ℝ) (hP1 : 1 ≤ P.1) (hP2 : 1 ≤ P.2) :
    (∑ f ∈ divisorBin (F := F) P.1, ∑ g ∈ divisorBin (F := F) P.2,
      Real.sqrt (divisorIncidence C f * divisorIncidence C g)) ≤
      H * Real.sqrt (P.1 * P.2) * Real.sqrt (binIncidence C P.1 * binIncidence C P.2) := by
  apply (bin_cauchy C P).trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  calc
    _ ≤ Real.sqrt ((H * P.1) * (H * P.2)) := by
      apply Real.sqrt_le_sqrt
      exact mul_le_mul (hcount _ hP1) (hcount _ hP2) (Nat.cast_nonneg _)
        (mul_nonneg hH (by linarith))
    _ = H * Real.sqrt (P.1 * P.2) := by
      rw [show (H * P.1) * (H * P.2) = H ^ 2 * (P.1 * P.2) by ring,
        Real.sqrt_mul (sq_nonneg H), Real.sqrt_sq hH]

lemma rectangle_incidence_aggregation (C : Context Q) (B : ℝ) :
    (∑ P ∈ rectangles C B,
      (Real.sqrt (P.1 * P.2) *
        Real.sqrt (ErrorRectangles.U Q B (C.N / (norm C.d * P.1)) *
          ErrorRectangles.U Q B (C.N / (norm C.d * P.2)))) *
        Real.sqrt (binIncidence C P.1 * binIncidence C P.2)) ≤
      ((ErrorRectangles.scales (C.N / norm C.d)).card : ℝ) ^ 2 *
        envelope C B * incidenceEnergy C := by
  have hi : 0 ≤ incidenceEnergy C := by unfold incidenceEnergy; positivity
  have hs : ∀ P : ℝ × ℝ,
      Real.sqrt (binIncidence C P.1 * binIncidence C P.2) ≤ incidenceEnergy C := by
    intro P
    calc
      _ ≤ Real.sqrt (incidenceEnergy C * incidenceEnergy C) := by
        apply Real.sqrt_le_sqrt
        exact mul_le_mul (binIncidence_le C P.1) (binIncidence_le C P.2)
          (binIncidence_nonneg C P.2) hi
      _ = incidenceEnergy C := by rw [← pow_two, Real.sqrt_sq hi]
  calc
    _ ≤ ∑ P ∈ rectangles C B, envelope C B * incidenceEnergy C := by
      apply Finset.sum_le_sum
      intro P hP
      apply mul_le_mul (rectangle_score_le C B P hP) (hs P)
        (Real.sqrt_nonneg _) (envelope_nonneg C B)
    _ = ((rectangles C B).card : ℝ) * envelope C B * incidenceEnergy C := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (rectangles_count C B) (envelope_nonneg C B)) hi

lemma assembly_of_rectangle_sum (H : ℝ) (hH : 0 ≤ H)
    (C : Context Q) (B : ℝ) (unit : Bool)
    (hfinite : ‖coefficientForm C B unit‖ ≤
      H * ∑ e ∈ C.mobiusDivisors, ∑ P ∈ rectangles C B,
        (Real.sqrt (P.1 * P.2) *
          Real.sqrt (ErrorRectangles.U Q B (C.N / (norm C.d * P.1)) *
            ErrorRectangles.U Q B (C.N / (norm C.d * P.2)))) *
          Real.sqrt (binIncidence C P.1 * binIncidence C P.2)) :
    ‖coefficientForm C B unit‖ ≤
      H * assemblyCost C * envelope C B * incidenceEnergy C := by
  apply hfinite.trans
  calc
    _ ≤ H * ∑ e ∈ C.mobiusDivisors,
        ((ErrorRectangles.scales (C.N / norm C.d)).card : ℝ) ^ 2 *
          envelope C B * incidenceEnergy C := by
      apply mul_le_mul_of_nonneg_left _ hH
      exact Finset.sum_le_sum fun _ _ => rectangle_incidence_aggregation C B
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, assemblyCost]; ring

private lemma assembly_of_divisor_sum (H L : ℝ) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hcount : ∀ P : ℝ, 1 ≤ P → ((divisorBin (F := F) P).card : ℝ) ≤ H * P)
    (C : Context Q) (B : ℝ) (unit : Bool)
    (hfinite : ‖coefficientForm C B unit‖ ≤
      ∑ e ∈ C.mobiusDivisors, ∑ P ∈ rectangles C B,
        L * Real.sqrt (ErrorRectangles.U Q B (C.N / (norm C.d * P.1)) *
          ErrorRectangles.U Q B (C.N / (norm C.d * P.2))) *
          ∑ f ∈ divisorBin (F := F) P.1, ∑ g ∈ divisorBin (F := F) P.2,
            Real.sqrt (divisorIncidence C f * divisorIncidence C g)) :
    ‖coefficientForm C B unit‖ ≤
      (L * H) * assemblyCost C * envelope C B * incidenceEnergy C := by
  apply assembly_of_rectangle_sum (L * H) (mul_nonneg hL hH) C B unit
  apply hfinite.trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro P hP
  obtain ⟨hP1, hP2, _⟩ := ErrorRectangles.rectangle_endpoints C P
    (Finset.mem_filter.mp hP).1
  have hb := bin_cauchy_count H hH hcount C P hP1 hP2
  have hh := mul_le_mul_of_nonneg_left hb
    (mul_nonneg hL (Real.sqrt_nonneg
      (ErrorRectangles.U Q B (C.N / (norm C.d * P.1)) *
        ErrorRectangles.U Q B (C.N / (norm C.d * P.2)))))
  convert hh using 1 <;> ring

theorem actual_prefix_rectangle_assembly
    (D : Sieve.AllIndexNormalizedFamilyData Q) (J : ℕ) (hJ : 0 < J) :
    ∃ H : ℝ, 0 < H ∧
      ∀ C : Context Q, C.D = D →
      ∀ B : ℝ, ∀ unit : Bool, (unit = true → B = 1) →
        1 ≤ C.M → 1 ≤ C.N → 1 ≤ B → B ≤ C.K → C.K ≤ C.M →
        1 ≤ norm C.d → norm C.d ≤ 2 * C.N →
        SupportedTransport C B unit J → ShortGeometry C B →
        ‖coefficientForm C B unit‖ ≤
          H * assemblyCost C * envelope C B * incidenceEnergy C := by
  obtain ⟨L, hL, hcell⟩ := OriginFinite.supported_rectangle_bound D J hJ
  obtain ⟨H, hH, hcount⟩ := divisorBin_count (F := F)
  refine ⟨L * H, mul_pos hL (by linarith), ?_⟩
  intro C hCD B unit hunit hM hN hB hBK hKM hn hnN htransport hgeometry
  apply assembly_of_divisor_sum H L (by linarith) hL.le hcount C B unit
  apply (OriginFinite.finite_coefficient_rectangles C B unit hN hn hnN hgeometry).trans
  apply Finset.sum_le_sum
  intro e he
  apply Finset.sum_le_sum
  intro P hP
  have hc : ∀ f ∈ divisorBin (F := F) P.1, ∀ g ∈ divisorBin (F := F) P.2,
      (∑ a ∈ C.reflectedRows B unit, ‖OriginFinite.weightedDivisorBlock C e f g a‖) ≤
        L * Real.sqrt (ErrorRectangles.U Q B (C.N / (norm C.d * P.1)) *
          ErrorRectangles.U Q B (C.N / (norm C.d * P.2))) *
          Real.sqrt (divisorIncidence C f * divisorIncidence C g) := by
    intro f hf g hg
    exact hcell C hCD B unit hunit hM hN hB hBK hKM hn hnN htransport
      e he P hP f g (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2
  change (∑ f ∈ divisorBin (F := F) P.1, ∑ g ∈ divisorBin (F := F) P.2, _) ≤ _
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun f hf => Finset.sum_le_sum fun g hg => hc f hf g hg

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.Origin

end

end

section

noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.Origin
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

private lemma support_le_divisors {F : Type} [Field F] [NumberField F]
    (u : Ideal (𝓞 F)) (hu : u ≠ ⊥) :
    (2 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors u).toFinset.card ≤ (DedekindZetaZeroFree.LargeSieve.idealDivisorCount u : ℝ) := by
  classical
  set m := UniqueFactorizationMonoid.normalizedFactors u with hm
  set S := m.toFinset with hS
  have hmem : ∀ p : Ideal (𝓞 F), p ∈ S ↔ p ∈ m := fun p => Multiset.mem_toFinset
  have hprime : ∀ p ∈ S, Irreducible p := fun p hp =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor p ((hmem p).mp hp)
  have hnorm : ∀ p ∈ S, normalize p = p := fun p hp =>
    UniqueFactorizationMonoid.normalize_normalized_factor p ((hmem p).mp hp)
  have key : ∀ s : Finset (Ideal (𝓞 F)), s ⊆ S →
      UniqueFactorizationMonoid.normalizedFactors (∏ p ∈ s, p) = s.val := by
    intro s hs
    have hirr : ∀ p ∈ s.val, Irreducible p := by
      intro p hp
      exact hprime p (hs (by simpa using hp))
    have h1 := UniqueFactorizationMonoid.normalizedFactors_prod_eq s.val hirr
    have hprod : (∏ p ∈ s, p) = s.val.prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
    rw [hprod, h1]
    rw [Multiset.map_congr rfl (fun p hp => hnorm p (hs (by simpa using hp))),
      Multiset.map_id']
  have hinj : Set.InjOn (fun s : Finset (Ideal (𝓞 F)) => ∏ p ∈ s, p)
      (↑S.powerset : Set (Finset (Ideal (𝓞 F)))) := by
    intro s hs t ht hst
    have hssub : s ⊆ S := Finset.mem_powerset.mp hs
    have htsub : t ⊆ S := Finset.mem_powerset.mp ht
    have hsval : UniqueFactorizationMonoid.normalizedFactors (∏ p ∈ s, p) = s.val :=
      key s hssub
    have htval : UniqueFactorizationMonoid.normalizedFactors (∏ p ∈ t, p) = t.val :=
      key t htsub
    have hst' : (∏ p ∈ s, p) = (∏ p ∈ t, p) := hst
    rw [hst'] at hsval
    exact Finset.val_inj.mp (hsval.symm.trans htval)
  have hmaps : Set.MapsTo (fun s : Finset (Ideal (𝓞 F)) => ∏ p ∈ s, p)
      (↑S.powerset : Set (Finset (Ideal (𝓞 F))))
      (↑(DedekindZetaZeroFree.LargeSieve.idealDivisors u) : Set (Ideal (𝓞 F))) := by
    intro s hs
    change (∏ p ∈ s, p) ∈ DedekindZetaZeroFree.LargeSieve.idealDivisors u
    rw [DedekindZetaZeroFree.LargeSieve.mem_idealDivisors hu]
    have hssub : s ⊆ S := Finset.mem_powerset.mp hs
    have hle : s.val ≤ m := by
      rw [Multiset.le_iff_subset s.nodup]
      intro p hp
      exact (hmem p).mp (hssub (by simpa using hp))
    have hprod : (∏ p ∈ s, p) = s.val.prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
    rw [hprod, ← Ideal.prod_normalizedFactors_eq_self hu]
    exact Multiset.prod_dvd_prod_of_le hle
  have hcard : S.powerset.card ≤ (DedekindZetaZeroFree.LargeSieve.idealDivisors u).card :=
    Finset.card_le_card_of_injOn _ hmaps hinj
  have hcost : (2 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors u).toFinset.card = (2 : ℝ) ^ S.card := by
    rw [hS, ← hm]
  rw [hcost]
  have hpc : ((S.powerset.card : ℕ) : ℝ) = (2 : ℝ) ^ S.card := by
    rw [Finset.card_powerset]
    push_cast
    ring
  rw [← hpc]
  exact_mod_cast hcard

private lemma scales_card_bound (X : ℝ) :
    ((ErrorRectangles.scales X).card : ℝ) ≤
      (Vendor.dyadicLength (2 * max 1 X) + 1 : ℝ) := by
  have h : (ErrorRectangles.scales X).card ≤
      Vendor.dyadicLength (2 * max 1 X) + 1 := by
    unfold ErrorRectangles.scales
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_image_le).trans (by simp)) 1)
  exact_mod_cast h

set_option maxHeartbeats 1000000 in

theorem energy_epsilon (D : Sieve.AllIndexNormalizedFamilyData Q) :
    ∀ ε : ℝ, 0 < ε → ∃ H : ℝ, 0 < H ∧
      ∀ C : Context Q, C.D = D → 1 ≤ C.M → 1 ≤ C.N →
        1 ≤ norm C.d → norm C.d ≤ 2 * C.N →
        assemblyCost C * incidenceEnergy C ≤
          H * Real.rpow (C.M * C.N * norm C.d) ε * weightedEnergy C := by
  intro ε hε
  let t := ε / 5
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨A, hA, hdiv⟩ := DedekindZetaZeroFree.LargeSieve.ideal_divisor_count_le_rpow F t ht
  let L := 2 + 1 / (t * Real.log 2)
  let q := max 1 (norm c)
  let a := A * Real.rpow q t
  let b := L * Real.rpow 2 t
  let i := A * Real.rpow 2 t
  have hA0 : 0 ≤ A := by linarith
  have hq : 1 ≤ q := le_max_left _ _
  have ha : 0 < a := mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)
  have hb : 0 < b := mul_pos (Vendor.dyadicLength_small_power_constant_pos ht)
    (Real.rpow_pos_of_pos (by norm_num) _)
  have hi : 0 < i := mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨a * b ^ 2 * i ^ 2, by positivity, ?_⟩
  intro C hCD hM hN hn hnN
  let R := C.M * C.N * norm C.d
  have hnpos : 0 < norm C.d := by linarith
  have hNpos : 0 < C.N := by linarith
  have hMN : 1 ≤ C.M * C.N := by nlinarith [mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr hN)]
  have hR : 1 ≤ R := by dsimp [R]; nlinarith [mul_nonneg (sub_nonneg.mpr hMN) (sub_nonneg.mpr hn)]
  have hRpos : 0 < R := by linarith
  have hnR : norm C.d ≤ R := le_mul_of_one_le_left (by linarith) hMN
  have hNR : C.N ≤ R := by
    dsimp [R]
    nlinarith [mul_le_mul_of_nonneg_right hM hNpos.le,
      mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ C.M * C.N)]
  have hrad0 : (c * C.d).radical ≠ ⊥ := by
    intro h
    have hc : c ≠ ⊥ := by simpa only [C.core] using C.D.bad_ne_bot
    exact (mul_ne_zero hc C.hd0) (bot_unique (h ▸ Ideal.le_radical))
  have hradnorm : norm (c * C.d).radical ≤ q * R := by
    have hc : c ≠ ⊥ := by simpa only [C.core] using C.D.bad_ne_bot
    have hcd : c * C.d ≠ ⊥ := mul_ne_zero hc C.hd0
    have hle : norm (c * C.d).radical ≤ norm (c * C.d) := by
      unfold norm
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero
        (Ideal.absNorm_eq_zero_iff.not.mpr hcd))
        (map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr Ideal.le_radical))
    have hmul : norm (c * C.d) = norm c * norm C.d := by
      simp only [norm, map_mul, Nat.cast_mul]
    rw [hmul] at hle
    exact hle.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hnpos.le).trans
      (mul_le_mul_of_nonneg_left hnR (by linarith)))
  have hfixed : (C.mobiusDivisors.card : ℝ) ≤ a * Real.rpow R t := by
    calc
      _ ≤ A * Real.rpow (norm (c * C.d).radical) t := hdiv _
      _ ≤ A * Real.rpow (q * R) t := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by unfold norm; positivity) hradnorm ht.le) hA0
      _ = _ := by dsimp [a]; rw [Real.mul_rpow (by linarith) hRpos.le]; ring
  have hmax : max 1 (C.N / norm C.d) ≤ R := by
    apply max_le hR
    exact (div_le_self hNpos.le hn).trans hNR
  have hscales : ((ErrorRectangles.scales (C.N / norm C.d)).card : ℝ) ≤
      b * Real.rpow R t := by
    calc
      _ ≤ (Vendor.dyadicLength (2 * max 1 (C.N / norm C.d)) + 1 : ℝ) :=
        scales_card_bound _
      _ ≤ L * Real.rpow (2 * max 1 (C.N / norm C.d)) t :=
        Vendor.dyadicLength_small_power ht (by nlinarith [le_max_left 1 (C.N / norm C.d)])
      _ ≤ L * Real.rpow (2 * R) t := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith) ht.le)
        (Vendor.dyadicLength_small_power_constant_pos ht).le
      _ = _ := by dsimp [b]; rw [Real.mul_rpow (by norm_num) hRpos.le]; ring
  have hinc : incidenceEnergy C ≤ (i * Real.rpow R t) ^ 2 * weightedEnergy C := by
    unfold incidenceEnergy weightedEnergy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u hu
    have hu' := (Finset.mem_filter.mp hu).1
    have hu0 : u ≠ ⊥ := fun h => Sieve.bot_not_mem_idealAdmissibleFinset F c _ (h ▸ hu')
    have hunorm : norm u ≤ 2 * R := by
      have hm := (Sieve.mem_idealAdmissibleFinset F c _ u).mp hu'
      have hh : C.N / norm C.d ≤ R := (div_le_self hNpos.le hn).trans hNR
      have hh2 : 2 * C.N / norm C.d ≤ 2 * R := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hh (by norm_num)
      exact hm.2.2.trans hh2
    have hcount : ((idealDivisors u).card : ℝ) ≤ i * Real.rpow R t := by
      calc
        _ ≤ A * Real.rpow (norm u) t := hdiv u
        _ ≤ A * Real.rpow (2 * R) t := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by unfold norm; positivity) hunorm ht.le) hA0
        _ = _ := by dsimp [i]; rw [Real.mul_rpow (by norm_num) hRpos.le]; ring
    have hsupport := (support_le_divisors u hu0).trans hcount
    have hp : 0 ≤ i * Real.rpow R t := mul_nonneg hi.le (Real.rpow_nonneg hRpos.le _)
    have hh := mul_le_mul hsupport hcount (Nat.cast_nonneg _) hp
    rw [← pow_two] at hh
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  have hcost : assemblyCost C ≤ (a * Real.rpow R t) * (b * Real.rpow R t) ^ 2 := by
    unfold assemblyCost
    exact mul_le_mul hfixed (pow_le_pow_left₀ (Nat.cast_nonneg _) hscales 2)
      (sq_nonneg _) (mul_nonneg ha.le (Real.rpow_nonneg hRpos.le _))
  have hw : 0 ≤ weightedEnergy C := by unfold weightedEnergy; positivity
  calc
    assemblyCost C * incidenceEnergy C ≤
        ((a * Real.rpow R t) * (b * Real.rpow R t) ^ 2) *
          ((i * Real.rpow R t) ^ 2 * weightedEnergy C) :=
      mul_le_mul hcost hinc (by unfold incidenceEnergy; positivity)
        (mul_nonneg (mul_nonneg ha.le (Real.rpow_nonneg hRpos.le _)) (sq_nonneg _))
    _ = (a * b ^ 2 * i ^ 2) * (Real.rpow R t) ^ 5 * weightedEnergy C := by ring
    _ = _ := by
      have hpow : (Real.rpow R t) ^ 5 = Real.rpow R ε := by
        change (R ^ t) ^ (5 : ℕ) = R ^ ε
        rw [← Real.rpow_mul_natCast hRpos.le t 5]
        congr 1
        dsimp [t]
        ring
      rw [hpow]

theorem coefficient_estimate
    (D : Sieve.AllIndexNormalizedFamilyData Q) (δ : ℝ) (hδ : 0 < δ) :
    ∀ ε : ℝ, 0 < ε → ∃ H : ℝ, 0 < H ∧
      ∀ C : Context Q, C.D = D → C.δ = δ →
      ∀ (B : ℝ) (unit : Bool), (unit = true → B = 1) →
        1 ≤ C.M → 1 ≤ C.N → 1 ≤ B → B ≤ C.K → C.K ≤ C.M →
        1 ≤ norm C.d → norm C.d ≤ 2 * C.N →
        ‖coefficientForm C B unit‖ ≤
          H * Real.rpow (C.M * C.N * norm C.d) ε * envelope C B *
            weightedEnergy C := by
  intro ε hε
  obtain ⟨J, hJ, htransport⟩ := primitive_supported_transport D
  obtain ⟨A, hA, hassembly⟩ := actual_prefix_rectangle_assembly D J hJ
  obtain ⟨E, hE, henergy⟩ := energy_epsilon D ε hε
  refine ⟨A * E, mul_pos hA hE, ?_⟩
  intro C hCD hCδ B unit hunit hM hN hB hBK hKM hn hnN
  have hδC : 0 < C.δ := hCδ ▸ hδ
  have hb := hassembly C hCD B unit hunit hM hN hB hBK hKM hn hnN
    (htransport C hCD B unit hunit hM hN hB hBK hKM)
    (short_divisor_geometry C B hM hN hδC hB hBK hKM hn hnN)
  have he := henergy C hCD hM hN hn hnN
  calc
    _ ≤ A * assemblyCost C * envelope C B * incidenceEnergy C := hb
    _ = (A * envelope C B) * (assemblyCost C * incidenceEnergy C) := by ring
    _ ≤ (A * envelope C B) *
        (E * Real.rpow (C.M * C.N * norm C.d) ε * weightedEnergy C) :=
      mul_le_mul_of_nonneg_left he (mul_nonneg hA.le (envelope_nonneg C B))
    _ = _ := by ring

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.Origin

end

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.Errors.TransformedOrigin
section






/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Goldmakher–Louvel, A quadratic large sieve inequality over number fields (arXiv:1112.1642).
-/

noncomputable section
open scoped NumberField Classical BigOperators

namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms

variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

namespace ErrorRectangles

def upperConstant (c : Ideal (𝓞 F)) : ℝ := 8 * max 1 (norm c)

def originRectangles (C : Context Q) (B : ℝ) : Finset (ℝ × ℝ) :=
  (rectangles C).filter (fun P => P.1 * P.2 ≤
    upperConstant c * (C.N / Real.sqrt (B * C.M)) *
      Real.rpow (C.M * C.N) C.δ)

def originScore (C : Context Q) (B : ℝ) (P : ℝ × ℝ) : ℝ :=
  Real.sqrt (P.1 * P.2) *
    Real.sqrt (U Q B (C.N / (norm C.d * P.1)) *
      U Q B (C.N / (norm C.d * P.2)))

def originEnvelope (C : Context Q) (B : ℝ) : ℝ :=
  finiteSup (originRectangles C B) (originScore C B)

end ErrorRectangles

theorem quotient_weighted_energy (C : Context Q) (hN : 1 ≤ C.N) :
    (∑ u ∈ C.columns,
      ‖C.lam (C.d * u) / (Real.sqrt (norm u) : ℂ)‖ ^ 2) ≤
      (norm C.d / C.N) * Sieve.energy F c C.N C.lam := by
  classical
  have hNpos : 0 < C.N := lt_of_lt_of_le zero_lt_one hN
  have hdpos : 0 < norm C.d := by
    have hd : Ideal.absNorm C.d ≠ 0 := fun h => C.hd0 (Ideal.absNorm_eq_zero_iff.mp h)
    unfold norm
    exact_mod_cast Nat.pos_of_ne_zero hd
  rw [Sieve.energy, Finset.mul_sum]
  apply Finset.sum_le_sum_of_injOn (fun u => C.d * u)
  · intro u hu v hv h
    exact mul_left_cancel₀ C.hd0 h
  · intro b hb
    rcases Finset.mem_image.mp hb with ⟨u, hu, rfl⟩
    exact (Finset.mem_filter.mp hu).2.1
  · intro u hu
    have hmem := (Finset.mem_filter.mp hu).2.1
    have hlow := ((Sieve.mem_paperShell F c C.N (C.d * u)).mp hmem).2.2.1
    have hmul : norm (C.d * u) = norm C.d * norm u := by
      simp only [norm, map_mul, Nat.cast_mul]
    change C.N < norm (C.d * u) at hlow
    rw [hmul] at hlow
    have hup : 0 < norm u := by
      have hnonneg : 0 ≤ norm u := by unfold norm; positivity
      nlinarith
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hup.le]
    have hinv : 1 / norm u ≤ norm C.d / C.N := by
      rw [div_le_div_iff₀ hup hNpos]
      simpa only [one_mul] using hlow.le
    calc
      ‖C.lam (C.d * u)‖ ^ 2 / norm u =
          (1 / norm u) * ‖C.lam (C.d * u)‖ ^ 2 := by ring
      _ ≤ (norm C.d / C.N) * ‖C.lam (C.d * u)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
  · intro b hb hbnot
    exact mul_nonneg (div_nonneg hdpos.le hNpos.le) (sq_nonneg _)

private theorem origin_factorization (C : Context Q) (B : ℝ) (unit : Bool) :
    E2 C B unit = -((C.M : ℂ) * C.origin) * Origin.coefficientForm C B unit := by
  unfold E2 Origin.coefficientForm Context.pairSum
  rw [neg_mul, neg_inj]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  split_ifs with hv
  · simp only [Finset.mul_sum, Context.prefactor, div_eq_mul_inv]
    apply Finset.sum_congr rfl
    intro e he
    apply Finset.sum_congr rfl
    intro a ha
    ring
  · simp

theorem bilinear_error_origin
    (D : Sieve.AllIndexNormalizedFamilyData Q) (W : ℝ → ℝ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧
      ∀ C : Context Q, C.D = D → C.W = W → C.δ = δ →
      ∀ (B : ℝ) (unit : Bool), (unit = true → B = 1) →
        1 ≤ C.M → 1 ≤ C.N → 1 ≤ B → B ≤ C.K → C.K ≤ C.M →
        1 ≤ norm C.d → norm C.d ≤ 2 * C.N →
        ‖E2 C B unit‖ ≤ A * Real.rpow (C.M * C.N * norm C.d) ε *
          C.estimatePrefactor * ErrorRectangles.originEnvelope C B *
          Sieve.energy F c C.N C.lam := by
  intro ε hε
  obtain ⟨H, hH, hbound⟩ := Origin.coefficient_estimate D δ hδ ε hε
  by_cases hex : ∃ C₀ : Context Q, C₀.W = W
  · obtain ⟨C₀, hC₀⟩ := hex
    let R : ℝ := ‖C₀.origin‖ + 1
    have hR : 0 < R := by dsimp [R]; positivity
    refine ⟨R * H, mul_pos hR hH, ?_⟩
    intro C hCD hCW hCδ B unit hunit hM hN hB hBK hKM hn hnN
    have hM0 : 0 ≤ C.M := by linarith
    have hn0 : 0 ≤ norm C.d := by linarith
    have hN0 : 0 ≤ C.N := by linarith
    have hp0 : 0 ≤ Real.rpow (C.M * C.N * norm C.d) ε :=
      Real.rpow_nonneg (mul_nonneg (mul_nonneg hM0 hN0) hn0) _
    have hsrc : C.source = C₀.source := by
      funext x
      simp only [Context.source, hCW, hC₀]
    have horg : C.origin = C₀.origin := by
      simp only [Context.origin, Context.kappa, hsrc]
    have horgle : ‖C.origin‖ ≤ R := by rw [horg]; dsimp [R]; linarith
    have hform := hbound C hCD hCδ B unit hunit hM hN hB hBK hKM hn hnN
    have he : Origin.weightedEnergy C ≤
        (norm C.d / C.N) * Sieve.energy F c C.N C.lam :=
      quotient_weighted_energy C hN
    have henv := Origin.envelope_nonneg C B
    have hscore : Origin.envelope C B = ErrorRectangles.originEnvelope C B := rfl
    rw [origin_factorization, norm_mul, norm_neg, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM0]
    calc
      C.M * ‖C.origin‖ * ‖Origin.coefficientForm C B unit‖ ≤
          C.M * R * (H * Real.rpow (C.M * C.N * norm C.d) ε *
            Origin.envelope C B * Origin.weightedEnergy C) :=
        mul_le_mul (mul_le_mul_of_nonneg_left horgle hM0) hform
          (norm_nonneg _) (mul_nonneg hM0 hR.le)
      _ ≤ C.M * R * (H * Real.rpow (C.M * C.N * norm C.d) ε *
            Origin.envelope C B *
              ((norm C.d / C.N) * Sieve.energy F c C.N C.lam)) := by
        gcongr
      _ = _ := by rw [hscore, Context.estimatePrefactor]; ring
  · refine ⟨1, zero_lt_one, ?_⟩
    intro C hCD hCW
    exact False.elim (hex ⟨C, hCW⟩)

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.BoundaryTerms.DivisorReindexingAndMoebiusSeparation
section







section

noncomputable section
open scoped NumberField Classical BigOperators NNReal
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.DivisorBoundary
open ExplicitTerms
variable {F : Type} [Field F] [NumberField F]
private lemma rel {x y : Ideal (𝓞 F)} (h : x ⊔ y = ⊤) : IsRelPrime x y := by
  intro z hz hz'
  apply Ideal.isUnit_iff.mpr
  apply top_unique
  rw [← h]
  exact sup_le (Ideal.dvd_iff_le.mp hz) (Ideal.dvd_iff_le.mp hz')
private lemma sup_rel {x y : Ideal (𝓞 F)} (h : IsRelPrime x y) : x ⊔ y = ⊤ :=
  Ideal.isUnit_iff.mp (h (Ideal.dvd_iff_le.mpr le_sup_left) (Ideal.dvd_iff_le.mpr le_sup_right))
private lemma norm_divisor_le {a b : Ideal (𝓞 F)} (hb : b ≠ ⊥) (hab : a ∣ b) :
    ExplicitTerms.norm a ≤ ExplicitTerms.norm b := by
  unfold ExplicitTerms.norm
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hb))
    (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hab))
set_option backward.isDefEq.respectTransparency false in
lemma admissible_divisor_reindex (c d : Ideal (𝓞 F)) (hd0 : d ≠ ⊥)
    (hd : Squarefree d) (hdc : d ⊔ c = ⊤) (K : ℝ) (f : Ideal (𝓞 F) → ℂ) :
    (∑ a ∈ Sieve.idealAdmissibleFinset F c K, f a) =
      ∑ h ∈ Sieve.idealAdmissibleFinset F (c*d) K, ∑ e ∈ idealDivisors d,
        if ExplicitTerms.norm (h*e) ≤ K then f (h*e) else 0 := by
  let H := Sieve.idealAdmissibleFinset F (c*d) K
  let S := (H ×ˢ idealDivisors d).filter (fun he : Ideal (𝓞 F) × Ideal (𝓞 F) => ExplicitTerms.norm (he.1*he.2) ≤ K)
  have hspec {h : Ideal (𝓞 F)} (hh : h ∈ H) : Squarefree h ∧ IsRelPrime h d ∧ IsRelPrime h c := by
    obtain ⟨hs, hc, _⟩ := (Sieve.mem_idealAdmissibleFinset F (c*d) K h).mp hh
    exact ⟨hs, (rel hc).of_dvd_right (dvd_mul_left d c), (rel hc).of_dvd_right (dvd_mul_right c d)⟩
  have hmap : ∀ he ∈ S, he.1*he.2 ∈ Sieve.idealAdmissibleFinset F c K := by
    intro he hhe
    obtain ⟨hhhe, hnorm⟩ := Finset.mem_filter.mp hhe
    obtain ⟨hh, he'⟩ := Finset.mem_product.mp hhhe
    have hed := (mem_idealDivisors hd0).mp he'
    have hh' := hspec hh
    refine (Sieve.mem_idealAdmissibleFinset F c K _).mpr ⟨?_, ?_, hnorm⟩
    · exact squarefree_mul_iff.mpr ⟨hh'.2.1.of_dvd_right hed, hh'.1, hd.squarefree_of_dvd hed⟩
    · exact sup_rel (hh'.2.2.mul_left ((rel hdc).of_dvd_left hed))
  have hinj : ∀ x ∈ S, ∀ y ∈ S, x.1*x.2 = y.1*y.2 → x=y := by
    intro x hx y hy heq
    obtain ⟨hx', _⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy', _⟩ := Finset.mem_filter.mp hy
    obtain ⟨hhx, hex⟩ := Finset.mem_product.mp hx'
    obtain ⟨hhy, hey⟩ := Finset.mem_product.mp hy'
    have hedX := (mem_idealDivisors hd0).mp hex
    have hedY := (mem_idealDivisors hd0).mp hey
    have hsx := hspec hhx
    have hsy := hspec hhy
    have heX := ne_bot_of_mem_idealDivisors hex
    have heY := ne_bot_of_mem_idealDivisors hey
    have hn := mul_ne_zero hsx.1.ne_zero heX
    have hux := bad_good_unique hd0 hn heX hsx.1.ne_zero (mul_comm _ _) (sup_rel hsx.2.1)
      (fun p hp hpe => hpe.trans hedX)
    have huy := bad_good_unique hd0 hn heY hsy.1.ne_zero (heq.trans (mul_comm _ _)) (sup_rel hsy.2.1)
      (fun p hp hpe => hpe.trans hedY)
    exact Prod.ext (hux.2.trans huy.2.symm) (hux.1.trans huy.1.symm)
  have hsur : ∀ a ∈ Sieve.idealAdmissibleFinset F c K, ∃ he ∈ S, he.1*he.2 = a := by
    intro a ha
    obtain ⟨hsa,hac,haK⟩ := (Sieve.mem_idealAdmissibleFinset F c K a).mp ha
    obtain ⟨he0,hh0,hfact,hhcop,hesup⟩ := bad_good_factorization hd0 hsa.ne_zero
    have hsf := squarefree_bad_good hd0 hsa.ne_zero hsa
    let e := badPart d a
    let h := goodPart d a
    have he_d : e ∣ d := by
      apply (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors he0 hd0).mpr
      rw [Multiset.le_iff_subset (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors he0 |>.mp hsf.1)]
      intro p hp
      have hpp := UniqueFactorizationMonoid.prime_of_normalized_factor p hp
      exact (UniqueFactorizationMonoid.mem_normalizedFactors_iff hd0).mpr
        ⟨hpp, hesup p hpp (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp)⟩
    have hdiv : h ∣ a := by rw [hfact]; exact dvd_mul_left _ _
    have hhc : h ⊔ c = ⊤ := sup_rel ((rel hac).of_dvd_left hdiv)
    have hhcd : h ⊔ (c*d) = ⊤ := sup_rel ((rel hhc).mul_right (rel hhcop))
    have hhH : h ∈ H := (Sieve.mem_idealAdmissibleFinset F (c*d) K h).mpr
      ⟨hsf.2, hhcd, (norm_divisor_le hsa.ne_zero hdiv).trans haK⟩
    refine ⟨(h,e), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hhH,(mem_idealDivisors hd0).mpr he_d⟩, ?_⟩, ?_⟩
    · change ExplicitTerms.norm (h*e) ≤ K
      rw [mul_comm, ← hfact]
      exact haK
    · exact (mul_comm _ _).trans hfact.symm
  have hsum : (∑ he ∈ S, f (he.1*he.2)) =
      ∑ a ∈ Sieve.idealAdmissibleFinset F c K, f a :=
    Finset.sum_bij (fun he _ => he.1*he.2) hmap hinj
      (by intro b hb; obtain ⟨a,ha,heq⟩ := hsur b hb; exact ⟨a,ha,heq⟩) (fun _ _ => rfl)
  rw [← hsum, Finset.sum_filter, Finset.sum_product]
set_option backward.isDefEq.respectTransparency false in

lemma admissible_normalized_reindex (c d : Ideal (𝓞 F)) (hd0 : d ≠ ⊥)
    (hd : Squarefree d) (hdc : d ⊔ c = ⊤) (K : ℝ) (χ : Ideal (𝓞 F) →* ℂ) :
    (∑ a ∈ Sieve.idealAdmissibleFinset F c K,
      χ a / (Real.sqrt (ExplicitTerms.norm a) : ℂ)) =
      Vendor.CutoffDifference.divisorCutoffSum (Sieve.MainBoundary.idealSize F) χ K
        (Sieve.idealAdmissibleFinset F (c*d) K) d := by
  rw [admissible_divisor_reindex c d hd0 hd hdc K]
  have hdiv : idealDivisors d = Vendor.CutoffDifference.divisors d := by
    ext e
    rw [mem_idealDivisors hd0]
    exact ((Vendor.CutoffDifference.squarefree_divisor_dictionary d hd0 hd).2.2.2.2.2 e).symm
  rw [hdiv]
  unfold Vendor.CutoffDifference.divisorCutoffSum Vendor.CutoffDifference.normalizedValue
    Vendor.CutoffDifference.cutoff
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro e he
  have hn : ((Sieve.MainBoundary.idealSize F) (h*e) : ℝ) = ExplicitTerms.norm (h*e) := by
    simp [Sieve.MainBoundary.idealSize, ExplicitTerms.norm]
  rw [hn]
  split_ifs <;> simp
open UniqueFactorizationMonoid

private lemma ideal_radical_eq (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) :
    q.radical = UniqueFactorizationMonoid.radical q := by
  let r := UniqueFactorizationMonoid.radical q
  have hr : r ≠ ⊥ := radical_ne_zero
  have hsf : Squarefree r := squarefree_radical
  obtain ⟨hp, hprod, _, _, _, _⟩ := Vendor.CutoffDifference.squarefree_divisor_dictionary r hr hsf
  let P := (factors r).toFinset
  have heq : P.inf (fun p => p) = r := by
    have h := IsDedekindDomain.inf_pow_eq_prod_of_prime P (fun p => p) (fun _ => 1)
      hp (by intro i hi j hj hij; exact hij)
    calc
      P.inf (fun p => p) = ∏ p ∈ P, p := by simpa only [pow_one] using h
      _ = r := hprod
  have hgen : ∀ S : Finset (Ideal (𝓞 F)), (∀ p ∈ S, Prime p) →
      (S.inf (fun p => p)).IsRadical := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [Ideal.IsRadical]
    | insert p S hnot ih =>
      intro hpr
      rw [Finset.inf_insert]
      apply Ideal.IsRadical.inf
      · exact (Ideal.isPrime_of_prime (hpr p (by simp))).isRadical
      · exact ih (by intro t ht; exact hpr t (by simp [ht]))
  have hR : r.IsRadical := heq ▸ hgen P hp
  apply le_antisymm
  · exact (hR.radical_le_iff).mpr (Ideal.dvd_iff_le.mp radical_dvd_self)
  · obtain ⟨n, hn⟩ := exists_dvd_radical_self_pow hq
    have hle : r ^ n ≤ q := Ideal.dvd_iff_le.mp hn
    have : r ≤ (r ^ n).radical := by
      intro x hx
      exact ⟨n, Ideal.pow_mem_pow hx n⟩
    exact this.trans (Ideal.radical_mono hle)
private lemma nv_prod (n : Ideal (𝓞 F) →* ℝ≥0) (χ : Ideal (𝓞 F) →* ℂ)
    (S : Finset (Ideal (𝓞 F))) :
    Vendor.CutoffDifference.SplitData.normalizedValue n χ (∏ p ∈ S, p) =
      ∏ p ∈ S, Vendor.CutoffDifference.SplitData.normalizedValue n χ p := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Vendor.CutoffDifference.SplitData.normalizedValue,
      map_one, NNReal.coe_one, Real.sqrt_one, Complex.ofReal_one, div_one]
  | insert a S ha ih =>
      rw [Finset.prod_insert ha, Vendor.CutoffDifference.SplitData.normalizedValue_mul,
        ih, Finset.prod_insert ha]

set_option backward.isDefEq.respectTransparency false in
private lemma moebius_euler (g : Ideal (𝓞 F)) (hg0 : g ≠ ⊥) (hg : Squarefree g)
    (χ : Ideal (𝓞 F) →* ℂ) :
    Vendor.CutoffDifference.moebiusDivisorSum (Sieve.MainBoundary.idealSize F) χ g =
      ∏ p ∈ primeFactors g, (1 - χ p / (Real.sqrt (ExplicitTerms.norm p) : ℂ)) := by
  let n := Sieve.MainBoundary.idealSize F
  let v := Vendor.CutoffDifference.SplitData.normalizedValue n χ
  obtain ⟨hp,hprod,hd,hi,hmu,hmem⟩ := Vendor.CutoffDifference.squarefree_divisor_dictionary g hg0 hg
  change (∑ d ∈ Vendor.CutoffDifference.SplitData.divisors g, (moebius d : ℂ) * v d) = _
  rw [hd, Finset.sum_image hi]
  have hP : (factors g).toFinset = primeFactors g := by rw [factors_eq_normalizedFactors]; rfl
  rw [hP]
  rw [show (∏ p ∈ primeFactors g, (1 - χ p / (Real.sqrt (ExplicitTerms.norm p) : ℂ))) =
      ∏ p ∈ primeFactors g, (1 + (-v p)) by
    apply Finset.prod_congr rfl; intro p hp; change 1 - v p = 1 + -v p; ring]
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro S hS
  rw [hmu S (by simpa only [hP] using hS),
    show v (∏ p ∈ S, p) = ∏ p ∈ S, v p from nv_prod n χ S, Finset.prod_neg]
  push_cast
  rfl
set_option backward.isDefEq.respectTransparency false in
private lemma radical_euler (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) (χ : Ideal (𝓞 F) →* ℂ) :
    (∑ e ∈ idealDivisors q.radical, (moebius e : ℂ) * χ e /
      (Real.sqrt (ExplicitTerms.norm e) : ℂ)) =
      ∏ p ∈ primeFactors q, (1 - χ p / (Real.sqrt (ExplicitTerms.norm p) : ℂ)) := by
  rw [ideal_radical_eq q hq]
  let r := UniqueFactorizationMonoid.radical q
  have hr : r ≠ ⊥ := radical_ne_zero
  have hsf : Squarefree r := squarefree_radical
  have heq : idealDivisors r = Vendor.CutoffDifference.divisors r := by
    ext e
    rw [mem_idealDivisors hr]
    exact ((Vendor.CutoffDifference.squarefree_divisor_dictionary r hr hsf).2.2.2.2.2 e).symm
  change (∑ e ∈ idealDivisors r, (moebius e : ℂ) * χ e /
      (Real.sqrt (ExplicitTerms.norm e) : ℂ)) = _
  rw [heq]
  simp_rw [mul_div_assoc]
  change Vendor.CutoffDifference.moebiusDivisorSum (Sieve.MainBoundary.idealSize F) χ r = _
  rw [moebius_euler r hr hsf χ]
  exact congrArg (fun P : Finset (Ideal (𝓞 F)) => ∏ p ∈ P,
    (1 - χ p / (Real.sqrt (ExplicitTerms.norm p) : ℂ))) primeFactors_radical

lemma moebius_radical_reindex (c d : Ideal (𝓞 F)) (hc0 : c ≠ ⊥) (hd0 : d ≠ ⊥)
    (hd : Squarefree d) (hdc : d ⊔ c = ⊤) (χ : Ideal (𝓞 F) →* ℂ) :
    (∑ e ∈ idealDivisors (c*d).radical,
      (UniqueFactorizationMonoid.moebius e : ℂ) * χ e /
        (Real.sqrt (ExplicitTerms.norm e) : ℂ)) =
    (∑ t ∈ idealDivisors c.radical,
      (UniqueFactorizationMonoid.moebius t : ℂ) * χ t /
        (Real.sqrt (ExplicitTerms.norm t) : ℂ)) *
      Vendor.CutoffDifference.moebiusDivisorSum (Sieve.MainBoundary.idealSize F) χ d := by
  rw [radical_euler (c*d) (mul_ne_zero hc0 hd0) χ, radical_euler c hc0 χ,
    moebius_euler d hd0 hd χ]
  rw [primeFactors_mul_eq_union hc0 hd0,
    Finset.prod_union (disjoint_primeFactors (rel hdc).symm)]
end DedekindZetaZeroFree.LargeSieve.Bilinear.DivisorBoundary

end

end

section

noncomputable section
open scoped NumberField Classical BigOperators NNReal
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.MainBoundary
open ExplicitTerms
variable {F : Type} [Field F] [NumberField F]

private lemma rel_of_sup {x y : Ideal (𝓞 F)} (h : x ⊔ y = ⊤) : IsRelPrime x y := by
  intro z hz hz'
  apply Ideal.isUnit_iff.mpr
  apply top_unique
  rw [← h]
  exact sup_le (Ideal.dvd_iff_le.mp hz) (Ideal.dvd_iff_le.mp hz')
private lemma rho_density (a : Ideal (𝓞 F)) :
    sigma4Rho a = Vendor.CutoffDifference.density (Sieve.MainBoundary.idealSize F) a := by
  unfold sigma4Rho badPrimes Vendor.CutoffDifference.density
  rw [UniqueFactorizationMonoid.factors_eq_normalizedFactors]
  apply Finset.prod_congr rfl
  intro p hp
  simp [Sieve.MainBoundary.idealSize]
private lemma rho_mul (a b : Ideal (𝓞 F)) (ha : a ≠ ⊥) (hb : b ≠ ⊥)
    (hab : IsRelPrime a b) : sigma4Rho (a*b) = sigma4Rho a * sigma4Rho b := by
  unfold sigma4Rho badPrimes
  change (∏ p ∈ UniqueFactorizationMonoid.primeFactors (a*b),
    (1 - 1 / (Ideal.absNorm p : ℝ))) = _
  rw [UniqueFactorizationMonoid.primeFactors_mul_eq_union ha hb,
    Finset.prod_union (UniqueFactorizationMonoid.disjoint_primeFactors hab)]
  rfl
private lemma prime_size (p : Ideal (𝓞 F)) (hp : Prime p) :
    1 < ((Sieve.MainBoundary.idealSize F) p : ℝ) := by
  have h0 : Ideal.absNorm p ≠ 0 := fun h => hp.ne_zero (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm p ≠ 1 :=
    fun h => hp.not_isUnit (Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp h))
  have h2 : 1 < Ideal.absNorm p := by omega
  have h2' : (1 : ℝ) < (Ideal.absNorm p : ℝ) := by exact_mod_cast h2
  simpa [Sieve.MainBoundary.idealSize] using h2'

set_option backward.isDefEq.respectTransparency false in

theorem uncollected_boundary (c d j : Ideal (𝓞 F))
    (hc0 : c ≠ ⊥) (hd0 : d ≠ ⊥) (hj0 : j ≠ ⊥)
    (hd : Squarefree d) (hdc : d ⊔ c = ⊤) (hjcd : j ⊔ (c * d) = ⊤)
    (χ : Ideal (𝓞 F) →* ℂ)
    (hχ : ∀ l : Ideal (𝓞 F), Prime l → l ∣ d → χ l ^ 2 = 1)
    (hfixed :
      (∑ t ∈ idealDivisors c.radical, χ t / (Real.sqrt (ExplicitTerms.norm t) : ℂ)) *
      (∑ e ∈ idealDivisors c.radical,
        (UniqueFactorizationMonoid.moebius e : ℂ) * χ e /
          (Real.sqrt (ExplicitTerms.norm e) : ℂ)) = (sigma4Rho c : ℂ))
    (K : ℝ) (hK : 0 < K) :
    (sigma4Rho j : ℂ) *
      (∑ e ∈ idealDivisors (c * d).radical,
        (UniqueFactorizationMonoid.moebius e : ℂ) * χ e /
          (Real.sqrt (ExplicitTerms.norm e) : ℂ)) *
      (∑ t ∈ idealDivisors c.radical, χ t / (Real.sqrt (ExplicitTerms.norm t) : ℂ)) *
      (∑ a ∈ Sieve.idealAdmissibleFinset F c K,
        χ a / (Real.sqrt (ExplicitTerms.norm a) : ℂ)) -
    (sigma4Rho ((c * d) * j) : ℂ) *
      (∑ a ∈ Sieve.idealAdmissibleFinset F (c * d) K,
        χ a / (Real.sqrt (ExplicitTerms.norm a) : ℂ)) =
    (sigma4Rho (c * j) : ℂ) *
      ∑ b ∈ Vendor.CutoffDifference.boundaryElements
          (Sieve.idealAdmissibleFinset F (c * d) K) d,
        (Vendor.CutoffDifference.boundaryCoefficient
          (Sieve.MainBoundary.idealSize F) K
          (Sieve.idealAdmissibleFinset F (c * d) K) d b : ℂ) *
          χ b / (Real.sqrt (ExplicitTerms.norm b) : ℂ) := by
  let n := Sieve.MainBoundary.idealSize F
  let H := Sieve.idealAdmissibleFinset F (c*d) K
  have hH : ∀ a ∈ H, Squarefree a ∧ IsRelPrime a d := by
    intro a ha
    obtain ⟨hs,hcop,_⟩ := (Sieve.mem_idealAdmissibleFinset F (c*d) K a).mp ha
    exact ⟨hs, (rel_of_sup hcop).of_dvd_right (dvd_mul_left d c)⟩
  have hcol := Vendor.CutoffDifference.main_terms_difference_collected n χ prime_size
    d hd0 hd hχ K hK H hH
  have hbase : (∑ a ∈ H, χ a / (Real.sqrt (ExplicitTerms.norm a) : ℂ)) =
      Vendor.CutoffDifference.baseCutoffSum n χ K H := by
    unfold Vendor.CutoffDifference.baseCutoffSum
    apply Finset.sum_congr rfl
    intro a ha
    have haK := ((Sieve.mem_idealAdmissibleFinset F (c*d) K a).mp ha).2.2
    have hn : (n a : ℝ) = ExplicitTerms.norm a := by simp [n, Sieve.MainBoundary.idealSize, ExplicitTerms.norm]
    unfold Vendor.CutoffDifference.normalizedValue Vendor.CutoffDifference.cutoff
    change ExplicitTerms.norm a ≤ K at haK
    rw [hn, if_pos haK]
    simp
  have hjc : IsRelPrime j c := (rel_of_sup hjcd).of_dvd_right (dvd_mul_right c d)
  have hjd : IsRelPrime j d := (rel_of_sup hjcd).of_dvd_right (dvd_mul_left d c)
  have hdc' := rel_of_sup hdc
  have hfac : sigma4Rho ((c*d)*j) = sigma4Rho (c*j) *
      Vendor.CutoffDifference.density n d := by
    rw [rho_mul (c*d) j (mul_ne_zero hc0 hd0) hj0 ((rel_of_sup hjcd).symm)]
    rw [rho_mul c d hc0 hd0 hdc'.symm, rho_mul c j hc0 hj0 hjc.symm, ← rho_density]
    ring
  have hcj : sigma4Rho (c*j) = sigma4Rho c * sigma4Rho j :=
    rho_mul c j hc0 hj0 hjc.symm
  rw [DivisorBoundary.moebius_radical_reindex c d hc0 hd0 hd hdc χ,
    DivisorBoundary.admissible_normalized_reindex c d hd0 hd hdc K χ, hfac]
  change (sigma4Rho j : ℂ) * (_ * Vendor.CutoffDifference.moebiusDivisorSum n χ d) * _ *
      Vendor.CutoffDifference.divisorCutoffSum n χ K H d -
    ((sigma4Rho (c*j) * Vendor.CutoffDifference.density n d : ℝ) : ℂ) *
      (∑ a ∈ H, χ a / (Real.sqrt (ExplicitTerms.norm a) : ℂ)) = _
  rw [hbase]
  have hcol' : (∑ b ∈ Vendor.CutoffDifference.boundaryElements H d,
      (Vendor.CutoffDifference.boundaryCoefficient n K H d b : ℂ) *
      χ b / (Real.sqrt (ExplicitTerms.norm b) : ℂ)) =
      Vendor.CutoffDifference.divisorCutoffSum n χ K H d *
        Vendor.CutoffDifference.moebiusDivisorSum n χ d -
      Vendor.CutoffDifference.baseCutoffSum n χ K H *
        (Vendor.CutoffDifference.density n d : ℂ) := by
    rw [hcol]
    apply Finset.sum_congr rfl
    intro b hb
    unfold Vendor.CutoffDifference.normalizedValue
    have hn : (n b : ℝ) = ExplicitTerms.norm b := by simp [n, Sieve.MainBoundary.idealSize, ExplicitTerms.norm]
    rw [hn]
    ring
  change _ = (sigma4Rho (c*j) : ℂ) *
    (∑ b ∈ Vendor.CutoffDifference.boundaryElements H d,
      (Vendor.CutoffDifference.boundaryCoefficient n K H d b : ℂ) *
      χ b / (Real.sqrt (ExplicitTerms.norm b) : ℂ))
  rw [hcol', hcj]
  push_cast
  calc
    _ = (sigma4Rho j : ℂ) *
        ((∑ t ∈ idealDivisors c.radical, χ t / (Real.sqrt (ExplicitTerms.norm t) : ℂ)) *
        (∑ e ∈ idealDivisors c.radical, (UniqueFactorizationMonoid.moebius e : ℂ) * χ e /
          (Real.sqrt (ExplicitTerms.norm e) : ℂ))) *
        (Vendor.CutoffDifference.divisorCutoffSum n χ K H d *
          Vendor.CutoffDifference.moebiusDivisorSum n χ d) -
        (sigma4Rho c : ℂ) * (sigma4Rho j : ℂ) *
          Vendor.CutoffDifference.baseCutoffSum n χ K H *
          (Vendor.CutoffDifference.density n d : ℂ) := by ring
    _ = _ := by rw [hfixed]; ring
end DedekindZetaZeroFree.LargeSieve.Bilinear.MainBoundary

end

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.DiagonalContribution
section










namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical
open DedekindZetaZeroFree

variable {F : Type} [Field F] [NumberField F]

theorem primitive_product_not_principal
    (u v : Ideal (𝓞 F)) (hu : u ≠ ⊥) (hv : v ≠ ⊥)
    (huv : u ⊔ v = ⊤) (hne : u * v ≠ ⊤)
    (ψ : RayClassCharacter F (u * v)) (hψ : ψ.IsPrimitive) :
    ¬ ψ.IsPrincipal := by
  intro hp
  exact hne (RayOperations.modulus_eq_top_of_primitive_principal ψ hψ hp)

theorem annular_diagonal_restricted_bound (F : Type) [Field F] [NumberField F]
    (W : ℝ → ℝ) (hWcont : Continuous W) (hWnonneg : ∀ x, 0 ≤ W x)
    (hWsupp : ∀ x, x < 1 / 2 ∨ 5 / 2 < x → W x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (c : Ideal (𝓞 F)) (Q : QuadraticHeckeFamily F c)
        (M : ℝ) (d : Ideal (𝓞 F)) (z : ℂ) (P : Ideal (𝓞 F) → Prop),
        1 ≤ M → Squarefree d → d ⊔ c = ⊤ →
        (∑ᶠ a : Ideal (𝓞 F),
          if a ≠ ⊥ ∧ a ⊔ c = ⊤ ∧ P a then
            W ((Ideal.absNorm a : ℝ) / M) * ‖z * (Q.χ d) a‖ ^ 2
          else 0) ≤ C * M * ‖z‖ ^ 2 := by
  obtain ⟨x₀, -, hx₀max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2)) hWcont.continuousOn
  set B : ℝ := W x₀ with hBdef
  have hB0 : 0 ≤ B := hBdef ▸ hWnonneg x₀
  have hBW : ∀ t : ℝ, W t ≤ B := by
    intro t
    by_cases ht : t ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
    · exact hx₀max ht
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rw [hWsupp t ht]
      exact hB0
  obtain ⟨A, hA1, hA⟩ := DedekindZetaZeroFree.LargeSieve.exists_ideal_count_bound F
  refine ⟨B * A * (5 / 2), by nlinarith [hB0, hA1], ?_⟩
  intro c Q M d z P hM hdsq hdc
  have hMpos : 0 < M := lt_of_lt_of_le one_pos hM
  have hz0 : (0 : ℝ) ≤ ‖z‖ ^ 2 := by positivity
  have hterm : ∀ a : Ideal (𝓞 F),
      (if a ≠ ⊥ ∧ a ⊔ c = ⊤ ∧ P a then
        W ((Ideal.absNorm a : ℝ) / M) * ‖z * (Q.χ d) a‖ ^ 2 else 0) ≤ B * ‖z‖ ^ 2 := by
    intro a
    by_cases h : a ≠ ⊥ ∧ a ⊔ c = ⊤ ∧ P a
    · rw [if_pos h]
      have hχ : ‖(Q.χ d) a‖ ≤ 1 := quadraticFamily_norm_le_one Q hdsq hdc a
      have hz : ‖z * (Q.χ d) a‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        have h1 : ‖z * (Q.χ d) a‖ ≤ ‖z‖ := by
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_left hχ (norm_nonneg z)).trans_eq (mul_one _)
        nlinarith [norm_nonneg (z * (Q.χ d) a), norm_nonneg z]
      exact mul_le_mul (hBW _) hz (by positivity) hB0
    · rw [if_neg h]
      exact mul_nonneg hB0 hz0
  have hsupp : Function.support (fun a : Ideal (𝓞 F) =>
      if a ≠ ⊥ ∧ a ⊔ c = ⊤ ∧ P a then
        W ((Ideal.absNorm a : ℝ) / M) * ‖z * (Q.χ d) a‖ ^ 2 else 0)
      ⊆ (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F ((5 / 2) * M) : Set (Ideal (𝓞 F))) := by
    intro a ha
    simp only [Function.mem_support, ne_eq] at ha
    by_cases h : a ≠ ⊥ ∧ a ⊔ c = ⊤ ∧ P a
    · rw [if_pos h] at ha
      have hWne : W ((Ideal.absNorm a : ℝ) / M) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at ha
        exact ha rfl
      have hlt : (Ideal.absNorm a : ℝ) / M ≤ 5 / 2 := by
        by_contra hcon
        exact hWne (hWsupp _ (Or.inr (not_le.mp hcon)))
      have : (Ideal.absNorm a : ℝ) ≤ (5 / 2) * M := by
        rw [div_le_iff₀ hMpos] at hlt
        linarith
      simpa using this
    · rw [if_neg h] at ha
      exact absurd rfl ha
  calc ∑ᶠ a : Ideal (𝓞 F),
        (if a ≠ ⊥ ∧ a ⊔ c = ⊤ ∧ P a then
          W ((Ideal.absNorm a : ℝ) / M) * ‖z * (Q.χ d) a‖ ^ 2 else 0)
      = ∑ a ∈ DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F ((5 / 2) * M),
          (if a ≠ ⊥ ∧ a ⊔ c = ⊤ ∧ P a then
            W ((Ideal.absNorm a : ℝ) / M) * ‖z * (Q.χ d) a‖ ^ 2 else 0) :=
        finsum_eq_finsetSum_of_support_subset _ hsupp
    _ ≤ ∑ _a ∈ DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F ((5 / 2) * M), B * ‖z‖ ^ 2 :=
        Finset.sum_le_sum (fun a _ => hterm a)
    _ = ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F ((5 / 2) * M)).card : ℝ) * (B * ‖z‖ ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (A * ((5 / 2) * M)) * (B * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (hA ((5 / 2) * M) (by nlinarith)) (mul_nonneg hB0 hz0)
    _ = B * A * (5 / 2) * M * ‖z‖ ^ 2 := by ring

noncomputable def diagonalContribution
    {c : Ideal (𝓞 F)} (Q : QuadraticHeckeFamily F c)
    (W : ℝ → ℝ) (M N : ℝ) (d : Ideal (𝓞 F)) (g : Q.G)
    (lam : Ideal (𝓞 F) → ℂ) (P : Ideal (𝓞 F) → Prop) : ℝ :=
  if d ∈ Sieve.paperShell F c N ∧ Q.cls d = g then
    ∑ᶠ a : Ideal (𝓞 F), if a ≠ ⊥ ∧ a ⊔ c = ⊤ ∧ P a then
      W ((Ideal.absNorm a : ℝ) / M) * ‖lam d * (Q.χ d) a‖ ^ 2
    else 0
  else 0

theorem diagonalContribution_bound (F : Type) [Field F] [NumberField F]
    (W : ℝ → ℝ) (hW : Sieve.SieveWeight W) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (c : Ideal (𝓞 F)) (Q : QuadraticHeckeFamily F c)
        (M N : ℝ) (d : Ideal (𝓞 F)) (g : Q.G)
        (lam : Ideal (𝓞 F) → ℂ) (P : Ideal (𝓞 F) → Prop),
        1 ≤ M → 1 ≤ N →
        diagonalContribution Q W M N d g lam P ≤ C * M * ‖lam d‖ ^ 2 ∧
        diagonalContribution Q W M N d g lam P ≤
          C * M * ∑ b ∈ Sieve.paperShell F c N, ‖lam b‖ ^ 2 := by
  have hsupp : ∀ x : ℝ, x < 1 / 2 ∨ 5 / 2 < x → W x = 0 := by
    intro x hx
    refine hW.zero_outside x (fun hmem => ?_)
    exact hx.elim (fun h1 => absurd hmem.1 (not_le.mpr h1))
      (fun h2 => absurd hmem.2 (not_le.mpr h2))
  obtain ⟨C, hC0, hC⟩ := annular_diagonal_restricted_bound F W hW.smooth.continuous hW.nonneg hsupp
  refine ⟨C, hC0, ?_⟩
  intro c Q M N d g lam P hM hN
  have hCM : 0 ≤ C * M := mul_nonneg hC0 (by linarith)
  by_cases hd : d ∈ Sieve.paperShell F c N ∧ Q.cls d = g
  · obtain ⟨hdmem, hdcls⟩ := hd
    obtain ⟨hdsq, hdc, -, -⟩ := (Sieve.mem_paperShell F c N d).mp hdmem
    have hbound := hC c Q M d (lam d) P hM hdsq hdc
    have hval : diagonalContribution Q W M N d g lam P =
        ∑ᶠ a : Ideal (𝓞 F),
          if a ≠ ⊥ ∧ a ⊔ c = ⊤ ∧ P a then
            W ((Ideal.absNorm a : ℝ) / M) * ‖lam d * (Q.χ d) a‖ ^ 2
          else 0 := by
      unfold diagonalContribution
      rw [if_pos ⟨hdmem, hdcls⟩]
    constructor
    · rw [hval]; exact hbound
    · rw [hval]
      have henergy : ‖lam d‖ ^ 2 ≤ Sieve.energy F c N lam := by
        unfold Sieve.energy
        exact Finset.single_le_sum (f := fun b => ‖lam b‖ ^ 2) (fun b _ => by positivity) hdmem
      exact hbound.trans (mul_le_mul_of_nonneg_left henergy hCM)
  · have h0 : diagonalContribution Q W M N d g lam P = 0 := by
      unfold diagonalContribution
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hd ⟨h1, h2⟩
    have hrhs : 0 ≤ C * M * ∑ b ∈ Sieve.paperShell F c N, ‖lam b‖ ^ 2 :=
      mul_nonneg hCM (Finset.sum_nonneg (fun b _ => by positivity))
    exact ⟨by rw [h0]; exact mul_nonneg hCM (by positivity), by rw [h0]; exact hrhs⟩

noncomputable def offDiagonalT3
    {c : Ideal (𝓞 F)} (Q : QuadraticHeckeFamily F c)
    (W : ℝ → ℝ) (M N K : ℝ) (d : Ideal (𝓞 F)) (g : Q.G)
    (lam : Ideal (𝓞 F) → ℂ) : ℂ :=
  ∑ b1 ∈ Sieve.paperShell F c N, ∑ b2 ∈ Sieve.paperShell F c N,
    if b1 ≠ b2 ∧ b1 ⊔ b2 = d ∧ Q.cls b1 = g ∧ Q.cls b2 = g then
      lam b1 * (starRingEnd ℂ) (lam b2) *
        (∑ a ∈ Sieve.kernelRows F c M K,
          (W ((Ideal.absNorm a : ℝ) / M) : ℂ) *
            (Q.χ b1) a * (starRingEnd ℂ) ((Q.χ b2) a))
    else 0

noncomputable def t3Term {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
    (Q : QuadraticHeckeFamily F c) (W : ℝ → ℝ) (M K : ℝ) (d : Ideal (𝓞 F)) (g : Q.G)
    (lam : Ideal (𝓞 F) → ℂ) (b1 b2 : Ideal (𝓞 F)) : ℂ :=
  if b1 ⊔ b2 = d ∧ Q.cls b1 = g ∧ Q.cls b2 = g then
    lam b1 * (starRingEnd ℂ) (lam b2) *
      (∑ a ∈ Sieve.kernelRows F c M K,
        (W ((Ideal.absNorm a : ℝ) / M) : ℂ) *
          (Q.χ b1) a * (starRingEnd ℂ) ((Q.χ b2) a))
  else 0

noncomputable def t3Diag {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
    (Q : QuadraticHeckeFamily F c) (W : ℝ → ℝ) (M K : ℝ)
    (lam : Ideal (𝓞 F) → ℂ) (b : Ideal (𝓞 F)) : ℂ :=
  lam b * (starRingEnd ℂ) (lam b) *
    (∑ a ∈ Sieve.kernelRows F c M K,
      (W ((Ideal.absNorm a : ℝ) / M) : ℂ) *
        (Q.χ b) a * (starRingEnd ℂ) ((Q.χ b) a))

private theorem sum_diagonal_split {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → α → ℂ) :
    (∑ x ∈ s, ∑ y ∈ s, f x y) =
      (∑ x ∈ s, ∑ y ∈ s, if x = y then f x y else 0) +
      (∑ x ∈ s, ∑ y ∈ s, if x ≠ y then f x y else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  by_cases h : x = y <;> simp [h]

theorem T3_eq_diagonal_add_offDiagonal
    {c : Ideal (𝓞 F)} (Q : QuadraticHeckeFamily F c)
    (W : ℝ → ℝ) (hW : Sieve.SieveWeight W)
    (M N K : ℝ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hK : 0 < K)
    (d : Ideal (𝓞 F)) (g : Q.G) (lam : Ideal (𝓞 F) → ℂ) :
    Sieve.T3 F c Q W M N K d g lam =
      (diagonalContribution Q W M N d g lam (fun a => K < Sieve.s a) : ℂ) +
        offDiagonalT3 Q W M N K d g lam := by
  have hT3 : Sieve.T3 F c Q W M N K d g lam =
      ∑ b1 ∈ Sieve.paperShell F c N, ∑ b2 ∈ Sieve.paperShell F c N,
        t3Term Q W M K d g lam b1 b2 := rfl
  rw [hT3, sum_diagonal_split (Sieve.paperShell F c N) (t3Term Q W M K d g lam)]
  have hdiag : (∑ b1 ∈ Sieve.paperShell F c N, ∑ b2 ∈ Sieve.paperShell F c N,
        if b1 = b2 then t3Term Q W M K d g lam b1 b2 else 0) =
      (diagonalContribution Q W M N d g lam (fun a => K < Sieve.s a) : ℂ) := by
    have hcollapse : ∀ b1 : Ideal (𝓞 F),
        (∑ b2 ∈ Sieve.paperShell F c N,
            if b1 = b2 then t3Term Q W M K d g lam b1 b2 else 0) =
          if b1 ∈ Sieve.paperShell F c N then t3Term Q W M K d g lam b1 b1 else 0 :=
      fun b1 => Finset.sum_ite_eq _ b1 (fun b2 => t3Term Q W M K d g lam b1 b2)
    have h1 : (∑ b1 ∈ Sieve.paperShell F c N, ∑ b2 ∈ Sieve.paperShell F c N,
          if b1 = b2 then t3Term Q W M K d g lam b1 b2 else 0) =
        ∑ b1 ∈ Sieve.paperShell F c N,
          (if b1 ∈ Sieve.paperShell F c N then t3Term Q W M K d g lam b1 b1 else 0) :=
      Finset.sum_congr rfl (fun b1 _ => hcollapse b1)
    have h2 : (∑ b1 ∈ Sieve.paperShell F c N,
          (if b1 ∈ Sieve.paperShell F c N then t3Term Q W M K d g lam b1 b1 else 0)) =
        ∑ b1 ∈ Sieve.paperShell F c N, t3Term Q W M K d g lam b1 b1 :=
      Finset.sum_congr rfl (fun b1 hb1 => by rw [if_pos hb1])
    have h3 : ∀ b : Ideal (𝓞 F), t3Term Q W M K d g lam b b =
        (if b = d ∧ Q.cls b = g then t3Diag Q W M K lam b else 0) := by
      intro b
      unfold t3Term t3Diag
      rw [sup_idem]
      by_cases h : b = d ∧ Q.cls b = g <;> simp [h]
    have h4 : (∑ b1 ∈ Sieve.paperShell F c N, t3Term Q W M K d g lam b1 b1) =
        ∑ b ∈ Sieve.paperShell F c N,
          (if b = d ∧ Q.cls b = g then t3Diag Q W M K lam b else 0) :=
      Finset.sum_congr rfl (fun b _ => h3 b)
    have hcongr : (∑ b ∈ Sieve.paperShell F c N,
          (if b = d ∧ Q.cls b = g then t3Diag Q W M K lam b else 0)) =
        ∑ b ∈ Sieve.paperShell F c N,
          (if b = d then (if Q.cls b = g then t3Diag Q W M K lam b else 0) else 0) :=
      Finset.sum_congr rfl (fun b _ => by by_cases h : b = d <;> simp [h])
    have h5 : (∑ b ∈ Sieve.paperShell F c N,
          (if b = d then (if Q.cls b = g then t3Diag Q W M K lam b else 0) else 0)) =
        (if d ∈ Sieve.paperShell F c N ∧ Q.cls d = g then t3Diag Q W M K lam d else 0) := by
      rw [Finset.sum_ite_eq' (Sieve.paperShell F c N) d
        (fun b => if Q.cls b = g then t3Diag Q W M K lam b else 0)]
      by_cases hd : d ∈ Sieve.paperShell F c N <;> by_cases hg : Q.cls d = g <;>
        simp [hd, hg]
    rw [h1, h2, h4, hcongr, h5]
    have hAd : t3Diag Q W M K lam d =
        ((∑ᶠ a : Ideal (𝓞 F), if a ≠ ⊥ ∧ a ⊔ c = ⊤ ∧ K < Sieve.s a then
            W ((Ideal.absNorm a : ℝ) / M) * ‖lam d * (Q.χ d) a‖ ^ 2 else 0 : ℝ) : ℂ) := by
      unfold t3Diag
      have hsupp : Function.support (fun a : Ideal (𝓞 F) =>
          if a ≠ ⊥ ∧ a ⊔ c = ⊤ ∧ K < Sieve.s a then
            W ((Ideal.absNorm a : ℝ) / M) * ‖lam d * (Q.χ d) a‖ ^ 2 else 0)
          ⊆ (Sieve.kernelRows F c M K : Set (Ideal (𝓞 F))) := by
        intro a ha
        simp only [Function.mem_support, ne_eq] at ha
        by_cases h : a ≠ ⊥ ∧ a ⊔ c = ⊤ ∧ K < Sieve.s a
        · rw [if_pos h] at ha
          have hWne : W ((Ideal.absNorm a : ℝ) / M) ≠ 0 := by
            intro h0
            rw [h0, zero_mul] at ha
            exact ha rfl
          have hle : (Ideal.absNorm a : ℝ) ≤ (5 / 2) * M := by
            have hMpos : 0 < M := lt_of_lt_of_le one_pos hM
            have hlt : (Ideal.absNorm a : ℝ) / M ≤ 5 / 2 := by
              by_contra hcon
              exact hWne (hW.zero_outside _ (fun hmem =>
                absurd hmem.2 (not_le.mpr (not_le.mp hcon))))
            rw [div_le_iff₀ hMpos] at hlt
            linarith
          unfold Sieve.kernelRows
          exact Finset.mem_filter.mpr ⟨DedekindZetaZeroFree.LargeSieve.mem_boundedNormIdeals.mpr hle, h⟩
        · rw [if_neg h] at ha
          exact absurd rfl ha
      rw [finsum_eq_finsetSum_of_support_subset _ hsupp]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      have hCa : a ≠ ⊥ ∧ a ⊔ c = ⊤ ∧ K < Sieve.s a := by
        unfold Sieve.kernelRows at ha
        exact (Finset.mem_filter.mp ha).2
      rw [if_pos hCa]
      have h1 : ‖lam d * (Q.χ d) a‖ ^ 2 = ‖lam d‖ ^ 2 * ‖(Q.χ d) a‖ ^ 2 := by
        rw [norm_mul]; ring
      have hx : ((‖lam d‖ ^ 2 : ℝ) : ℂ) = lam d * (starRingEnd ℂ) (lam d) := by
        push_cast; rw [← Complex.mul_conj']
      have hy : ((‖(Q.χ d) a‖ ^ 2 : ℝ) : ℂ) =
          (Q.χ d) a * (starRingEnd ℂ) ((Q.χ d) a) := by
        push_cast; rw [← Complex.mul_conj']
      rw [h1, Complex.ofReal_mul, Complex.ofReal_mul, hx, hy]
      ring
    by_cases hd : d ∈ Sieve.paperShell F c N ∧ Q.cls d = g
    · rw [if_pos hd, hAd]
      unfold diagonalContribution
      rw [if_pos hd]
    · rw [if_neg hd]
      unfold diagonalContribution
      rw [if_neg hd]
      norm_num
  have hoff : (∑ b1 ∈ Sieve.paperShell F c N, ∑ b2 ∈ Sieve.paperShell F c N,
        if b1 ≠ b2 then t3Term Q W M K d g lam b1 b2 else 0) =
      offDiagonalT3 Q W M N K d g lam := by
    unfold offDiagonalT3
    refine Finset.sum_congr rfl (fun b1 _ => Finset.sum_congr rfl (fun b2 _ => ?_))
    by_cases h : b1 = b2
    · simp [h]
    · unfold t3Term
      simp [h]
  rw [hdiag, hoff]

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.MaskedCoreShellBounds
section








namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

private lemma paperShell_subset_boundedNormIdeals (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (T : ℝ) :
    paperShell F c T ⊆ DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F (2 * T) := by
  intro I hI
  rw [mem_paperShell] at hI
  rw [DedekindZetaZeroFree.LargeSieve.mem_boundedNormIdeals]
  exact hI.2.2.2

private lemma card_paperShell_le (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (T : ℝ) {A : ℝ}
    (count : ∀ X : ℝ, 1 ≤ X → ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F X).card : ℝ) ≤ A * X)
    (hT : 1 ≤ 2 * T) :
    ((paperShell F c T).card : ℝ) ≤ A * (2 * T) := by
  have h1 : (paperShell F c T).card ≤ (DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F (2 * T)).card :=
    Finset.card_le_card (paperShell_subset_boundedNormIdeals F c T)
  have h2 : ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F (2 * T)).card : ℝ) ≤ A * (2 * T) := count (2 * T) hT
  exact le_trans (by exact_mod_cast h1) h2

private lemma paperShell_subset_singleton_top (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (T : ℝ) (hT : T < 1) :
    paperShell F c T ⊆ {⊤} := by
  intro I hI
  rw [Finset.mem_singleton]
  rw [mem_paperShell] at hI
  obtain ⟨hsf, hcop, -, hle⟩ := hI
  have hmem : I ∈ idealAdmissibleFinset F c (2 * T) :=
    (mem_idealAdmissibleFinset F c (2 * T) I).mpr ⟨hsf, hcop, hle⟩
  have hne : I ≠ ⊥ := fun h => bot_not_mem_idealAdmissibleFinset F c (2 * T) (h ▸ hmem)
  have hne' : Ideal.absNorm I ≠ 0 := fun h0 =>
    hne ((Ideal.absNorm_eq_zero_iff).mp h0)
  have hpos : 1 ≤ Ideal.absNorm I := Nat.one_le_iff_ne_zero.mpr hne'
  have hlt2 : Ideal.absNorm I < 2 := by
    have h : (Ideal.absNorm I : ℝ) < 2 := lt_of_le_of_lt hle (by linarith)
    exact_mod_cast h
  exact Ideal.absNorm_eq_one_iff.mp (le_antisymm (by omega) hpos)

private lemma card_paperShell_le_one (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (T : ℝ) (hT : T < 1) : (paperShell F c T).card ≤ 1 := by
  have := Finset.card_le_card (paperShell_subset_singleton_top F c T hT)
  simpa using this

private lemma paperShell_chi_norm_le_one
    {F : Type} [Field F] [NumberField F]
    {c : Ideal (𝓞 F)} (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    {q : Ideal (𝓞 F)} (hcq : c ∣ q) {T : ℝ}
    {u : Ideal (𝓞 F)} (hu : u ∈ paperShell F q T) (v : Ideal (𝓞 F)) :
    ‖(Q.χ u) v‖ ≤ 1 := by
  rw [mem_paperShell] at hu
  obtain ⟨hsf, hcop, -, -⟩ := hu
  have hqc : q ≤ c := by
    obtain ⟨d, rfl⟩ := hcq
    exact Ideal.mul_le_left
  have hc : u ⊔ c = ⊤ :=
    top_le_iff.mp (le_trans (le_of_eq hcop.symm) (sup_le_sup_left hqc u))
  exact DedekindZetaZeroFree.LargeSieve.quadraticFamily_norm_le_one Q hsf hc v

private lemma inner_paperShell_sq_le
    {F : Type} [Field F] [NumberField F]
    {c : Ideal (𝓞 F)} (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    {q : Ideal (𝓞 F)} (hcq : c ∣ q) (T : ℝ)
    (μ α : Ideal (𝓞 F) → ℂ)
    (hα : ∀ u ∈ paperShell F q T, ‖α u‖ ≤ 1) (v : Ideal (𝓞 F)) :
    ‖∑ u ∈ paperShell F q T, μ u * α u * (Q.χ u) v‖ ^ 2 ≤
      ((paperShell F q T).card : ℝ) * ∑ u ∈ paperShell F q T, ‖μ u‖ ^ 2 := by
  have hterm : ∀ u ∈ paperShell F q T, ‖μ u * α u * (Q.χ u) v‖ ≤ ‖μ u‖ := by
    intro u hu
    rw [norm_mul, norm_mul]
    have h1 := hα u hu
    have h2 := paperShell_chi_norm_le_one Q hcq hu v
    have hprod : ‖α u‖ * ‖(Q.χ u) v‖ ≤ 1 := by
      simpa using mul_le_mul h1 h2 (norm_nonneg ((Q.χ u) v)) zero_le_one
    calc ‖μ u‖ * ‖α u‖ * ‖(Q.χ u) v‖ = ‖μ u‖ * (‖α u‖ * ‖(Q.χ u) v‖) := by ring
      _ ≤ ‖μ u‖ * 1 := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = ‖μ u‖ := by ring
  have hsum : ‖∑ u ∈ paperShell F q T, μ u * α u * (Q.χ u) v‖ ≤
      ∑ u ∈ paperShell F q T, ‖μ u‖ :=
    le_trans (norm_sum_le _ _) (Finset.sum_le_sum hterm)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (paperShell F q T)
      (fun u => ‖μ u‖) (fun _ => (1 : ℝ))
  have hCS' : (∑ u ∈ paperShell F q T, ‖μ u‖) ^ 2 ≤
      (∑ u ∈ paperShell F q T, ‖μ u‖ ^ 2) * ((paperShell F q T).card : ℝ) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using hCS
  calc ‖∑ u ∈ paperShell F q T, μ u * α u * (Q.χ u) v‖ ^ 2
      ≤ (∑ u ∈ paperShell F q T, ‖μ u‖) ^ 2 := by
        nlinarith [hsum, norm_nonneg (∑ u ∈ paperShell F q T, μ u * α u * (Q.χ u) v),
          Finset.sum_nonneg (fun u (_ : u ∈ paperShell F q T) => norm_nonneg (μ u))]
    _ ≤ (∑ u ∈ paperShell F q T, ‖μ u‖ ^ 2) * ((paperShell F q T).card : ℝ) := hCS'
    _ = ((paperShell F q T).card : ℝ) * ∑ u ∈ paperShell F q T, ‖μ u‖ ^ 2 := by ring

private lemma masked_sum_le_card_mul
    {F : Type} [Field F] [NumberField F]
    {c : Ideal (𝓞 F)} (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    {q : Ideal (𝓞 F)} (hcq : c ∣ q) (S T : ℝ)
    (μ α β : Ideal (𝓞 F) → ℂ)
    (hα : ∀ u ∈ paperShell F q T, ‖α u‖ ≤ 1)
    (hβ : ∀ v ∈ paperShell F q S, ‖β v‖ ≤ 1) :
    (∑ v ∈ paperShell F q S, ‖β v * (∑ u ∈ paperShell F q T, μ u * α u * (Q.χ u) v)‖ ^ 2)
      ≤ ((paperShell F q S).card : ℝ) *
          (((paperShell F q T).card : ℝ) * ∑ u ∈ paperShell F q T, ‖μ u‖ ^ 2) := by
  have hstep : ∀ v ∈ paperShell F q S,
      ‖β v * (∑ u ∈ paperShell F q T, μ u * α u * (Q.χ u) v)‖ ^ 2 ≤
        ((paperShell F q T).card : ℝ) * ∑ u ∈ paperShell F q T, ‖μ u‖ ^ 2 := by
    intro v hv
    have hb := hβ v hv
    have hin := inner_paperShell_sq_le Q hcq T μ α hα v
    have hX : ‖β v * (∑ u ∈ paperShell F q T, μ u * α u * (Q.χ u) v)‖ ≤
        ‖∑ u ∈ paperShell F q T, μ u * α u * (Q.χ u) v‖ := by
      rw [norm_mul]
      calc ‖β v‖ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
        _ = _ := one_mul _
    calc ‖β v * (∑ u ∈ paperShell F q T, μ u * α u * (Q.χ u) v)‖ ^ 2
        ≤ ‖∑ u ∈ paperShell F q T, μ u * α u * (Q.χ u) v‖ ^ 2 := by
          nlinarith [hX,
            norm_nonneg (β v * (∑ u ∈ paperShell F q T, μ u * α u * (Q.χ u) v)),
            norm_nonneg (∑ u ∈ paperShell F q T, μ u * α u * (Q.χ u) v)]
      _ ≤ _ := hin
  calc (∑ v ∈ paperShell F q S, ‖β v * (∑ u ∈ paperShell F q T, μ u * α u * (Q.χ u) v)‖ ^ 2)
      ≤ ∑ v ∈ paperShell F q S,
          (((paperShell F q T).card : ℝ) * ∑ u ∈ paperShell F q T, ‖μ u‖ ^ 2) :=
        Finset.sum_le_sum hstep
    _ = ((paperShell F q S).card : ℝ) *
          (((paperShell F q T).card : ℝ) * ∑ u ∈ paperShell F q T, ‖μ u‖ ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma two_A_scale_le {A C ε x E : ℝ} (hA : 1 ≤ A) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hx : 1 ≤ x) (hE : 0 ≤ E) :
    2 * A * x * E ≤ (C + 2 * A + 1) * x ^ ε * (x + 1) * E := by
  have hr : 1 ≤ x ^ ε := Real.one_le_rpow hx hε
  have hx0 : 0 ≤ x := by linarith
  have hCA0 : 0 ≤ C + 2 * A + 1 := by linarith
  have hCA : 2 * A ≤ C + 2 * A + 1 := by linarith
  have step1 : 2 * A * x ≤ (C + 2 * A + 1) * x := mul_le_mul_of_nonneg_right hCA hx0
  have hxl : x ≤ x ^ ε * (x + 1) := by
    calc x = 1 * x := by ring
      _ ≤ x ^ ε * x := mul_le_mul_of_nonneg_right hr hx0
      _ ≤ x ^ ε * (x + 1) := mul_le_mul_of_nonneg_left (by linarith) (le_trans zero_le_one hr)
  calc 2 * A * x * E ≤ (C + 2 * A + 1) * x * E := mul_le_mul_of_nonneg_right step1 hE
    _ ≤ (C + 2 * A + 1) * x ^ ε * (x + 1) * E := by
        apply mul_le_mul_of_nonneg_right _ hE
        calc (C + 2 * A + 1) * x ≤ (C + 2 * A + 1) * (x ^ ε * (x + 1)) :=
              mul_le_mul_of_nonneg_left hxl hCA0
          _ = (C + 2 * A + 1) * x ^ ε * (x + 1) := by ring

theorem peeling_masked_small_shells
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) (hcq : c ∣ q)
    (ε C A : ℝ) (hε : 0 ≤ ε) (hC : 0 ≤ C) (hA : 1 ≤ A)
    (count : ∀ X : ℝ, 1 ≤ X →
      ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F X).card : ℝ) ≤ A * X)
    (core : ∀ S T : ℝ, 1 ≤ S → 1 ≤ T → ∀ μ : Ideal (𝓞 F) → ℂ,
      (∑ v ∈ paperShell F q S, ‖∑ u ∈ paperShell F q T, μ u * (Q.χ u) v‖ ^ 2) ≤
        C * (S * T) ^ ε * (S + T) * ∑ u ∈ paperShell F q T, ‖μ u‖ ^ 2)
    (S T : ℝ) (hS : 0 < S) (hT : 0 < T)
    (μ α β : Ideal (𝓞 F) → ℂ)
    (hα : ∀ u ∈ paperShell F q T, ‖α u‖ ≤ 1)
    (hβ : ∀ v ∈ paperShell F q S, ‖β v‖ ≤ 1) :
    (∑ v ∈ paperShell F q S,
      ‖β v * (∑ u ∈ paperShell F q T, μ u * α u * (Q.χ u) v)‖ ^ 2) ≤
      (C + 2 * A + 1) * (max 1 S * max 1 T) ^ ε * (max 1 S + max 1 T) *
        ∑ u ∈ paperShell F q T, ‖μ u‖ ^ 2 := by
  set E := ∑ u ∈ paperShell F q T, ‖μ u‖ ^ 2 with hE
  have hE0 : 0 ≤ E := by rw [hE]; exact Finset.sum_nonneg (fun u _ => sq_nonneg _)
  rcases le_or_gt 1 S with hS1 | hS1
  · rcases le_or_gt 1 T with hT1 | hT1
    ·
      have hcore' := core S T hS1 hT1 (fun u => μ u * α u)
      have hinner : ∑ u ∈ paperShell F q T, ‖μ u * α u‖ ^ 2 ≤ E := by
        rw [hE]
        apply Finset.sum_le_sum
        intro u hu
        rw [norm_mul, mul_pow]
        have h := hα u hu
        have h2 : ‖α u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h
        calc ‖μ u‖ ^ 2 * ‖α u‖ ^ 2 ≤ ‖μ u‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
          _ = ‖μ u‖ ^ 2 := by ring
      have hstep1 : (∑ v ∈ paperShell F q S,
            ‖β v * (∑ u ∈ paperShell F q T, μ u * α u * (Q.χ u) v)‖ ^ 2)
          ≤ ∑ v ∈ paperShell F q S,
            ‖∑ u ∈ paperShell F q T, μ u * α u * (Q.χ u) v‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro v hv
        have hb := hβ v hv
        have hX : ‖β v * (∑ u ∈ paperShell F q T, μ u * α u * (Q.χ u) v)‖ ≤
            ‖∑ u ∈ paperShell F q T, μ u * α u * (Q.χ u) v‖ := by
          rw [norm_mul]
          calc ‖β v‖ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
            _ = _ := one_mul _
        nlinarith [hX,
          norm_nonneg (β v * (∑ u ∈ paperShell F q T, μ u * α u * (Q.χ u) v)),
          norm_nonneg (∑ u ∈ paperShell F q T, μ u * α u * (Q.χ u) v)]
      calc (∑ v ∈ paperShell F q S,
            ‖β v * (∑ u ∈ paperShell F q T, μ u * α u * (Q.χ u) v)‖ ^ 2)
          ≤ (∑ v ∈ paperShell F q S,
              ‖∑ u ∈ paperShell F q T, μ u * α u * (Q.χ u) v‖ ^ 2) := hstep1
        _ ≤ C * (S * T) ^ ε * (S + T) * ∑ u ∈ paperShell F q T, ‖μ u * α u‖ ^ 2 := hcore'
        _ ≤ C * (S * T) ^ ε * (S + T) * E :=
              mul_le_mul_of_nonneg_left hinner (by
                have h1 : 0 ≤ (S * T) ^ ε := Real.rpow_nonneg (by positivity) ε
                positivity)
        _ ≤ (C + 2 * A + 1) * (max 1 S * max 1 T) ^ ε * (max 1 S + max 1 T) * E := by
              rw [max_eq_right hS1, max_eq_right hT1]
              have hP : 0 ≤ (S * T) ^ ε * (S + T) * E := by
                have h1 : 0 ≤ (S * T) ^ ε := Real.rpow_nonneg (by positivity) ε
                positivity
              nlinarith [hP, hA, hC, hE0]
    ·
      have hcrude := masked_sum_le_card_mul Q hcq S T μ α β hα hβ
      have hcardT : ((paperShell F q T).card : ℝ) ≤ 1 := by
        exact_mod_cast card_paperShell_le_one F q T hT1
      have hcardS : ((paperShell F q S).card : ℝ) ≤ A * (2 * S) :=
        card_paperShell_le F q S count (by linarith)
      have hmid : ((paperShell F q S).card : ℝ) * (((paperShell F q T).card : ℝ) * E)
          ≤ (2 * A * S) * E := by
        have h1 : ((paperShell F q T).card : ℝ) * E ≤ 1 * E :=
          mul_le_mul_of_nonneg_right hcardT hE0
        have h2 : ((paperShell F q S).card : ℝ) ≤ 2 * A * S := by nlinarith [hcardS]
        calc ((paperShell F q S).card : ℝ) * (((paperShell F q T).card : ℝ) * E)
            ≤ ((paperShell F q S).card : ℝ) * (1 * E) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          _ = ((paperShell F q S).card : ℝ) * E := by ring
          _ ≤ (2 * A * S) * E := mul_le_mul_of_nonneg_right h2 hE0
      have htarget : (2 * A * S) * E ≤
          (C + 2 * A + 1) * (max 1 S * max 1 T) ^ ε * (max 1 S + max 1 T) * E := by
        rw [max_eq_right hS1, max_eq_left (le_of_lt hT1), mul_one]
        exact two_A_scale_le hA hC hε hS1 hE0
      calc (∑ v ∈ paperShell F q S,
            ‖β v * (∑ u ∈ paperShell F q T, μ u * α u * (Q.χ u) v)‖ ^ 2)
          ≤ ((paperShell F q S).card : ℝ) * (((paperShell F q T).card : ℝ) * E) := hcrude
        _ ≤ (2 * A * S) * E := hmid
        _ ≤ (C + 2 * A + 1) * (max 1 S * max 1 T) ^ ε * (max 1 S + max 1 T) * E := htarget
  · rcases le_or_gt 1 T with hT1 | hT1
    ·
      have hcrude := masked_sum_le_card_mul Q hcq S T μ α β hα hβ
      have hcardS : ((paperShell F q S).card : ℝ) ≤ 1 := by
        exact_mod_cast card_paperShell_le_one F q S hS1
      have hcardT : ((paperShell F q T).card : ℝ) ≤ A * (2 * T) :=
        card_paperShell_le F q T count (by linarith)
      have hmid : ((paperShell F q S).card : ℝ) * (((paperShell F q T).card : ℝ) * E)
          ≤ (2 * A * T) * E := by
        have h1 : ((paperShell F q S).card : ℝ) ≤ 1 := hcardS
        have h2 : ((paperShell F q T).card : ℝ) ≤ 2 * A * T := by nlinarith [hcardT]
        have hnn : 0 ≤ ((paperShell F q T).card : ℝ) * E := by positivity
        calc ((paperShell F q S).card : ℝ) * (((paperShell F q T).card : ℝ) * E)
            ≤ 1 * (((paperShell F q T).card : ℝ) * E) := mul_le_mul_of_nonneg_right h1 hnn
          _ = ((paperShell F q T).card : ℝ) * E := by ring
          _ ≤ (2 * A * T) * E := mul_le_mul_of_nonneg_right h2 hE0
      have htarget : (2 * A * T) * E ≤
          (C + 2 * A + 1) * (max 1 S * max 1 T) ^ ε * (max 1 S + max 1 T) * E := by
        rw [max_eq_left (le_of_lt hS1), max_eq_right hT1, one_mul, show (1 : ℝ) + T = T + 1 by ring]
        exact two_A_scale_le hA hC hε hT1 hE0
      calc (∑ v ∈ paperShell F q S,
            ‖β v * (∑ u ∈ paperShell F q T, μ u * α u * (Q.χ u) v)‖ ^ 2)
          ≤ ((paperShell F q S).card : ℝ) * (((paperShell F q T).card : ℝ) * E) := hcrude
        _ ≤ (2 * A * T) * E := hmid
        _ ≤ (C + 2 * A + 1) * (max 1 S * max 1 T) ^ ε * (max 1 S + max 1 T) * E := htarget
    ·
      have hcrude := masked_sum_le_card_mul Q hcq S T μ α β hα hβ
      have hcardS : ((paperShell F q S).card : ℝ) ≤ 1 := by
        exact_mod_cast card_paperShell_le_one F q S hS1
      have hcardT : ((paperShell F q T).card : ℝ) ≤ 1 := by
        exact_mod_cast card_paperShell_le_one F q T hT1
      have hmid : ((paperShell F q S).card : ℝ) * (((paperShell F q T).card : ℝ) * E) ≤ E := by
        have h1 : ((paperShell F q S).card : ℝ) ≤ 1 := hcardS
        have h2 : ((paperShell F q T).card : ℝ) * E ≤ 1 * E :=
          mul_le_mul_of_nonneg_right hcardT hE0
        have hnn : 0 ≤ ((paperShell F q T).card : ℝ) * E := by positivity
        calc ((paperShell F q S).card : ℝ) * (((paperShell F q T).card : ℝ) * E)
            ≤ 1 * (1 * E) := mul_le_mul h1 h2 hnn zero_le_one
          _ = E := by ring
      have htarget : E ≤
          (C + 2 * A + 1) * (max 1 S * max 1 T) ^ ε * (max 1 S + max 1 T) * E := by
        rw [max_eq_left (le_of_lt hS1), max_eq_left (le_of_lt hT1)]
        have hr : (1 : ℝ) ≤ ((1 : ℝ) * 1) ^ ε := by
          rw [mul_one]; exact Real.one_le_rpow le_rfl hε
        have hK0 : 0 ≤ C + 2 * A + 1 := by linarith
        have h1 : (1 : ℝ) ≤ C + 2 * A + 1 := by linarith
        have h2 : (1 : ℝ) ≤ (1 + 1 : ℝ) := by norm_num
        have hmain : (1 : ℝ) ≤ (C + 2 * A + 1) * ((1 : ℝ) * 1) ^ ε * (1 + 1) := by
          have hinner : (1 : ℝ) * 1 ≤ (C + 2 * A + 1) * ((1 : ℝ) * 1) ^ ε :=
            mul_le_mul h1 hr zero_le_one hK0
          have houter : ((1 : ℝ) * 1) * 1 ≤
              ((C + 2 * A + 1) * ((1 : ℝ) * 1) ^ ε) * (1 + 1) :=
            mul_le_mul hinner h2 (by norm_num) (by positivity)
          calc (1 : ℝ) = (1 * 1) * 1 := by ring
            _ ≤ ((C + 2 * A + 1) * ((1 : ℝ) * 1) ^ ε) * (1 + 1) := houter
            _ = (C + 2 * A + 1) * ((1 : ℝ) * 1) ^ ε * (1 + 1) := by ring
        calc E = 1 * E := by ring
          _ ≤ (C + 2 * A + 1) * ((1 : ℝ) * 1) ^ ε * (1 + 1) * E :=
              mul_le_mul_of_nonneg_right hmain hE0
      calc (∑ v ∈ paperShell F q S,
            ‖β v * (∑ u ∈ paperShell F q T, μ u * α u * (Q.χ u) v)‖ ^ 2)
          ≤ ((paperShell F q S).card : ℝ) * (((paperShell F q T).card : ℝ) * E) := hcrude
        _ ≤ E := hmid
        _ ≤ (C + 2 * A + 1) * (max 1 S * max 1 T) ^ ε * (max 1 S + max 1 T) * E := htarget

theorem peeling_masked_small_shells_rescaled
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) (hcq : c ∣ q)
    (ε C A : ℝ) (hε : 0 ≤ ε) (hC : 0 ≤ C) (hA : 1 ≤ A)
    (count : ∀ X : ℝ, 1 ≤ X →
      ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F X).card : ℝ) ≤ A * X)
    (core : ∀ S T : ℝ, 1 ≤ S → 1 ≤ T → ∀ μ : Ideal (𝓞 F) → ℂ,
      (∑ v ∈ paperShell F q S, ‖∑ u ∈ paperShell F q T, μ u * (Q.χ u) v‖ ^ 2) ≤
        C * (S * T) ^ ε * (S + T) * ∑ u ∈ paperShell F q T, ‖μ u‖ ^ 2)
    (M N R T0 : ℝ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hR : 1 ≤ R) (hT0 : 1 ≤ T0)
    (μ α β : Ideal (𝓞 F) → ℂ)
    (hα : ∀ u ∈ paperShell F q (N / T0), ‖α u‖ ≤ 1)
    (hβ : ∀ v ∈ paperShell F q (M / R), ‖β v‖ ≤ 1) :
    (∑ v ∈ paperShell F q (M / R),
      ‖β v * (∑ u ∈ paperShell F q (N / T0), μ u * α u * (Q.χ u) v)‖ ^ 2) ≤
      (C + 2 * A + 1) * (M * N) ^ ε * (M + N) *
        ∑ u ∈ paperShell F q (N / T0), ‖μ u‖ ^ 2 := by
  have hRpos : (0 : ℝ) < R := by linarith
  have hT0pos : (0 : ℝ) < T0 := by linarith
  have hMpos : 0 < M / R := div_pos (by linarith) hRpos
  have hNpos : 0 < N / T0 := div_pos (by linarith) hT0pos
  have hmain := peeling_masked_small_shells F c Q q hq hcq ε C A hε hC hA count core
      (M / R) (N / T0) hMpos hNpos μ α β hα hβ
  have hSle : max 1 (M / R) ≤ M := by
    apply max_le (by linarith)
    rw [div_le_iff₀ hRpos]
    nlinarith
  have hTle : max 1 (N / T0) ≤ N := by
    apply max_le (by linarith)
    rw [div_le_iff₀ hT0pos]
    nlinarith
  have hS0 : 0 ≤ max 1 (M / R) := le_trans zero_le_one (le_max_left _ _)
  have hT0' : 0 ≤ max 1 (N / T0) := le_trans zero_le_one (le_max_left _ _)
  have hK : 0 ≤ C + 2 * A + 1 := by linarith
  have hE : 0 ≤ ∑ u ∈ paperShell F q (N / T0), ‖μ u‖ ^ 2 :=
    Finset.sum_nonneg (fun u _ => sq_nonneg _)
  have hprod : max 1 (M / R) * max 1 (N / T0) ≤ M * N :=
    mul_le_mul hSle hTle hT0' (by linarith)
  have hrpow : (max 1 (M / R) * max 1 (N / T0)) ^ ε ≤ (M * N) ^ ε :=
    Real.rpow_le_rpow (mul_nonneg hS0 hT0') hprod hε
  have hsum : max 1 (M / R) + max 1 (N / T0) ≤ M + N := by linarith
  calc (∑ v ∈ paperShell F q (M / R),
        ‖β v * (∑ u ∈ paperShell F q (N / T0), μ u * α u * (Q.χ u) v)‖ ^ 2)
      ≤ (C + 2 * A + 1) * (max 1 (M / R) * max 1 (N / T0)) ^ ε *
          (max 1 (M / R) + max 1 (N / T0)) * ∑ u ∈ paperShell F q (N / T0), ‖μ u‖ ^ 2 := hmain
    _ ≤ (C + 2 * A + 1) * (M * N) ^ ε * (M + N) *
          ∑ u ∈ paperShell F q (N / T0), ‖μ u‖ ^ 2 := by
        gcongr

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Exponents.FiniteScaleDescent
section






namespace DedekindZetaZeroFree.LargeSieve.Vendor

theorem finiteDescent (b : ℝ → ℝ) (N : ℝ) (r : ℕ) (L A R C0 : ℝ)
    (hN : 1 ≤ N) (hr : 1 ≤ r) (hL : 1 ≤ L) (hA : 1 ≤ A)
    (hR : 0 ≤ R) (hC0 : 0 ≤ C0)
    (hnonneg : ∀ n : ℝ, 1 ≤ n → n ≤ N → 0 ≤ b n)
    (hsmall : ∀ n : ℝ, 1 ≤ n → n ≤ Real.rpow N (1 / (r : ℝ)) →
      b n ≤ C0 * R * Real.rpow N (1 / (r : ℝ)))
    (hstep : ∀ n : ℝ, Real.rpow N (1 / (r : ℝ)) < n → n ≤ N →
      ∃ n' : ℝ, 1 ≤ n' ∧ n' ≤ n / Real.rpow N (1 / (r : ℝ)) ∧
        b n ≤ L * b n' + L * A * Real.rpow (Real.rpow N (1 / (r : ℝ))) 5 * R) :
    b N ≤ L ^ r * (C0 + (r : ℝ) * A) *
      Real.rpow (Real.rpow N (1 / (r : ℝ))) 5 * R := by
  let H : ℝ := Real.rpow N (1 / (r : ℝ))
  let D : ℝ := Real.rpow H 5 * R
  have hN0 : 0 ≤ N := le_trans (by norm_num) hN
  have hr0 : r ≠ 0 := by omega
  have hH : 1 ≤ H := Real.one_le_rpow hN (by positivity)
  have hH0 : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hHr : H ^ r = N := by
    simpa [H, one_div] using Real.rpow_inv_natCast_pow hN0 hr0
  have hH5 : H ≤ Real.rpow H 5 := by
    change H ≤ H ^ (5 : ℝ)
    rw [Real.rpow_ofNat]
    exact le_self_pow₀ hH (by norm_num)
  have hD : 0 ≤ D := mul_nonneg (Real.rpow_nonneg (le_of_lt hH0) _) hR
  have hL0 : 0 ≤ L := le_trans (by norm_num) hL
  have hA0 : 0 ≤ A := le_trans (by norm_num) hA
  have hbase : ∀ n : ℝ, 1 ≤ n → n ≤ H → b n ≤ C0 * D := by
    intro n hn hnH
    exact (hsmall n hn hnH).trans (by
      change C0 * R * H ≤ C0 * (Real.rpow H 5 * R)
      calc
        C0 * R * H ≤ C0 * R * Real.rpow H 5 :=
          mul_le_mul_of_nonneg_left hH5 (mul_nonneg hC0 hR)
        _ = C0 * (Real.rpow H 5 * R) := by ring)
  have hbound : ∀ k : ℕ, ∀ n : ℝ, 1 ≤ n → n ≤ N → n ≤ H ^ k →
      b n ≤ L ^ k * (C0 + (k : ℝ) * A) * D := by
    intro k
    induction k with
    | zero =>
        intro n hn hnN hnk
        simpa using hbase n hn (le_trans (by simpa using hnk) hH)
    | succ k ih =>
        intro n hn hnN hnk
        have hcoef : 0 ≤ C0 + (k : ℝ) * A := by positivity
        have hcoef' : C0 ≤ C0 + ((k + 1 : ℕ) : ℝ) * A :=
          le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hA0)
        have hpow : 1 ≤ L ^ (k + 1) := one_le_pow₀ hL
        by_cases hnH : n ≤ H
        · apply (hbase n hn hnH).trans
          apply mul_le_mul_of_nonneg_right _ hD
          exact hcoef'.trans (le_mul_of_one_le_left (le_trans hC0 hcoef') hpow)
        · obtain ⟨n', hn', hn'div, hrec⟩ := hstep n (lt_of_not_ge hnH) hnN
          have hn'N : n' ≤ N := by
            have : n / H ≤ n := div_le_self (by linarith) hH
            exact hn'div.trans (this.trans hnN)
          have hn'pow : n' ≤ H ^ k := by
            apply hn'div.trans
            apply (div_le_iff₀ hH0).2
            simpa [pow_succ, mul_comm] using hnk
          have hib := ih n' hn' hn'N hn'pow
          have hrec' : b n ≤ L * b n' + L * A * D := by
            simpa [H, D, mul_assoc] using hrec
          have hLP : L ≤ L ^ (k + 1) := by
            rw [pow_succ]
            nlinarith [one_le_pow₀ hL (n := k)]
          have hbonus : L * A * D ≤ L ^ (k + 1) * A * D :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLP hA0) hD
          calc
            b n ≤ L * (L ^ k * (C0 + (k : ℝ) * A) * D) + L * A * D :=
              hrec'.trans (add_le_add (mul_le_mul_of_nonneg_left hib hL0) le_rfl)
            _ ≤ L * (L ^ k * (C0 + (k : ℝ) * A) * D) + L ^ (k + 1) * A * D :=
              add_le_add le_rfl hbonus
            _ = L ^ (k + 1) * (C0 + ((k + 1 : ℕ) : ℝ) * A) * D := by
              rw [pow_succ, Nat.cast_add, Nat.cast_one]
              ring
  simpa [D, H, mul_assoc] using hbound r N hN le_rfl hHr.ge

end DedekindZetaZeroFree.LargeSieve.Vendor

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Exponents.RecursionParameterEstimates
section






namespace DedekindZetaZeroFree.LargeSieve

private lemma rpow_exp_congr {a x y : ℝ} (h : x = y) : Real.rpow a x = Real.rpow a y := by
  rw [h]

private lemma rpow_mul' {x : ℝ} (hx : 0 ≤ x) (y z : ℝ) :
    Real.rpow (Real.rpow x y) z = Real.rpow x (y * z) :=
  (Real.rpow_mul hx y z).symm

private lemma mul_rpow' {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.rpow (x * y) z = Real.rpow x z * Real.rpow y z :=
  Real.mul_rpow hx hy

private lemma div_rpow' {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.rpow (x / y) z = Real.rpow x z / Real.rpow y z :=
  Real.div_rpow hx hy z

private lemma rpow_add' {x : ℝ} (hx : 0 < x) (y z : ℝ) :
    Real.rpow x y * Real.rpow x z = Real.rpow x (y + z) :=
  (Real.rpow_add hx y z).symm

private lemma rpow_le_rpow' {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hz : 0 ≤ z) :
    Real.rpow x z ≤ Real.rpow y z := Real.rpow_le_rpow hx hxy hz

private lemma rpow_le_rpow_exp' {x y z : ℝ} (hx : 1 ≤ x) (h : y ≤ z) :
    Real.rpow x y ≤ Real.rpow x z := Real.rpow_le_rpow_of_exponent_le hx h

private lemma one_le_rpow' {x z : ℝ} (hx : 1 ≤ x) (hz : 0 ≤ z) :
    1 ≤ Real.rpow x z := Real.one_le_rpow hx hz

private lemma rpow_pos' {x : ℝ} (hx : 0 < x) (y : ℝ) : 0 < Real.rpow x y :=
  Real.rpow_pos_of_pos hx y

private lemma rpow_nonneg' {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : 0 ≤ Real.rpow x y :=
  Real.rpow_nonneg hx y

private lemma rpow_neg' {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    Real.rpow x (-y) = (Real.rpow x y)⁻¹ := Real.rpow_neg hx y

private lemma rpow_natCast' (x : ℝ) (n : ℕ) : Real.rpow x n = x ^ n :=
  Real.rpow_natCast x n

private lemma rpow_zero' (x : ℝ) : Real.rpow x 0 = 1 := Real.rpow_zero x

private lemma sqrt_eq_rpow' (x : ℝ) : Real.sqrt x = Real.rpow x (1 / 2) :=
  Real.sqrt_eq_rpow x

private lemma nat_le_of_one_le {r : ℕ} (hr : 1 ≤ r) : (0 : ℝ) < (r : ℝ) := by
  exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)

private lemma rpow_H5_le {M N η : ℝ} {r : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hη : 0 < η)
    (hr : 1 ≤ r) (hrη : 20 / η ≤ (r : ℝ)) :
    Real.rpow (Real.rpow N (1 / (r : ℝ))) 5 ≤ Real.rpow (M * N) (η / 4) := by
  have hr0 : (0 : ℝ) < (r : ℝ) := nat_le_of_one_le hr
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hη4 : 0 ≤ η / 4 := by positivity
  have h20 : 20 ≤ (r : ℝ) * η := by
    rw [div_le_iff₀ hη] at hrη
    linarith
  have h5 : 5 / (r : ℝ) ≤ η / 4 := by
    rw [div_le_iff₀ hr0]
    nlinarith
  have hHN : Real.rpow (Real.rpow N (1 / (r : ℝ))) 5 = Real.rpow N (5 / (r : ℝ)) := by
    rw [rpow_mul' (le_of_lt hN0)]
    rw [rpow_exp_congr (show (1 / (r : ℝ)) * 5 = 5 / (r : ℝ) by ring)]
  rw [hHN]
  calc Real.rpow N (5 / (r : ℝ))
      ≤ Real.rpow N (η / 4) := rpow_le_rpow_exp' hN h5
    _ ≤ Real.rpow (M * N) (η / 4) := by
        rw [mul_rpow' (le_of_lt hM0) (le_of_lt hN0)]
        have h1 : (1 : ℝ) ≤ Real.rpow M (η / 4) := one_le_rpow' hM hη4
        have h2 : 0 ≤ Real.rpow N (η / 4) := rpow_nonneg' (le_of_lt hN0) _
        calc Real.rpow N (η / 4) = 1 * Real.rpow N (η / 4) := (one_mul _).symm
          _ ≤ Real.rpow M (η / 4) * Real.rpow N (η / 4) :=
              mul_le_mul_of_nonneg_right h1 h2

theorem recursion_parameter_basic (α M N η : ℝ) (r : ℕ)
    (hα : 1 ≤ α) (hM : 1 ≤ M) (hN : 1 ≤ N) (hη : 0 < η)
    (hr : 1 ≤ r) (hrη : 20 / η ≤ (r : ℝ)) :
    let T := M * N
    let δ := η / (8 * (r : ℝ) * (α + 1))
    let H := Real.rpow N (1 / (r : ℝ))
    0 < δ ∧
    1 ≤ H ∧
    Real.rpow (H) 5 ≤ Real.rpow (T) (η / 4) := by
  dsimp only []
  refine ⟨?_, ?_, ?_⟩
  · rw [div_pos_iff]
    left
    exact ⟨hη, by positivity⟩
  · exact one_le_rpow' hN (by positivity)
  · exact rpow_H5_le hM hN hη hr hrη

private lemma far_aux (α M N η T δ K R : ℝ) (r : ℕ)
    (hα : 1 ≤ α) (hM : 1 ≤ M) (hN : 1 ≤ N) (hη : 0 < η)
    (hr : 1 ≤ r) (hrη : 20 / η ≤ (r : ℝ))
    (hT : T = M * N) (hδ : δ = η / (8 * (r : ℝ) * (α + 1)))
    (hK : K = N ^ 2 / M * Real.rpow T δ)
    (hR : R = M + N + Real.rpow N (2 * α - 1) * Real.rpow M (1 - α))
    (hfar : 2 * N * Real.rpow T δ ≤ M) :
    0 < K ∧ K < M / 2 ∧
    (∀ n : ℝ, 1 ≤ n → n ≤ N →
      n ^ 2 / M * Real.rpow (M * n) δ ≤ K ∧
      K ≤ M * Real.rpow (M * n) (-δ) ∧
      M + n + Real.sqrt M * Real.rpow K (α - 1 / 2) + Real.sqrt (M / K) * n ≤
        2 * Real.rpow T (δ * (α + 1)) * R) := by
  have hr0 : (0 : ℝ) < (r : ℝ) := nat_le_of_one_le hr
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hT0 : 0 < T := by rw [hT]; nlinarith
  have hT1 : 1 ≤ T := by rw [hT]; nlinarith
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδnn : 0 ≤ δ := le_of_lt hδ0
  have hTδ0 : 0 < Real.rpow T δ := rpow_pos' hT0 δ
  have hTδ1 : 1 ≤ Real.rpow T δ := one_le_rpow' hT1 hδnn
  have h2N : 2 * N ≤ M := by nlinarith [hfar, hTδ1]
  have hKpos : 0 < K := by rw [hK]; positivity
  refine ⟨hKpos, ?_, ?_⟩
  · have hKle : K ≤ N / 2 := by
      rw [hK, div_mul_eq_mul_div, div_le_div_iff₀ hM0 (by norm_num)]
      nlinarith [hfar, hN0]
    linarith
  · intro n hn1 hnN
    have hn0 : 0 ≤ n := by linarith
    have hn2 : n ^ 2 ≤ N ^ 2 := by nlinarith
    have hMnle : Real.rpow (M * n) δ ≤ Real.rpow T δ := by
      rw [hT]
      exact rpow_le_rpow' (by positivity) (by nlinarith) hδnn
    refine ⟨?_, ?_, ?_⟩
    · have h1 : n ^ 2 / M ≤ N ^ 2 / M := by
        rw [div_le_div_iff₀ hM0 hM0]
        nlinarith
      calc n ^ 2 / M * Real.rpow (M * n) δ ≤ N ^ 2 / M * Real.rpow T δ :=
            mul_le_mul h1 hMnle (rpow_nonneg' (by positivity) δ) (by positivity)
        _ = K := hK.symm
    · have hMnpos : 0 < Real.rpow (M * n) δ := rpow_pos' (by positivity) δ
      have hMnpow : Real.rpow (M * n) (-δ) = (Real.rpow (M * n) δ)⁻¹ :=
        rpow_neg' (by positivity) δ
      have hpow2 : (2 * N * Real.rpow T δ) ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (by positivity) hfar 2
      have hTsq : Real.rpow T (2 * δ) = (Real.rpow T δ) ^ 2 := by
        rw [show (2 : ℝ) * δ = δ * 2 by ring, ← rpow_mul' (le_of_lt hT0)]
        exact rpow_natCast' (Real.rpow T δ) 2
      have hkey : N ^ 2 * Real.rpow T (2 * δ) ≤ M ^ 2 := by
        rw [hTsq]
        nlinarith [hpow2]
      have hstep1 : N ^ 2 * Real.rpow T δ / M ≤ M / Real.rpow T δ := by
        rw [div_le_div_iff₀ hM0 hTδ0]
        have hadd : Real.rpow T δ * Real.rpow T δ = Real.rpow T (2 * δ) := by
          rw [rpow_add' hT0]
          rw [rpow_exp_congr (show δ + δ = 2 * δ by ring)]
        nlinarith [hkey, hadd]
      have hstep2 : M / Real.rpow T δ ≤ M * Real.rpow (M * n) (-δ) := by
        rw [hMnpow, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ hTδ0 hMnpos).mpr hMnle) (by linarith)
      calc K = N ^ 2 / M * Real.rpow T δ := hK
        _ = N ^ 2 * Real.rpow T δ / M := by ring
        _ ≤ M * Real.rpow (M * n) (-δ) := le_trans hstep1 hstep2
    · have hαhalf : 0 ≤ δ * (α - 1 / 2) := by
        apply mul_nonneg hδnn; linarith
      have hTe : 1 ≤ Real.rpow T (δ * (α - 1 / 2)) := one_le_rpow' hT1 hαhalf
      have hTenn : 0 ≤ Real.rpow T (δ * (α - 1 / 2)) := le_trans zero_le_one hTe
      have ht1 : M + n ≤ Real.rpow T (δ * (α - 1 / 2)) * (M + N) := by
        calc M + n ≤ M + N := by linarith
          _ = 1 * (M + N) := by ring
          _ ≤ Real.rpow T (δ * (α - 1 / 2)) * (M + N) :=
              mul_le_mul_of_nonneg_right hTe (by linarith)
      have hKpow : Real.rpow K (α - 1 / 2) =
          Real.rpow N (2 * α - 1) * Real.rpow M (1 / 2 - α) *
            Real.rpow T (δ * (α - 1 / 2)) := by
        rw [hK]
        rw [mul_rpow' (by positivity) (rpow_nonneg' (le_of_lt hT0) δ)]
        rw [div_rpow' (by positivity) (le_of_lt hM0)]
        rw [rpow_mul' (le_of_lt hT0) δ (α - 1 / 2)]
        rw [div_eq_mul_inv]
        rw [← rpow_neg' (le_of_lt hM0) (α - 1 / 2)]
        rw [rpow_exp_congr (show -(α - 1 / 2) = 1 / 2 - α by ring)]
        rw [← rpow_natCast' N 2]
        rw [rpow_mul' (le_of_lt hN0) ((2 : ℕ) : ℝ) (α - 1 / 2)]
        rw [rpow_exp_congr (show ((2 : ℕ) : ℝ) * (α - 1 / 2) = 2 * α - 1 by ring)]
        try ring
      have ht2 : Real.sqrt M * Real.rpow K (α - 1 / 2) =
          Real.rpow T (δ * (α - 1 / 2)) *
            (Real.rpow N (2 * α - 1) * Real.rpow M (1 - α)) := by
        rw [sqrt_eq_rpow', hKpow]
        rw [show Real.rpow M (1 / 2) *
              (Real.rpow N (2 * α - 1) * Real.rpow M (1 / 2 - α) *
                Real.rpow T (δ * (α - 1 / 2))) =
            Real.rpow N (2 * α - 1) *
              (Real.rpow M (1 / 2) * Real.rpow M (1 / 2 - α)) *
              Real.rpow T (δ * (α - 1 / 2)) by ring]
        rw [rpow_add' hM0 (1 / 2) (1 / 2 - α)]
        rw [rpow_exp_congr (show (1 : ℝ) / 2 + (1 / 2 - α) = 1 - α by ring)]
        try ring
      have ht3 : Real.sqrt (M / K) * n ≤ Real.rpow T (δ * (α - 1 / 2)) * M := by
        have hMn : 0 ≤ Real.sqrt (M / K) * n := by positivity
        have hsq : (Real.sqrt (M / K) * n) ^ 2 ≤ M ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          rw [div_mul_eq_mul_div, div_le_iff₀ hKpos]
          rw [show M ^ 2 * K = M * N ^ 2 * Real.rpow T δ by
            rw [hK]
            rw [show M ^ 2 * (N ^ 2 / M * Real.rpow T δ) =
                M ^ 2 * (N ^ 2 / M) * Real.rpow T δ by ring]
            rw [show M ^ 2 * (N ^ 2 / M) = M * N ^ 2 by field_simp]
            try ring]
          have hMN2 : 0 ≤ M * N ^ 2 := by positivity
          have h1 : M * n ^ 2 ≤ M * N ^ 2 := mul_le_mul_of_nonneg_left hn2 (le_of_lt hM0)
          have h2 : M * N ^ 2 ≤ M * N ^ 2 * Real.rpow T δ :=
            le_mul_of_one_le_right hMN2 hTδ1
          linarith
        have hKM : Real.sqrt (M / K) * n ≤ M :=
          (pow_le_pow_iff_left₀ hMn (by linarith) (by norm_num : (2 : ℕ) ≠ 0)).mp hsq
        calc Real.sqrt (M / K) * n ≤ M := hKM
          _ = 1 * M := (one_mul M).symm
          _ ≤ Real.rpow T (δ * (α - 1 / 2)) * M :=
              mul_le_mul_of_nonneg_right hTe (by linarith)
      have hsum : M + n + Real.sqrt M * Real.rpow K (α - 1 / 2) + Real.sqrt (M / K) * n ≤
          Real.rpow T (δ * (α - 1 / 2)) *
            (2 * M + N + Real.rpow N (2 * α - 1) * Real.rpow M (1 - α)) := by
        have h4 : Real.rpow T (δ * (α - 1 / 2)) * (M + N) +
              Real.rpow T (δ * (α - 1 / 2)) *
                (Real.rpow N (2 * α - 1) * Real.rpow M (1 - α)) +
              Real.rpow T (δ * (α - 1 / 2)) * M =
            Real.rpow T (δ * (α - 1 / 2)) *
              (2 * M + N + Real.rpow N (2 * α - 1) * Real.rpow M (1 - α)) := by ring
        linarith [ht1, ht2.le, ht3, h4]
      have hX : 0 ≤ Real.rpow N (2 * α - 1) * Real.rpow M (1 - α) :=
        mul_nonneg (rpow_nonneg' (le_of_lt hN0) _) (rpow_nonneg' (le_of_lt hM0) _)
      have h2R : 2 * M + N + Real.rpow N (2 * α - 1) * Real.rpow M (1 - α) ≤ 2 * R := by
        rw [hR]
        linarith
      have hRnn : 0 ≤ R := by
        rw [hR]
        linarith
      calc M + n + Real.sqrt M * Real.rpow K (α - 1 / 2) + Real.sqrt (M / K) * n
          ≤ Real.rpow T (δ * (α - 1 / 2)) *
              (2 * M + N + Real.rpow N (2 * α - 1) * Real.rpow M (1 - α)) := hsum
        _ ≤ Real.rpow T (δ * (α - 1 / 2)) * (2 * R) :=
              mul_le_mul_of_nonneg_left h2R hTenn
        _ = 2 * Real.rpow T (δ * (α - 1 / 2)) * R := by ring
        _ ≤ 2 * Real.rpow T (δ * (α + 1)) * R := by
            have hle : Real.rpow T (δ * (α - 1 / 2)) ≤ Real.rpow T (δ * (α + 1)) :=
              rpow_le_rpow_exp' hT1 (by nlinarith [hδnn])
            calc 2 * Real.rpow T (δ * (α - 1 / 2)) * R
                ≤ 2 * Real.rpow T (δ * (α + 1)) * R := by
                  apply mul_le_mul_of_nonneg_right _ hRnn
                  exact mul_le_mul_of_nonneg_left hle (by norm_num)

theorem recursion_parameter_far (α M N η : ℝ) (r : ℕ)
    (hα : 1 ≤ α) (hM : 1 ≤ M) (hN : 1 ≤ N) (hη : 0 < η)
    (hr : 1 ≤ r) (hrη : 20 / η ≤ (r : ℝ))
    (hfar : 2 * N * Real.rpow (M * N) (η / (8 * (r : ℝ) * (α + 1))) ≤ M) :
    let T := M * N
    let δ := η / (8 * (r : ℝ) * (α + 1))
    let K := N ^ 2 / M * Real.rpow T δ
    let R := M + N + Real.rpow N (2 * α - 1) * Real.rpow M (1 - α)
    0 < K ∧ K < M / 2 ∧
    (∀ n : ℝ, 1 ≤ n → n ≤ N →
      n ^ 2 / M * Real.rpow (M * n) (δ) ≤
        K ∧
      K ≤
        M * Real.rpow (M * n) (-δ) ∧
      M + n + Real.sqrt M * Real.rpow (K) (α - 1 / 2) +
          Real.sqrt (M / K) * n ≤
        2 * Real.rpow (T)
          (δ * (α + 1)) * R) := by
  dsimp only []
  exact far_aux α M N η (M * N) (η / (8 * (r : ℝ) * (α + 1)))
    (N ^ 2 / M * Real.rpow (M * N) (η / (8 * (r : ℝ) * (α + 1))))
    (M + N + Real.rpow N (2 * α - 1) * Real.rpow M (1 - α))
    r hα hM hN hη hr hrη rfl rfl rfl rfl hfar

private lemma near_aux (α M N η δ : ℝ) (r : ℕ)
    (hα : 1 ≤ α) (hM : 1 ≤ M) (hN : 1 ≤ N) (hη : 0 < η)
    (hr : 1 ≤ r) (hrη : 20 / η ≤ (r : ℝ))
    (hδ : δ = η / (8 * (r : ℝ) * (α + 1)))
    (hnear : M ≤ 2 * N * Real.rpow (M * N) δ) :
    Real.rpow N α ≤ Real.rpow 2 (α - 1) * Real.rpow (M * N) (δ * (α - 1)) *
      Real.rpow N (2 * α - 1) * Real.rpow M (1 - α) ∧
    Real.rpow (M * N) (η / 4 + δ * (α - 1)) ≤ Real.rpow (M * N) η := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hT1 : 1 ≤ M * N := by nlinarith
  have hT0 : 0 < M * N := by nlinarith
  have hα1 : 0 < α + 1 := by linarith
  have hδnn : 0 ≤ δ := by rw [hδ]; positivity
  have hN2 : 0 < Real.rpow N (2 * α - 1) := rpow_pos' hN0 _
  have hM1 : 0 < Real.rpow M (1 - α) := rpow_pos' hM0 _
  refine ⟨?_, ?_⟩
  · have hMN : M / N ≤ 2 * Real.rpow (M * N) δ := by
      rw [div_le_iff₀ hN0]
      nlinarith [hnear]
    have hcore : Real.rpow (M / N) (α - 1) ≤ Real.rpow (2 * Real.rpow (M * N) δ) (α - 1) :=
      rpow_le_rpow' (by positivity) hMN (by linarith)
    have h1 : Real.rpow (M / N) (α - 1) = Real.rpow N (1 - α) * Real.rpow M (α - 1) := by
      rw [div_rpow' (le_of_lt hM0) (le_of_lt hN0), div_eq_mul_inv,
        ← rpow_neg' (le_of_lt hN0) (α - 1)]
      rw [rpow_exp_congr (show -(α - 1) = 1 - α by ring)]
      ring
    have h2 : Real.rpow (2 * Real.rpow (M * N) δ) (α - 1) =
        Real.rpow 2 (α - 1) * Real.rpow (M * N) (δ * (α - 1)) := by
      rw [mul_rpow' (by norm_num) (rpow_nonneg' (le_of_lt hT0) δ),
        rpow_mul' (le_of_lt hT0) δ (α - 1)]
    have hcore' : Real.rpow N (1 - α) * Real.rpow M (α - 1) ≤
        Real.rpow 2 (α - 1) * Real.rpow (M * N) (δ * (α - 1)) := by
      rw [← h1, ← h2]
      exact hcore
    have hNa : Real.rpow N (1 - α) * Real.rpow N (2 * α - 1) = Real.rpow N α := by
      rw [rpow_add' hN0]
      rw [rpow_exp_congr (show (1 - α) + (2 * α - 1) = α by ring)]
    have hMa : Real.rpow M (α - 1) * Real.rpow M (1 - α) = 1 := by
      rw [rpow_add' hM0]
      rw [rpow_exp_congr (show (α - 1) + (1 - α) = 0 by ring)]
      rw [rpow_zero']
    have hl : Real.rpow N (1 - α) * Real.rpow M (α - 1) * Real.rpow N (2 * α - 1) *
        Real.rpow M (1 - α) = Real.rpow N α := by
      rw [show Real.rpow N (1 - α) * Real.rpow M (α - 1) * Real.rpow N (2 * α - 1) *
            Real.rpow M (1 - α) =
          Real.rpow N (1 - α) * Real.rpow N (2 * α - 1) *
            (Real.rpow M (α - 1) * Real.rpow M (1 - α)) by ring]
      rw [hNa, hMa]
      ring
    calc Real.rpow N α
        = Real.rpow N (1 - α) * Real.rpow M (α - 1) * Real.rpow N (2 * α - 1) *
            Real.rpow M (1 - α) := hl.symm
      _ ≤ Real.rpow 2 (α - 1) * Real.rpow (M * N) (δ * (α - 1)) *
            Real.rpow N (2 * α - 1) * Real.rpow M (1 - α) := by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcore' (le_of_lt hN2)) (le_of_lt hM1)
          simpa only [mul_assoc] using this
  · have hδa : δ * (α - 1) ≤ η / 8 := by
      rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hrr : α - 1 ≤ (r : ℝ) * (α + 1) := by
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (r : ℝ) - 1)
          (by linarith : (0 : ℝ) ≤ α), hr1]
      nlinarith [hrr, hη]
    exact rpow_le_rpow_exp' hT1 (by linarith)

theorem recursion_parameter_near (α M N η : ℝ) (r : ℕ)
    (hα : 1 ≤ α) (hM : 1 ≤ M) (hN : 1 ≤ N) (hη : 0 < η)
    (hr : 1 ≤ r) (hrη : 20 / η ≤ (r : ℝ))
    (hnear : M ≤ 2 * N * Real.rpow (M * N) (η / (8 * (r : ℝ) * (α + 1)))) :
    let T := M * N
    let δ := η / (8 * (r : ℝ) * (α + 1))
    Real.rpow N α ≤ Real.rpow 2 (α - 1) *
      Real.rpow (T) (δ * (α - 1)) *
        Real.rpow N (2 * α - 1) * Real.rpow M (1 - α) ∧
    Real.rpow (T) (η / 4 + δ * (α - 1)) ≤
      Real.rpow (T) η := by
  dsimp only []
  exact near_aux α M N η (η / (8 * (r : ℝ) * (α + 1))) r
    hα hM hN hη hr hrη rfl hnear

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Exponents.NearRegionRecursiveBound
section







noncomputable section

open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.Sieve

theorem recursion_near_region (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (α : ℝ) (hα : 1 ≤ α) (hE : HasSieveExponent F c Q α)
    (η : ℝ) (hη : 0 < η) :
    let r : ℕ := max 1 ⌈20 / η⌉₊
    let δ : ℝ := η / (8 * (r : ℝ) * (α + 1))
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
        M ≤ 2 * N * Real.rpow (M * N) δ →
        B1 F c Q M N ≤ C * Real.rpow (M * N) η *
          (M + N + Real.rpow N (2 * α - 1) * Real.rpow M (1 - α)) := by
  dsimp only
  obtain ⟨C0, hC0, hC0b⟩ := hE (η / 4) (by linarith)
  refine ⟨C0 * Real.rpow 2 (α - 1), mul_nonneg hC0 (Real.rpow_nonneg (by norm_num) _), ?_⟩
  intro M N hM hN hnear
  have hM0 : 0 ≤ M := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hTpos : 0 < M * N := mul_pos (by linarith) (by linarith)
  have hr : 1 ≤ max 1 ⌈20 / η⌉₊ := le_max_left _ _
  have hrη : 20 / η ≤ ((max 1 ⌈20 / η⌉₊ : ℕ) : ℝ) := by
    refine le_trans (Nat.le_ceil (20 / η)) ?_
    exact_mod_cast le_max_right 1 ⌈20 / η⌉₊
  obtain ⟨h1, h2⟩ :=
    recursion_parameter_near α M N η (max 1 ⌈20 / η⌉₊) hα hM hN hη hr hrη hnear
  set d : ℝ := η / (8 * ((max 1 ⌈20 / η⌉₊ : ℕ) : ℝ) * (α + 1)) with hd
  set X : ℝ := Real.rpow N (2 * α - 1) * Real.rpow M (1 - α) with hX
  set cc : ℝ := Real.rpow 2 (α - 1) * Real.rpow (M * N) (d * (α - 1)) with hcc
  have hd0 : 0 < d := by
    rw [hd]
    apply div_pos hη
    have : (1 : ℝ) ≤ ((max 1 ⌈20 / η⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast le_max_left 1 ⌈20 / η⌉₊
    nlinarith [hα, this]
  have hXnn : 0 ≤ X := by
    rw [hX]; exact mul_nonneg (Real.rpow_nonneg hN0 _) (Real.rpow_nonneg hM0 _)
  have hcc1 : 1 ≤ cc := by
    rw [hcc]
    refine one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by linarith)) ?_
    exact Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hM hN)
      (mul_nonneg hd0.le (by linarith))
  have hcc0 : 0 ≤ cc := le_trans zero_le_one hcc1
  have hNle : Real.rpow N α ≤ cc * X := by
    rw [hX, ← mul_assoc]
    exact h1
  have key : M + Real.rpow N α ≤ cc * (M + N + X) := by
    have hMle : M ≤ cc * M := le_mul_of_one_le_left hM0 hcc1
    calc M + Real.rpow N α ≤ cc * M + cc * X := add_le_add hMle hNle
      _ = cc * (M + X) := by ring
      _ ≤ cc * (M + N + X) := by
            apply mul_le_mul_of_nonneg_left _ hcc0
            linarith [hN0, hXnn]
  have hsplit : Real.rpow (M * N) (η / 4 + d * (α - 1)) =
      Real.rpow (M * N) (η / 4) * Real.rpow (M * N) (d * (α - 1)) :=
    Real.rpow_add hTpos _ _
  have hstep1 : C0 * Real.rpow 2 (α - 1) * Real.rpow (M * N) (η / 4 + d * (α - 1)) *
        (M + N + X) ≤
      C0 * Real.rpow 2 (α - 1) * Real.rpow (M * N) η * (M + N + X) := by
    have hfac : 0 ≤ C0 * Real.rpow 2 (α - 1) * (M + N + X) :=
      mul_nonneg (mul_nonneg hC0 (Real.rpow_nonneg (by norm_num) _))
        (by linarith [hM0, hN0, hXnn])
    calc C0 * Real.rpow 2 (α - 1) * Real.rpow (M * N) (η / 4 + d * (α - 1)) *
            (M + N + X)
        = (C0 * Real.rpow 2 (α - 1) * (M + N + X)) *
            Real.rpow (M * N) (η / 4 + d * (α - 1)) := by ring
      _ ≤ (C0 * Real.rpow 2 (α - 1) * (M + N + X)) * Real.rpow (M * N) η :=
            mul_le_mul_of_nonneg_left h2 hfac
      _ = C0 * Real.rpow 2 (α - 1) * Real.rpow (M * N) η * (M + N + X) := by ring
  calc B1 F c Q M N
      ≤ C0 * Real.rpow (M * N) (η / 4) * (M + Real.rpow N α) := hC0b M N hM hN
    _ ≤ C0 * Real.rpow (M * N) (η / 4) * (cc * (M + N + X)) :=
          mul_le_mul_of_nonneg_left key (mul_nonneg hC0 (Real.rpow_nonneg hTpos.le _))
    _ = C0 * Real.rpow 2 (α - 1) * Real.rpow (M * N) (η / 4 + d * (α - 1)) *
          (M + N + X) := by
          rw [hcc, hsplit]; ring
    _ ≤ C0 * Real.rpow 2 (α - 1) * Real.rpow (M * N) η * (M + N + X) := hstep1

end DedekindZetaZeroFree.LargeSieve.Sieve

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.RationalPrimeDivisorIncidence
section






namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

private theorem prod_dvd_of_pairwise_coprime {ι : Type*} (t : Finset ι) (f : ι → ℕ) (n : ℕ)
    (hcop : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ t, f i ∣ n) : (∏ i ∈ t, f i) ∣ n := by
  classical
  revert hcop hdvd
  refine Finset.induction_on t ?_ ?_
  · intro _ _
    simp
  · intro a s ha ih hcop hdvd
    rw [Finset.prod_insert ha]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (hdvd a (Finset.mem_insert_self a s)) ?_
    · rw [Nat.coprime_prod_right_iff]
      intro i hi
      exact hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun h : a = i => ha (h.symm ▸ hi))
    · exact ih (fun i hi j hj hij =>
          hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
        (fun i hi => hdvd i (Finset.mem_insert_of_mem hi))

theorem exists_rationalBertrand_sequence (x : ℝ) (hx : 2 ≤ x)
    (L : ℕ) (hL : 1 ≤ L) :
    ∃ p : Fin L → ℕ, Function.Injective p ∧
      ∀ i : Fin L, (p i).Prime ∧
        (2 : ℝ) ^ (i : ℕ) * x < (p i : ℝ) ∧
        (p i : ℝ) ≤ (2 : ℝ) ^ ((i : ℕ) + 1) * x := by
  classical
  have hmain : ∀ i : Fin L, ∃ q : ℕ, q.Prime ∧
      (2 : ℝ) ^ (i : ℕ) * x < (q : ℝ) ∧
      (q : ℝ) ≤ (2 : ℝ) ^ ((i : ℕ) + 1) * x := by
    intro i
    have hge : (1 : ℝ) ≤ (2 : ℝ) ^ (i : ℕ) * x := by
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (i : ℕ) := one_le_pow₀ (by norm_num)
      have hx1 : (1 : ℝ) ≤ x := by linarith
      nlinarith
    have hfloor : ⌊(2 : ℝ) ^ (i : ℕ) * x⌋₊ ≠ 0 := by
      have : 1 ≤ ⌊(2 : ℝ) ^ (i : ℕ) * x⌋₊ :=
          Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (i : ℕ) * x by exact_mod_cast hge)
      omega
    obtain ⟨q, hqp, hqgt, hqle⟩ :=
      Nat.exists_prime_lt_and_le_two_mul ⌊(2 : ℝ) ^ (i : ℕ) * x⌋₊ hfloor
    refine ⟨q, hqp, ?_, ?_⟩
    · have h1 : (2 : ℝ) ^ (i : ℕ) * x < (⌊(2 : ℝ) ^ (i : ℕ) * x⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h2 : (⌊(2 : ℝ) ^ (i : ℕ) * x⌋₊ : ℝ) + 1 ≤ (q : ℝ) := by
        have : ⌊(2 : ℝ) ^ (i : ℕ) * x⌋₊ + 1 ≤ q := hqgt
        exact_mod_cast this
      linarith
    · have h1 : (⌊(2 : ℝ) ^ (i : ℕ) * x⌋₊ : ℝ) ≤ (2 : ℝ) ^ (i : ℕ) * x :=
        Nat.floor_le (by positivity)
      have h2 : (q : ℝ) ≤ 2 * (⌊(2 : ℝ) ^ (i : ℕ) * x⌋₊ : ℝ) := by
        exact_mod_cast hqle
      have h3 : (2 : ℝ) ^ ((i : ℕ) + 1) * x = 2 * ((2 : ℝ) ^ (i : ℕ) * x) := by
        rw [pow_succ]
        ring
      linarith
  choose p hp using hmain
  refine ⟨p, ?_, fun i => hp i⟩
  have key : ∀ a b : Fin L, (a : ℕ) < (b : ℕ) → p a = p b → False := by
    intro a b hab hpeq
    have hb := (hp b).2.1
    have hale := (hp a).2.2
    rw [← hpeq] at hb
    have hmono : (2 : ℝ) ^ ((a : ℕ) + 1) ≤ (2 : ℝ) ^ (b : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hx0 : 0 < x := by linarith
    have h := mul_le_mul_of_nonneg_right hmono hx0.le
    linarith
  intro i j hij
  by_contra hne
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
  · exact key i j hlt hij
  · exact hne (Fin.ext heq)
  · exact key j i hgt hij.symm

theorem rationalPrime_divisor_incidence {ι : Type*} (S : Finset ι)
    (p : ι → ℕ) (hinj : Set.InjOn p (S : Set ι))
    (Z d δ : ℝ) (hZ : 2 ≤ Z) (hd : 1 ≤ d) (hδ : 0 < δ)
    (hp : ∀ i ∈ S, (p i).Prime ∧ Z ^ (δ / d) < (p i : ℝ))
    (n : ℕ) (hn : 1 ≤ n) (hnZ : (n : ℝ) ≤ Z) :
    ((S.filter (fun i => p i ∣ n)).card : ℝ) ≤ d / δ := by
  classical
  set T : Finset ι := S.filter (fun i => p i ∣ n) with hT
  have hTS : T ⊆ S := by rw [hT]; exact Finset.filter_subset _ _
  have hprime : ∀ i ∈ T, (p i).Prime := fun i hi => (hp i (hTS hi)).1
  have hlarge : ∀ i ∈ T, Z ^ (δ / d) < (p i : ℝ) := fun i hi => (hp i (hTS hi)).2
  have hdvd : ∀ i ∈ T, p i ∣ n := fun i hi => (Finset.mem_filter.mp hi).2

  have hprod_dvd : (∏ i ∈ T, p i) ∣ n := by
    refine prod_dvd_of_pairwise_coprime T p n ?_ hdvd
    intro i hi j hj hij
    have hpi := hprime i hi
    have hpj := hprime j hj
    have hne : p i ≠ p j := fun h => hij (hinj (hTS hi) (hTS hj) h)
    exact (Nat.coprime_primes hpi hpj).mpr hne

  have hZ1 : (1 : ℝ) < Z := by linarith
  have hZpos : (0 : ℝ) < Z := by linarith
  have hdpos : (0 : ℝ) < d := by linarith
  have hδdpos : 0 < δ / d := div_pos hδ hdpos
  set t : ℝ := Z ^ (δ / d) with ht
  have ht1 : 1 < t := Real.one_lt_rpow hZ1 hδdpos
  have htpos : 0 < t := lt_trans zero_lt_one ht1
  have hprod_ge : t ^ T.card ≤ ∏ i ∈ T, (p i : ℝ) := by
    have h : (∏ i ∈ T, t) ≤ ∏ i ∈ T, (p i : ℝ) :=
      Finset.prod_le_prod₀ (fun i _ => htpos.le)
        (fun i hi => le_of_lt (hlarge i hi))
    rwa [Finset.prod_const] at h
  have hprod_le : (∏ i ∈ T, (p i : ℝ)) ≤ Z := by
    have hnat : (∏ i ∈ T, p i) ≤ n := Nat.le_of_dvd (by omega) hprod_dvd
    have hreal : (∏ i ∈ T, (p i : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hnat
    linarith
  have hkey : t ^ T.card ≤ Z := le_trans hprod_ge hprod_le
  have hrw : t ^ T.card = Z ^ ((δ / d) * (T.card : ℝ)) := by
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul hZpos.le]
  have hle : (δ / d) * (T.card : ℝ) ≤ 1 := by
    have h := hkey
    rw [hrw] at h
    have h' : Z ^ ((δ / d) * (T.card : ℝ)) ≤ Z ^ (1 : ℝ) := by simpa using h
    exact (Real.rpow_le_rpow_left_iff hZ1).mp h'
  show (T.card : ℝ) ≤ d / δ
  have hcard_eq : (T.card : ℝ) = (δ / d) * (T.card : ℝ) * (d / δ) := by
    field_simp
  calc (T.card : ℝ) = (δ / d) * (T.card : ℝ) * (d / δ) := hcard_eq
    _ ≤ 1 * (d / δ) := mul_le_mul_of_nonneg_right hle (by positivity)
    _ = d / δ := one_mul _

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.ExceptionalShellReindexing
section







namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

variable {F : Type} [Field F] [NumberField F]
variable {c q : Ideal (𝓞 F)}

private lemma absNorm_mul_cast (a b : Ideal (𝓞 F)) :
    (Ideal.absNorm (a * b) : ℝ) = (Ideal.absNorm a : ℝ) * (Ideal.absNorm b : ℝ) := by
  rw [map_mul, Nat.cast_mul]

private lemma lt_mul_of_div_lt {A B X : ℝ} (hA : 0 < A) (h : X / A < B) : X < A * B :=
  (div_lt_iff₀' hA).mp h

private lemma mul_le_two_mul_of_le_div {A B X : ℝ} (hA : 0 < A)
    (h : B ≤ 2 * (X / A)) : A * B ≤ 2 * X := by
  have h' : B * A ≤ (2 * (X / A)) * A := mul_le_mul_of_nonneg_right h hA.le
  have h2 : (2 * (X / A)) * A = 2 * X := by
    rw [mul_assoc, div_mul_cancel₀ X hA.ne']
  linarith [mul_comm B A]

private lemma div_lt_of_lt_mul {A B X : ℝ} (hA : 0 < A) (h : X < A * B) : X / A < B :=
  (div_lt_iff₀' hA).mpr h

private lemma le_div_of_mul_le {A B X : ℝ} (hA : 0 < A) (h : A * B ≤ 2 * X) :
    B ≤ 2 * (X / A) := by
  rw [← mul_div_assoc]
  exact (le_div_iff₀ hA).mpr (by linarith [mul_comm A B])

theorem exceptionalShell_norm_pos (hq : q ≠ ⊥)
    {t : Ideal (𝓞 F)} (ht : t ∈ exceptionalDivisors F c q) :
    0 < (Ideal.absNorm t : ℝ) := by
  exact lt_of_lt_of_le zero_lt_one (exceptionalDivisors_properties hq ht).2.2.2.2

theorem mem_shellMul (hq : q ≠ ⊥) (hcq : c ∣ q) (X : ℝ) (hX : 0 < X)
    {t u : Ideal (𝓞 F)} (ht : t ∈ exceptionalDivisors F c q)
    (hu : u ∈ paperShell F q (X / (Ideal.absNorm t : ℝ))) :
    t * u ∈ paperShell F c X := by
  obtain ⟨hsf, hsupq, hlt, hle⟩ := (mem_paperShell F q (X / (Ideal.absNorm t : ℝ)) u).mp hu
  have hNt : 0 < (Ideal.absNorm t : ℝ) := exceptionalShell_norm_pos hq ht
  obtain ⟨hsfb, hsupb⟩ := exceptional_decomposition_converse hq hcq ht hsf hsupq
  rw [mem_paperShell F c X (t * u)]
  refine ⟨hsfb, hsupb, ?_, ?_⟩
  · rw [absNorm_mul_cast]
    exact lt_mul_of_div_lt hNt hlt
  · rw [absNorm_mul_cast]
    exact mul_le_two_mul_of_le_div hNt hle

private theorem shellMul_mem_sigma (hq : q ≠ ⊥) (hcq : c ∣ q) (X : ℝ) (hX : 0 < X)
    {x : Σ _ : Ideal (𝓞 F), Ideal (𝓞 F)}
    (hx : x ∈ (exceptionalDivisors F c q).sigma
      (fun t => paperShell F q (X / (Ideal.absNorm t : ℝ)))) :
    x.1 * x.2 ∈ paperShell F c X := by
  obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
  exact mem_shellMul hq hcq X hX hx1 hx2

private theorem shellMul_inj_sigma (hq : q ≠ ⊥) (hcq : c ∣ q) (X : ℝ) (hX : 0 < X)
    {x₁ x₂ : Σ _ : Ideal (𝓞 F), Ideal (𝓞 F)}
    (hx₁ : x₁ ∈ (exceptionalDivisors F c q).sigma
      (fun t => paperShell F q (X / (Ideal.absNorm t : ℝ))))
    (hx₂ : x₂ ∈ (exceptionalDivisors F c q).sigma
      (fun t => paperShell F q (X / (Ideal.absNorm t : ℝ))))
    (heq : x₁.1 * x₁.2 = x₂.1 * x₂.2) : x₁ = x₂ := by
  rcases x₁ with ⟨a₁, b₁⟩
  rcases x₂ with ⟨a₂, b₂⟩
  obtain ⟨hx11, hx12⟩ := Finset.mem_sigma.mp hx₁
  obtain ⟨hx21, hx22⟩ := Finset.mem_sigma.mp hx₂
  have hmem : a₁ * b₁ ∈ paperShell F c X := mem_shellMul hq hcq X hX hx11 hx12
  obtain ⟨hsf, hsupc, -, -⟩ := (mem_paperShell F c X (a₁ * b₁)).mp hmem
  obtain ⟨w, hw, huniq⟩ := existsUnique_exceptional_decomposition hq hcq hsf hsupc
  have hP₁ : (a₁, b₁) = w :=
    huniq _ ⟨hx11, (mem_paperShell F q _ b₁).mp hx12 |>.1,
      (mem_paperShell F q _ b₁).mp hx12 |>.2.1, rfl⟩
  have hP₂ : (a₂, b₂) = w :=
    huniq _ ⟨hx21, (mem_paperShell F q _ b₂).mp hx22 |>.1,
      (mem_paperShell F q _ b₂).mp hx22 |>.2.1, heq⟩
  have hpair : (a₁, b₁) = (a₂, b₂) := hP₁.trans hP₂.symm
  have h1 : a₁ = a₂ := congrArg Prod.fst hpair
  have h2 : b₁ = b₂ := congrArg Prod.snd hpair
  subst h1
  subst h2
  rfl

private theorem shellMul_surj_sigma (hq : q ≠ ⊥) (hcq : c ∣ q) (X : ℝ) (hX : 0 < X)
    {b : Ideal (𝓞 F)} (hb : b ∈ paperShell F c X) :
    ∃ x ∈ (exceptionalDivisors F c q).sigma
      (fun t => paperShell F q (X / (Ideal.absNorm t : ℝ))), x.1 * x.2 = b := by
  obtain ⟨hsf, hsupc, hlt, hle⟩ := (mem_paperShell F c X b).mp hb
  obtain ⟨w, hw, -⟩ := existsUnique_exceptional_decomposition hq hcq hsf hsupc
  have hNt : 0 < (Ideal.absNorm w.1 : ℝ) := exceptionalShell_norm_pos hq hw.1
  have hnorm : (Ideal.absNorm b : ℝ) =
      (Ideal.absNorm w.1 : ℝ) * (Ideal.absNorm w.2 : ℝ) := by
    rw [hw.2.2.2, absNorm_mul_cast]
  refine ⟨⟨w.1, w.2⟩, Finset.mem_sigma.mpr ⟨hw.1, ?_⟩, hw.2.2.2.symm⟩
  rw [mem_paperShell F q (X / (Ideal.absNorm w.1 : ℝ)) w.2]
  exact ⟨hw.2.1, hw.2.2.1,
    div_lt_of_lt_mul hNt (hnorm ▸ hlt), le_div_of_mul_le hNt (hnorm ▸ hle)⟩

theorem exceptional_shell_sum {Z : Type} [AddCommMonoid Z]
    (hq : q ≠ ⊥) (hcq : c ∣ q) (X : ℝ) (hX : 0 < X)
    (f : Ideal (𝓞 F) → Z) :
    (∑ b ∈ paperShell F c X, f b) =
      ∑ t ∈ exceptionalDivisors F c q,
        ∑ u ∈ paperShell F q (X / (Ideal.absNorm t : ℝ)), f (t * u) := by
  rw [Finset.sum_sigma']
  refine (Finset.sum_bij
    (s := (exceptionalDivisors F c q).sigma
      (fun t => paperShell F q (X / (Ideal.absNorm t : ℝ))))
    (t := paperShell F c X)
    (f := fun x : Σ _ : Ideal (𝓞 F), Ideal (𝓞 F) => f (x.1 * x.2))
    (g := f) (i := fun x _ => x.1 * x.2) ?_ ?_ ?_ ?_).symm
  · exact fun x hx => shellMul_mem_sigma hq hcq X hX hx
  · exact fun x₁ hx₁ x₂ hx₂ heq => shellMul_inj_sigma hq hcq X hX hx₁ hx₂ heq
  · exact fun b hb => by
      obtain ⟨x, hx, hprod⟩ := shellMul_surj_sigma hq hcq X hX hb
      exact ⟨x, hx, hprod⟩
  · exact fun x _ => rfl

theorem exceptional_shell_energy (hq : q ≠ ⊥) (hcq : c ∣ q)
    (X : ℝ) (hX : 0 < X) (lam : Ideal (𝓞 F) → ℂ) :
    (∑ t ∈ exceptionalDivisors F c q,
      ∑ u ∈ paperShell F q (X / (Ideal.absNorm t : ℝ)), ‖lam (t * u)‖ ^ 2) =
      ∑ b ∈ paperShell F c X, ‖lam b‖ ^ 2 := by
  exact (exceptional_shell_sum hq hcq X hX (fun b => ‖lam b‖ ^ 2)).symm

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.ExceptionalMasks
section







namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical
open DedekindZetaZeroFree

variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}

local instance exceptionalMasksClassGroup (Q : QuadraticHeckeFamily F c) : Group Q.G := Q.instGroup
local instance exceptionalMasksClassGroupFinite (Q : QuadraticHeckeFamily F c) : Finite Q.G := Q.instFinite
noncomputable local instance exceptionalMasksClassGroupFintype (Q : QuadraticHeckeFamily F c) : Fintype Q.G :=
  Fintype.ofFinite Q.G

private lemma sup_eq_top_of_le_of_sup_eq_top {a b d : Ideal (𝓞 F)}
    (h : a ⊔ b = ⊤) (hbd : b ≤ d) : a ⊔ d = ⊤ := by
  rw [eq_top_iff]
  calc ⊤ = a ⊔ b := h.symm
    _ ≤ a ⊔ d := sup_le_sup_left hbd a

private lemma exists_prime_dvd_of_sup_ne_top {u v : Ideal (𝓞 F)} (h : u ⊔ v ≠ ⊤) :
    ∃ p : Ideal (𝓞 F), p.IsPrime ∧ p ∣ u ∧ p ∣ v := by
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal (u ⊔ v) h
  exact ⟨p, hp.isPrime, Ideal.dvd_iff_le.mpr (le_trans le_sup_left hle),
    Ideal.dvd_iff_le.mpr (le_trans le_sup_right hle)⟩

private lemma prime_dvd_cond_of_dvd_of_not_dvd_q (Q : QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F))
    (H : ∀ b : Ideal (𝓞 F), Squarefree b → b ⊔ c = ⊤ →
      Q.cond b ∣ b * q ∧ b ∣ Q.cond b * q)
    {b p : Ideal (𝓞 F)} (hb : Squarefree b) (hbc : b ⊔ c = ⊤)
    (hp : p.IsPrime) (hpb : p ∣ b) (hpq : ¬ p ∣ q) : p ∣ Q.cond b := by
  have hbq : p ∣ Q.cond b * q := dvd_trans hpb (H b hb hbc).2
  rw [Ideal.dvd_iff_le] at hbq ⊢
  rcases (Ideal.IsPrime.mul_le hp).mp hbq with h | h
  · exact h
  · exact absurd (Ideal.dvd_iff_le.mpr h) hpq

private lemma sup_mul_eq_top_of_sup_eq_top_of_sup_eq_top {t u v : Ideal (𝓞 F)}
    (ht : t ⊔ v = ⊤) (hu : u ⊔ v = ⊤) : t * u ⊔ v = ⊤ := by
  by_contra h
  obtain ⟨p, hp, hptu, hpv⟩ := exists_prime_dvd_of_sup_ne_top h
  rw [Ideal.dvd_iff_le] at hptu hpv
  rcases (Ideal.IsPrime.mul_le hp).mp hptu with h | h
  · exact hp.ne_top (top_le_iff.mp (ht ▸ sup_le h hpv))
  · exact hp.ne_top (top_le_iff.mp (hu ▸ sup_le h hpv))

noncomputable def exceptionalColumnMask (Q : QuadraticHeckeFamily F c)
    (r t : Ideal (𝓞 F)) (g : Q.G) (u : Ideal (𝓞 F)) : ℂ :=
  if Q.cls u = g then (Q.χ (t * u)) r else 0

def exceptionalRowMask (Q : QuadraticHeckeFamily F c)
    (t : Ideal (𝓞 F)) (g : Q.G) (v : Ideal (𝓞 F)) : ℂ :=
  (Q.χ v) t * Q.C (Q.cls t * g) (Q.cls v) * Q.C (Q.cls v) g

theorem peeling_mask_transport (Q : QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) (hcq : c ∣ q)
    (H : ∀ b : Ideal (𝓞 F), Squarefree b → b ⊔ c = ⊤ →
      Q.cond b ∣ b * q ∧ b ∣ Q.cond b * q)
    (r t u v : Ideal (𝓞 F))
    (hr : r ∈ exceptionalDivisors F c q) (ht : t ∈ exceptionalDivisors F c q)
    (hu : Squarefree u) (huq : u ⊔ q = ⊤)
    (hv : Squarefree v) (hvq : v ⊔ q = ⊤) :
    (Q.χ (t * u)) (r * v) =
      (Q.χ (t * u)) r * (Q.χ v) t * (Q.χ u) v *
        Q.C (Q.cls t * Q.cls u) (Q.cls v) * Q.C (Q.cls v) (Q.cls u) := by
  obtain ⟨-, -, ht_dvd, htc, -⟩ := exceptionalDivisors_properties hq ht
  have htu_sq : Squarefree (t * u) :=
    (exceptional_decomposition_converse hq hcq ht hu huq).1
  have htu_c : t * u ⊔ c = ⊤ :=
    (exceptional_decomposition_converse hq hcq ht hu huq).2
  have huc : u ⊔ c = ⊤ := sup_eq_top_of_le_of_sup_eq_top huq (Ideal.dvd_iff_le.mp hcq)
  have hvc : v ⊔ c = ⊤ := sup_eq_top_of_le_of_sup_eq_top hvq (Ideal.dvd_iff_le.mp hcq)
  by_cases huv : u ⊔ v = ⊤
  · have htuv : t ⊔ v = ⊤ := by
      rw [sup_comm]
      exact sup_eq_top_of_le_of_sup_eq_top hvq (Ideal.dvd_iff_le.mp ht_dvd)
    have htuv' : t * u ⊔ v = ⊤ :=
      sup_mul_eq_top_of_sup_eq_top_of_sup_eq_top htuv huv
    have hrec1 := Q.reciprocity (t * u) v htu_sq htu_c hv hvc htuv'
    have huv' : v ⊔ u = ⊤ := by rw [sup_comm]; exact huv
    have hrec2 := Q.reciprocity v u hv hvc hu huc huv'
    have hcls : Q.cls (t * u) = Q.cls t * Q.cls u := Q.cls_mul t u htc huc
    rw [(Q.χ (t * u)).map_mul' r v, hrec1, (Q.χ v).map_mul' t u, hrec2, hcls]
    ring
  · obtain ⟨p, hp, hpu, hpv⟩ := exists_prime_dvd_of_sup_ne_top huv
    have hpq : ¬ p ∣ q := by
      intro hpq
      rw [Ideal.dvd_iff_le] at hpu hpq
      exact hp.ne_top (top_le_iff.mp (huq ▸ sup_le hpu hpq))
    have hpcond_u : p ∣ Q.cond u :=
      prime_dvd_cond_of_dvd_of_not_dvd_q Q q H hu huc hp hpu hpq
    have hptu : p ∣ t * u := dvd_trans hpu (dvd_mul_left u t)
    have hpcond_tu : p ∣ Q.cond (t * u) :=
      prime_dvd_cond_of_dvd_of_not_dvd_q Q q H htu_sq htu_c hp hptu hpq
    have hL : (Q.χ (t * u)) (r * v) = 0 := by
      rw [quadraticFamily_eq_zero_iff Q htu_sq htu_c (r * v)]
      right
      intro hcop
      rw [Ideal.dvd_iff_le] at hpcond_tu
      have hpv' : p ∣ r * v := dvd_trans hpv (dvd_mul_left v r)
      rw [Ideal.dvd_iff_le] at hpv'
      exact hp.ne_top (top_le_iff.mp (hcop ▸ sup_le hpv' hpcond_tu))
    have hχuv : (Q.χ u) v = 0 := by
      rw [quadraticFamily_eq_zero_iff Q hu huc v]
      right
      intro hcop
      rw [Ideal.dvd_iff_le] at hpcond_u hpv
      exact hp.ne_top (top_le_iff.mp (hcop ▸ sup_le hpv hpcond_u))
    rw [hL, hχuv]
    ring

theorem norm_exceptionalColumnMask_le_one (Q : QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) (hcq : c ∣ q)
    (r t : Ideal (𝓞 F)) (g : Q.G) (u : Ideal (𝓞 F))
    (hr : r ∈ exceptionalDivisors F c q) (ht : t ∈ exceptionalDivisors F c q)
    (hu : Squarefree u) (huq : u ⊔ q = ⊤) :
    ‖exceptionalColumnMask Q r t g u‖ ≤ 1 := by
  have htu_sq : Squarefree (t * u) :=
    (exceptional_decomposition_converse hq hcq ht hu huq).1
  have htu_c : t * u ⊔ c = ⊤ :=
    (exceptional_decomposition_converse hq hcq ht hu huq).2
  by_cases h : Q.cls u = g
  · rw [exceptionalColumnMask, if_pos h]
    exact quadraticFamily_norm_le_one Q htu_sq htu_c r
  · rw [exceptionalColumnMask, if_neg h]
    simp

theorem norm_exceptionalRowMask_le_one (Q : QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) (hcq : c ∣ q)
    (t : Ideal (𝓞 F)) (g : Q.G) (v : Ideal (𝓞 F))
    (ht : t ∈ exceptionalDivisors F c q)
    (hv : Squarefree v) (hvq : v ⊔ q = ⊤) :
    ‖exceptionalRowMask Q t g v‖ ≤ 1 := by
  have hvc : v ⊔ c = ⊤ := sup_eq_top_of_le_of_sup_eq_top hvq (Ideal.dvd_iff_le.mp hcq)
  rw [exceptionalRowMask, norm_mul, norm_mul, ClassTwists.norm_C, ClassTwists.norm_C,
    mul_one, mul_one]
  exact quadraticFamily_norm_le_one Q hv hvc t

theorem peeling_mask_transport_sum (Q : QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) (hcq : c ∣ q)
    (H : ∀ b : Ideal (𝓞 F), Squarefree b → b ⊔ c = ⊤ →
      Q.cond b ∣ b * q ∧ b ∣ Q.cond b * q)
    (r t v : Ideal (𝓞 F))
    (hr : r ∈ exceptionalDivisors F c q) (ht : t ∈ exceptionalDivisors F c q)
    (hv : Squarefree v) (hvq : v ⊔ q = ⊤)
    (U : Finset (Ideal (𝓞 F)))
    (hU : ∀ u ∈ U, Squarefree u ∧ u ⊔ q = ⊤)
    (lam : Ideal (𝓞 F) → ℂ) :
    (∑ u ∈ U, lam (t * u) * (Q.χ (t * u)) (r * v)) =
      ∑ g : Q.G, exceptionalRowMask Q t g v *
        (∑ u ∈ U, lam (t * u) * exceptionalColumnMask Q r t g u * (Q.χ u) v) := by
  have hmain : ∀ u ∈ U, lam (t * u) * (Q.χ (t * u)) (r * v) =
      ∑ g : Q.G, exceptionalRowMask Q t g v *
        (lam (t * u) * exceptionalColumnMask Q r t g u * (Q.χ u) v) := by
    intro u huU
    obtain ⟨hu_sq, hu_q⟩ := hU u huU
    rw [peeling_mask_transport Q q hq hcq H r t u v hr ht hu_sq hu_q hv hvq]
    have hsum : (∑ g : Q.G, exceptionalRowMask Q t g v *
        (lam (t * u) * exceptionalColumnMask Q r t g u * (Q.χ u) v)) =
        exceptionalRowMask Q t (Q.cls u) v *
          (lam (t * u) * exceptionalColumnMask Q r t (Q.cls u) u * (Q.χ u) v) :=
      Finset.sum_eq_single (Q.cls u)
        (fun b _ hb => by rw [exceptionalColumnMask, if_neg (Ne.symm hb)]; ring)
        (fun hmem => absurd (Finset.mem_univ _) hmem)
    rw [hsum, exceptionalRowMask, exceptionalColumnMask, if_pos rfl]
    ring
  calc (∑ u ∈ U, lam (t * u) * (Q.χ (t * u)) (r * v))
      = ∑ u ∈ U, ∑ g : Q.G, exceptionalRowMask Q t g v *
          (lam (t * u) * exceptionalColumnMask Q r t g u * (Q.χ u) v) :=
        Finset.sum_congr rfl fun u huU => hmain u huU
    _ = ∑ g : Q.G, ∑ u ∈ U, exceptionalRowMask Q t g v *
          (lam (t * u) * exceptionalColumnMask Q r t g u * (Q.χ u) v) :=
        Finset.sum_comm
    _ = ∑ g : Q.G, exceptionalRowMask Q t g v *
          (∑ u ∈ U, lam (t * u) * exceptionalColumnMask Q r t g u * (Q.χ u) v) :=
        Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.ExceptionalShellSharpBounds
section








namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical
open DedekindZetaZeroFree

variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}

local instance exceptionalShellSharpBoundsClassGroup (Q : QuadraticHeckeFamily F c) : Group Q.G := Q.instGroup

local instance exceptionalShellSharpBoundsClassFinite (Q : QuadraticHeckeFamily F c) : Finite Q.G := Q.instFinite
noncomputable local instance exceptionalShellSharpBoundsClassFintype (Q : QuadraticHeckeFamily F c) : Fintype Q.G :=
  Fintype.ofFinite Q.G

private lemma norm_sum_sq_le_card_mul_sum_norm_sq {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z : ι → ℂ) :
    ‖∑ i ∈ s, z i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖z i‖ ^ 2 := by
  calc ‖∑ i ∈ s, z i‖ ^ 2
      ≤ (∑ i ∈ s, ‖z i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s z) 2
    _ ≤ (s.card : ℝ) * ∑ i ∈ s, ‖z i‖ ^ 2 := sq_sum_le_card_mul_sum_sq

private lemma norm_sum_sq_nested_le {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (z : ι → κ → ℂ) :
    ‖∑ i ∈ s, ∑ j ∈ t, z i j‖ ^ 2 ≤
      (s.card : ℝ) * (t.card : ℝ) * ∑ i ∈ s, ∑ j ∈ t, ‖z i j‖ ^ 2 := by
  calc ‖∑ i ∈ s, ∑ j ∈ t, z i j‖ ^ 2
      ≤ (s.card : ℝ) * ∑ i ∈ s, ‖∑ j ∈ t, z i j‖ ^ 2 :=
        norm_sum_sq_le_card_mul_sum_norm_sq s (fun i => ∑ j ∈ t, z i j)
    _ ≤ (s.card : ℝ) * ∑ i ∈ s, ((t.card : ℝ) * ∑ j ∈ t, ‖z i j‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
        exact norm_sum_sq_le_card_mul_sum_norm_sq t (z i)
    _ = (s.card : ℝ) * ((t.card : ℝ) * ∑ i ∈ s, ∑ j ∈ t, ‖z i j‖ ^ 2) := by
        congr 1
        exact (Finset.mul_sum s (fun i => ∑ j ∈ t, ‖z i j‖ ^ 2) (t.card : ℝ)).symm
    _ = (s.card : ℝ) * (t.card : ℝ) * ∑ i ∈ s, ∑ j ∈ t, ‖z i j‖ ^ 2 := by ring

private lemma sum_const_mul {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ℝ) (f : ι → ℝ) :
    (∑ i ∈ s, c * f i) = c * ∑ i ∈ s, f i :=
  (Finset.mul_sum s f c).symm

private lemma sum_swap_three {ι κ ν : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]
    (s : Finset ι) (t : Finset κ) (u : Finset ν) (f : ι → κ → ν → ℝ) :
    (∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, f i j k) = ∑ j ∈ t, ∑ k ∈ u, ∑ i ∈ s, f i j k := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

noncomputable def exceptionalMaskedShellForm (Q : QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (M N : ℝ) (lam : Ideal (𝓞 F) → ℂ)
    (r t : Ideal (𝓞 F)) (g : Q.G) : ℝ :=
  ∑ v ∈ paperShell F q (M / (Ideal.absNorm r : ℝ)),
    ‖exceptionalRowMask Q t g v *
      (∑ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)),
        lam (t * u) * exceptionalColumnMask Q r t g u * (Q.χ u) v)‖ ^ 2

theorem peeling_sharp_domination (Q : QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) (hcq : c ∣ q)
    (H : ∀ b : Ideal (𝓞 F), Squarefree b → b ⊔ c = ⊤ →
      Q.cond b ∣ b * q ∧ b ∣ Q.cond b * q)
    (M N : ℝ) (hM : 1 ≤ M) (hN : 1 ≤ N) (lam : Ideal (𝓞 F) → ℂ) :
    (∑ a ∈ paperShell F c M,
      ‖∑ b ∈ paperShell F c N, lam b * (Q.χ b) a‖ ^ 2) ≤
      ((exceptionalDivisors F c q).card : ℝ) * (Nat.card Q.G : ℝ) *
        ∑ r ∈ exceptionalDivisors F c q,
          ∑ t ∈ exceptionalDivisors F c q,
            ∑ g : Q.G, exceptionalMaskedShellForm Q q M N lam r t g := by
  classical
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN

  have hreindex : (∑ a ∈ paperShell F c M,
        ‖∑ b ∈ paperShell F c N, lam b * (Q.χ b) a‖ ^ 2)
      = ∑ r ∈ exceptionalDivisors F c q,
          ∑ v ∈ paperShell F q (M / (Ideal.absNorm r : ℝ)),
            ‖∑ t ∈ exceptionalDivisors F c q, ∑ g : Q.G,
              exceptionalRowMask Q t g v *
                (∑ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)),
                  lam (t * u) * exceptionalColumnMask Q r t g u * (Q.χ u) v)‖ ^ 2 := by
    rw [exceptional_shell_sum hq hcq M hM0]
    refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun v hv => ?_
    have hv' := (mem_paperShell F q (M / (Ideal.absNorm r : ℝ)) v).mp hv
    rw [exceptional_shell_sum hq hcq N hN0 (fun b => lam b * (Q.χ b) (r * v))]
    refine congrArg (fun z : ℂ => ‖z‖ ^ 2) ?_
    refine Finset.sum_congr rfl fun t ht => ?_
    exact peeling_mask_transport_sum Q q hq hcq H r t v hr ht hv'.1 hv'.2.1
      (paperShell F q (N / (Ideal.absNorm t : ℝ)))
      (fun u hu =>
        let h := (mem_paperShell F q (N / (Ideal.absNorm t : ℝ)) u).mp hu
        ⟨h.1, h.2.1⟩) lam

  have hcs : (∑ r ∈ exceptionalDivisors F c q,
          ∑ v ∈ paperShell F q (M / (Ideal.absNorm r : ℝ)),
            ‖∑ t ∈ exceptionalDivisors F c q, ∑ g : Q.G,
              exceptionalRowMask Q t g v *
                (∑ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)),
                  lam (t * u) * exceptionalColumnMask Q r t g u * (Q.χ u) v)‖ ^ 2)
      ≤ ((exceptionalDivisors F c q).card : ℝ) * (Nat.card Q.G : ℝ) *
          ∑ r ∈ exceptionalDivisors F c q,
            ∑ t ∈ exceptionalDivisors F c q,
              ∑ g : Q.G, exceptionalMaskedShellForm Q q M N lam r t g := by
    have hpt : ∀ r ∈ exceptionalDivisors F c q,
        ∀ v ∈ paperShell F q (M / (Ideal.absNorm r : ℝ)),
        ‖∑ t ∈ exceptionalDivisors F c q, ∑ g : Q.G,
              exceptionalRowMask Q t g v *
                (∑ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)),
                  lam (t * u) * exceptionalColumnMask Q r t g u * (Q.χ u) v)‖ ^ 2
        ≤ ((exceptionalDivisors F c q).card : ℝ) * (Nat.card Q.G : ℝ) *
          ∑ t ∈ exceptionalDivisors F c q, ∑ g : Q.G,
            ‖exceptionalRowMask Q t g v *
                (∑ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)),
                  lam (t * u) * exceptionalColumnMask Q r t g u * (Q.χ u) v)‖ ^ 2 := by
      intro r hr v hv
      have h := norm_sum_sq_nested_le (exceptionalDivisors F c q) (Finset.univ : Finset Q.G)
        (fun t g => exceptionalRowMask Q t g v *
          (∑ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)),
            lam (t * u) * exceptionalColumnMask Q r t g u * (Q.χ u) v))
      simpa [Nat.card_eq_fintype_card] using h
    have hsum : (∑ r ∈ exceptionalDivisors F c q,
          ∑ v ∈ paperShell F q (M / (Ideal.absNorm r : ℝ)),
            ‖∑ t ∈ exceptionalDivisors F c q, ∑ g : Q.G,
              exceptionalRowMask Q t g v *
                (∑ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)),
                  lam (t * u) * exceptionalColumnMask Q r t g u * (Q.χ u) v)‖ ^ 2)
        ≤ ∑ r ∈ exceptionalDivisors F c q,
            ∑ v ∈ paperShell F q (M / (Ideal.absNorm r : ℝ)),
              ((exceptionalDivisors F c q).card : ℝ) * (Nat.card Q.G : ℝ) *
                ∑ t ∈ exceptionalDivisors F c q, ∑ g : Q.G,
                  ‖exceptionalRowMask Q t g v *
                    (∑ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)),
                      lam (t * u) * exceptionalColumnMask Q r t g u * (Q.χ u) v)‖ ^ 2 :=
      Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun v hv => hpt r hr v hv
    refine hsum.trans (le_of_eq ?_)

    simp only [exceptionalMaskedShellForm]
    refine (Finset.sum_congr rfl fun r _ =>
      sum_const_mul (paperShell F q (M / (Ideal.absNorm r : ℝ)))
        (((exceptionalDivisors F c q).card : ℝ) * (Nat.card Q.G : ℝ))
        (fun v => ∑ t ∈ exceptionalDivisors F c q, ∑ g : Q.G,
          ‖exceptionalRowMask Q t g v *
            (∑ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)),
              lam (t * u) * exceptionalColumnMask Q r t g u * (Q.χ u) v)‖ ^ 2)).trans ?_
    refine (sum_const_mul (exceptionalDivisors F c q)
        (((exceptionalDivisors F c q).card : ℝ) * (Nat.card Q.G : ℝ))
        (fun r => ∑ v ∈ paperShell F q (M / (Ideal.absNorm r : ℝ)),
          ∑ t ∈ exceptionalDivisors F c q, ∑ g : Q.G,
          ‖exceptionalRowMask Q t g v *
            (∑ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)),
              lam (t * u) * exceptionalColumnMask Q r t g u * (Q.χ u) v)‖ ^ 2)).trans ?_
    congr 1
    exact Finset.sum_congr rfl fun r _ =>
      sum_swap_three (paperShell F q (M / (Ideal.absNorm r : ℝ)))
        (exceptionalDivisors F c q) (Finset.univ : Finset Q.G)
        (fun v t g => ‖exceptionalRowMask Q t g v *
          (∑ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)),
            lam (t * u) * exceptionalColumnMask Q r t g u * (Q.χ u) v)‖ ^ 2)
  calc (∑ a ∈ paperShell F c M,
        ‖∑ b ∈ paperShell F c N, lam b * (Q.χ b) a‖ ^ 2)
      = _ := hreindex
    _ ≤ _ := hcs

theorem peeling_sharp_domination_energy (Q : QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) (hcq : c ∣ q)
    (N : ℝ) (hN : 1 ≤ N) (lam : Ideal (𝓞 F) → ℂ)
    (r : Ideal (𝓞 F)) (hr : r ∈ exceptionalDivisors F c q) :
    (∑ t ∈ exceptionalDivisors F c q, ∑ g : Q.G,
      ∑ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)),
        ‖lam (t * u) * exceptionalColumnMask Q r t g u‖ ^ 2) ≤
      ∑ b ∈ paperShell F c N, ‖lam b‖ ^ 2 := by
  classical
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN

  have hstep : ∀ t ∈ exceptionalDivisors F c q,
      ∀ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)),
      (∑ g : Q.G, ‖lam (t * u) * exceptionalColumnMask Q r t g u‖ ^ 2) ≤
        ‖lam (t * u)‖ ^ 2 := by
    intro t ht u hu
    obtain ⟨hu1, hu2, -, -⟩ :=
      (mem_paperShell F q (N / (Ideal.absNorm t : ℝ)) u).mp hu
    have hval : ‖(Q.χ (t * u)) r‖ ≤ 1 := by
      have h := norm_exceptionalColumnMask_le_one Q q hq hcq r t (Q.cls u) u hr ht hu1 hu2
      rwa [exceptionalColumnMask, if_pos rfl] at h
    have hcollapse : (∑ g : Q.G, ‖exceptionalColumnMask Q r t g u‖ ^ 2) ≤ 1 := by
      have hfun : ∀ g : Q.G,
          ‖exceptionalColumnMask Q r t g u‖ ^ 2 =
            if Q.cls u = g then ‖(Q.χ (t * u)) r‖ ^ 2 else 0 := by
        intro g
        by_cases h : Q.cls u = g <;> simp [exceptionalColumnMask, h]
      rw [Finset.sum_congr rfl fun g _ => hfun g, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
      exact pow_le_one₀ (norm_nonneg _) hval
    calc ∑ g : Q.G, ‖lam (t * u) * exceptionalColumnMask Q r t g u‖ ^ 2
        = ∑ g : Q.G, ‖lam (t * u)‖ ^ 2 * ‖exceptionalColumnMask Q r t g u‖ ^ 2 := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [norm_mul, mul_pow]
      _ = ‖lam (t * u)‖ ^ 2 * ∑ g : Q.G, ‖exceptionalColumnMask Q r t g u‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ ‖lam (t * u)‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hcollapse (sq_nonneg _)
      _ = ‖lam (t * u)‖ ^ 2 := mul_one _
  calc (∑ t ∈ exceptionalDivisors F c q, ∑ g : Q.G,
        ∑ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)),
          ‖lam (t * u) * exceptionalColumnMask Q r t g u‖ ^ 2)
      = ∑ t ∈ exceptionalDivisors F c q,
          ∑ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)),
            ∑ g : Q.G, ‖lam (t * u) * exceptionalColumnMask Q r t g u‖ ^ 2 := by
        refine Finset.sum_congr rfl fun t ht => Finset.sum_comm
    _ ≤ ∑ t ∈ exceptionalDivisors F c q,
          ∑ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)), ‖lam (t * u)‖ ^ 2 :=
        Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun u hu => hstep t ht u hu
    _ = ∑ b ∈ paperShell F c N, ‖lam b‖ ^ 2 :=
        exceptional_shell_energy hq hcq N hN0 lam

noncomputable def peelingSharpConstant
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (C A : ℝ) : ℝ :=
  ((exceptionalDivisors F c q).card : ℝ) ^ 2 * (Nat.card Q.G : ℝ) * (C + 2 * A + 1)

theorem peelingSharpConstant_nonneg (Q : QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (C A : ℝ) (hC : 0 ≤ C) (hA : 1 ≤ A) :
    0 ≤ peelingSharpConstant F c Q q C A := by
  unfold peelingSharpConstant
  have h1 : (0 : ℝ) ≤ ((exceptionalDivisors F c q).card : ℝ) ^ 2 := sq_nonneg _
  have h2 : (0 : ℝ) ≤ (Nat.card Q.G : ℝ) := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ C + 2 * A + 1 := by linarith
  exact mul_nonneg (mul_nonneg h1 h2) h3

theorem peeling_sharp_domination_bound (Q : QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) (hcq : c ∣ q)
    (H : ∀ b : Ideal (𝓞 F), Squarefree b → b ⊔ c = ⊤ →
      Q.cond b ∣ b * q ∧ b ∣ Q.cond b * q)
    (ε C A : ℝ) (hε : 0 ≤ ε) (hC : 0 ≤ C) (hA : 1 ≤ A)
    (count : ∀ X : ℝ, 1 ≤ X →
      ((DedekindZetaZeroFree.LargeSieve.boundedNormIdeals F X).card : ℝ) ≤ A * X)
    (core : ∀ S T : ℝ, 1 ≤ S → 1 ≤ T → ∀ μ : Ideal (𝓞 F) → ℂ,
      (∑ v ∈ paperShell F q S, ‖∑ u ∈ paperShell F q T, μ u * (Q.χ u) v‖ ^ 2) ≤
        C * (S * T) ^ ε * (S + T) * ∑ u ∈ paperShell F q T, ‖μ u‖ ^ 2)
    (M N : ℝ) (hM : 1 ≤ M) (hN : 1 ≤ N) (lam : Ideal (𝓞 F) → ℂ) :
    (∑ a ∈ paperShell F c M,
      ‖∑ b ∈ paperShell F c N, lam b * (Q.χ b) a‖ ^ 2) ≤
      peelingSharpConstant F c Q q C A * (M * N) ^ ε * (M + N) *
        ∑ b ∈ paperShell F c N, ‖lam b‖ ^ 2 := by
  classical
  have hdom := peeling_sharp_domination Q q hq hcq H M N hM hN lam
  have henergy : ∀ r ∈ exceptionalDivisors F c q,
      (∑ t ∈ exceptionalDivisors F c q, ∑ g : Q.G,
        ∑ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)),
          ‖lam (t * u) * exceptionalColumnMask Q r t g u‖ ^ 2) ≤
        ∑ b ∈ paperShell F c N, ‖lam b‖ ^ 2 :=
    fun r hr => peeling_sharp_domination_energy Q q hq hcq N hN lam r hr

  have hP : ∀ r ∈ exceptionalDivisors F c q, ∀ t ∈ exceptionalDivisors F c q, ∀ g : Q.G,
      exceptionalMaskedShellForm Q q M N lam r t g ≤
        (C + 2 * A + 1) * (M * N) ^ ε * (M + N) *
          ∑ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)),
            ‖lam (t * u) * exceptionalColumnMask Q r t g u‖ ^ 2 := by
    intro r hr t ht g
    have hr1 : 1 ≤ (Ideal.absNorm r : ℝ) := (exceptionalDivisors_properties hq hr).2.2.2.2
    have ht1 : 1 ≤ (Ideal.absNorm t : ℝ) := (exceptionalDivisors_properties hq ht).2.2.2.2
    have hβ : ∀ v ∈ paperShell F q (M / (Ideal.absNorm r : ℝ)),
        ‖exceptionalRowMask Q t g v‖ ≤ 1 := by
      intro v hv
      obtain ⟨hv1, hv2, -, -⟩ :=
        (mem_paperShell F q (M / (Ideal.absNorm r : ℝ)) v).mp hv
      exact norm_exceptionalRowMask_le_one Q q hq hcq t g v ht hv1 hv2
    have h := peeling_masked_small_shells_rescaled F c Q q hq hcq ε C A hε hC hA count core
      M N (Ideal.absNorm r : ℝ) (Ideal.absNorm t : ℝ) hM hN hr1 ht1
      (fun u => lam (t * u) * exceptionalColumnMask Q r t g u) (fun _ => (1 : ℂ))
      (fun v => exceptionalRowMask Q t g v) (fun _ _ => by simp) hβ
    simpa only [exceptionalMaskedShellForm, mul_one] using h

  have hsumE : (∑ r ∈ exceptionalDivisors F c q,
        ∑ t ∈ exceptionalDivisors F c q, ∑ g : Q.G,
          ∑ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)),
            ‖lam (t * u) * exceptionalColumnMask Q r t g u‖ ^ 2)
      ≤ ((exceptionalDivisors F c q).card : ℝ) * ∑ b ∈ paperShell F c N, ‖lam b‖ ^ 2 := by
    have h1 : (∑ r ∈ exceptionalDivisors F c q,
          ∑ t ∈ exceptionalDivisors F c q, ∑ g : Q.G,
            ∑ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)),
              ‖lam (t * u) * exceptionalColumnMask Q r t g u‖ ^ 2)
        ≤ ∑ _r ∈ exceptionalDivisors F c q, ∑ b ∈ paperShell F c N, ‖lam b‖ ^ 2 :=
      Finset.sum_le_sum fun r hr => henergy r hr
    refine h1.trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have hK : 0 ≤ (C + 2 * A + 1) * (M * N) ^ ε * (M + N) := by
    have hMN : (0 : ℝ) < M * N := mul_pos (by linarith) (by linarith)
    have h1 : 0 ≤ (M * N) ^ ε := Real.rpow_nonneg hMN.le _
    have h2 : 0 ≤ C + 2 * A + 1 := by linarith
    have h3 : 0 ≤ M + N := by linarith
    exact mul_nonneg (mul_nonneg h2 h1) h3
  have hDk : 0 ≤ ((exceptionalDivisors F c q).card : ℝ) * (Nat.card Q.G : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hfactor : ((exceptionalDivisors F c q).card : ℝ) * (Nat.card Q.G : ℝ) *
        (∑ r ∈ exceptionalDivisors F c q,
          ∑ t ∈ exceptionalDivisors F c q, ∑ g : Q.G,
            (C + 2 * A + 1) * (M * N) ^ ε * (M + N) *
              ∑ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)),
                ‖lam (t * u) * exceptionalColumnMask Q r t g u‖ ^ 2)
      = ((exceptionalDivisors F c q).card : ℝ) * (Nat.card Q.G : ℝ) *
        ((C + 2 * A + 1) * (M * N) ^ ε * (M + N) *
          ∑ r ∈ exceptionalDivisors F c q,
            ∑ t ∈ exceptionalDivisors F c q, ∑ g : Q.G,
              ∑ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)),
                ‖lam (t * u) * exceptionalColumnMask Q r t g u‖ ^ 2) := by
    congr 1
    refine (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ =>
      sum_const_mul (Finset.univ : Finset Q.G)
        ((C + 2 * A + 1) * (M * N) ^ ε * (M + N))
        (fun g => ∑ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)),
          ‖lam (t * u) * exceptionalColumnMask Q r t g u‖ ^ 2)).trans ?_
    refine (Finset.sum_congr rfl fun r _ =>
      sum_const_mul (exceptionalDivisors F c q)
        ((C + 2 * A + 1) * (M * N) ^ ε * (M + N))
        (fun t => ∑ g : Q.G, ∑ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)),
          ‖lam (t * u) * exceptionalColumnMask Q r t g u‖ ^ 2)).trans ?_
    exact sum_const_mul (exceptionalDivisors F c q)
      ((C + 2 * A + 1) * (M * N) ^ ε * (M + N))
      (fun r => ∑ t ∈ exceptionalDivisors F c q, ∑ g : Q.G,
        ∑ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)),
          ‖lam (t * u) * exceptionalColumnMask Q r t g u‖ ^ 2)
  calc (∑ a ∈ paperShell F c M,
        ‖∑ b ∈ paperShell F c N, lam b * (Q.χ b) a‖ ^ 2)
      ≤ ((exceptionalDivisors F c q).card : ℝ) * (Nat.card Q.G : ℝ) *
          ∑ r ∈ exceptionalDivisors F c q,
            ∑ t ∈ exceptionalDivisors F c q,
              ∑ g : Q.G, exceptionalMaskedShellForm Q q M N lam r t g := hdom
    _ ≤ ((exceptionalDivisors F c q).card : ℝ) * (Nat.card Q.G : ℝ) *
          ∑ r ∈ exceptionalDivisors F c q,
            ∑ t ∈ exceptionalDivisors F c q, ∑ g : Q.G,
              (C + 2 * A + 1) * (M * N) ^ ε * (M + N) *
                ∑ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)),
                  ‖lam (t * u) * exceptionalColumnMask Q r t g u‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hDk
        refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun t ht =>
          Finset.sum_le_sum fun g _ => hP r hr t ht g
    _ = ((exceptionalDivisors F c q).card : ℝ) * (Nat.card Q.G : ℝ) *
          ((C + 2 * A + 1) * (M * N) ^ ε * (M + N) *
            ∑ r ∈ exceptionalDivisors F c q,
              ∑ t ∈ exceptionalDivisors F c q, ∑ g : Q.G,
                ∑ u ∈ paperShell F q (N / (Ideal.absNorm t : ℝ)),
                  ‖lam (t * u) * exceptionalColumnMask Q r t g u‖ ^ 2) := hfactor
    _ ≤ ((exceptionalDivisors F c q).card : ℝ) * (Nat.card Q.G : ℝ) *
          ((C + 2 * A + 1) * (M * N) ^ ε * (M + N) *
            (((exceptionalDivisors F c q).card : ℝ) *
              ∑ b ∈ paperShell F c N, ‖lam b‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsumE hK) hDk
    _ = peelingSharpConstant F c Q q C A * (M * N) ^ ε * (M + N) *
          ∑ b ∈ paperShell F c N, ‖lam b‖ ^ 2 := by
        unfold peelingSharpConstant
        ring

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.FiniteBandAveraging
section






open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.Vendor

private lemma band_incidence (L : ℕ) (t : ℝ) {ι : Type*} (U : Finset ι) (bad : Fin L → ι → Prop)
    (w : ι → ℝ) (db : ∀ i a, Decidable (bad i a)) (hw : ∀ a ∈ U, 0 ≤ w a)
    (hc : ∀ a ∈ U, ((@Finset.filter (Fin L) (fun i => bad i a) (fun i => db i a) Finset.univ).card : ℝ) ≤ t) :
    (∑ i : Fin L, ∑ a ∈ @Finset.filter ι (bad i) (db i) U, w a) ≤ t * ∑ a ∈ U, w a := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  calc
    (∑ a ∈ U, ∑ i : Fin L, if bad i a then w a else 0) =
        ∑ a ∈ U, ((@Finset.filter (Fin L) (fun i => bad i a) (fun i => db i a) Finset.univ).card : ℝ) * w a := by
      congr 1
      ext a
      rw [← Finset.sum_filter]
      simp
    _ ≤ ∑ a ∈ U, t * w a :=
      Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (hc a ha) (hw a ha)
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem finite_band_average
    {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (R : Finset α) (S : Finset β) (T : Finset γ)
    (L : ℕ) (hL : 1 ≤ L)
    (rowGood : Fin L → α → Prop) (colGood : Fin L → β → Prop)
    (f : ∀ i : Fin L,
      {a : α // a ∈ R ∧ rowGood i a} → {a : γ // a ∈ T})
    (u : Fin L → β → ℂ) (A : α → β → ℂ) (H : γ → β → ℂ)
    (hinj : ∀ i, Function.Injective (f i))
    (hphase_le : ∀ i, ∀ b ∈ S, ‖u i b‖ ≤ 1)
    (hphase : ∀ i, ∀ b ∈ S, colGood i b → ‖u i b‖ = 1)
    (htransport : ∀ i, ∀ a : {a : α // a ∈ R ∧ rowGood i a},
      ∀ b ∈ S, colGood i b → H (f i a).val b = u i b * A a.val b)
    (t B B_T : ℝ) (ht : 0 ≤ t) (hB : 0 ≤ B) (hB_T : 0 ≤ B_T)
    (hbad_row : ∀ a ∈ R,
      (((Finset.univ : Finset (Fin L)).filter (fun i => ¬rowGood i a)).card : ℝ) ≤ t)
    (hbad_col : ∀ b ∈ S,
      (((Finset.univ : Finset (Fin L)).filter (fun i => ¬colGood i b)).card : ℝ) ≤ t)
    (hbound : ∀ lam : β → ℂ,
      ∑ a ∈ R, ‖∑ b ∈ S, lam b * A a b‖ ^ 2 ≤
        B * (∑ b ∈ S, ‖lam b‖ ^ 2))
    (htarget : ∀ lam : β → ℂ,
      ∑ a ∈ T, ‖∑ b ∈ S, lam b * H a b‖ ^ 2 ≤
        B_T * (∑ b ∈ S, ‖lam b‖ ^ 2)) :
    (∀ lam : β → ℂ,
      ∑ a ∈ R, ‖∑ b ∈ S, lam b * A a b‖ ^ 2 ≤
        (2 * B_T + 3 * (t / (L : ℝ)) * B) * (∑ b ∈ S, ‖lam b‖ ^ 2)) ∧
    (IsLeast {C : ℝ | 0 ≤ C ∧ ∀ lam : β → ℂ,
      ∑ a ∈ R, ‖∑ b ∈ S, lam b * A a b‖ ^ 2 ≤
        C * (∑ b ∈ S, ‖lam b‖ ^ 2)} B →
      6 * t ≤ (L : ℝ) → B ≤ 4 * B_T) := by
  classical
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hresult : ∀ lam : β → ℂ,
      ∑ a ∈ R, ‖∑ b ∈ S, lam b * A a b‖ ^ 2 ≤
        (2 * B_T + 3 * (t / (L : ℝ)) * B) * (∑ b ∈ S, ‖lam b‖ ^ 2) := by
    intro lam
    have hsingle (i : Fin L) :
        ∑ a ∈ R, ‖∑ b ∈ S, lam b * A a b‖ ^ 2 ≤
          (∑ a ∈ R with ¬rowGood i a, ‖∑ b ∈ S, lam b * A a b‖ ^ 2) +
          2 * B_T * (∑ b ∈ S, ‖lam b‖ ^ 2) +
          2 * B * (∑ b ∈ S with ¬colGood i b, ‖lam b‖ ^ 2) := by
      let extend (v : S → ℂ) : β → ℂ := fun b => if hb : b ∈ S then v ⟨b, hb⟩ else 0
      have hsum (v : S → ℂ) (K : β → ℂ) :
          (∑ b : S, v b * K b.val) = ∑ b ∈ S, extend v b * K b := by
        rw [← Finset.sum_coe_sort S]
        apply Finset.sum_congr rfl
        intro b _
        simp [extend, b.property]
      have henergy (v : S → ℂ) :
          (∑ b : S, ‖v b‖ ^ 2) = ∑ b ∈ S, ‖extend v b‖ ^ 2 := by
        rw [← Finset.sum_coe_sort S]
        apply Finset.sum_congr rfl
        intro b _
        simp [extend, b.property]
      have hA (v : S → ℂ) :
          (∑ a : R, ‖∑ b : S, v b * A a.val b.val‖ ^ 2) ≤ B * ∑ b : S, ‖v b‖ ^ 2 := by
        simp_rw [hsum]
        rw [Finset.sum_coe_sort R (fun a => ‖∑ b ∈ S, extend v b * A a b‖ ^ 2), henergy]
        exact hbound (extend v)
      have hH (v : S → ℂ) :
          (∑ a : T, ‖∑ b : S, v b * H a.val b.val‖ ^ 2) ≤ B_T * ∑ b : S, ‖v b‖ ^ 2 := by
        simp_rw [hsum]
        rw [Finset.sum_coe_sort T (fun a => ‖∑ b ∈ S, extend v b * H a b‖ ^ 2), henergy]
        exact htarget (extend v)
      let f' : {a : R // a ∈ Finset.univ ∧ ¬¬rowGood i a.val} → T :=
        fun a => f i ⟨a.val.val, a.val.property, not_not.mp a.property.2⟩
      have hf' : Function.Injective f' := by
        intro a b hab
        have he := hinj i hab
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun z : {a : α // a ∈ R ∧ rowGood i a} => z.val) he
      have htr (a : {a : R // a ∈ Finset.univ ∧ ¬¬rowGood i a.val}) (b : S)
          (hb : ¬¬colGood i b.val) :
          A a.val.val b.val = (starRingEnd ℂ) (u i b.val) * H (f' a).val b.val := by
        rw [htransport i ⟨a.val.val, a.val.property, not_not.mp a.property.2⟩
          b.val b.property (not_not.mp hb)]
        have hp : (starRingEnd ℂ) (u i b.val) * u i b.val = 1 := by
          rw [Complex.conj_mul', hphase i b.val b.property (not_not.mp hb)]
          simp
        dsimp [f']
        rw [← mul_assoc, hp, one_mul]
      have hh := exponent_finite_prime_transfer
        (fun (a : R) (b : S) => A a.val b.val)
        (fun (a : T) (b : S) => H a.val b.val) Finset.univ
        (fun a : R => ¬rowGood i a.val) (fun b : S => ¬colGood i b.val)
        (fun b : S => (starRingEnd ℂ) (u i b.val))
        (fun b => by simpa using hphase_le i b.val b.property)
        f' hf' htr B B_T hB hB_T hA hH (fun b : S => lam b.val)
      simp_rw [Finset.sum_filter] at hh ⊢
      have hsums (K : β → ℂ) : (∑ b : S, lam b.val * K b.val) =
          ∑ b ∈ S, lam b * K b := Finset.sum_coe_sort S (fun b => lam b * K b)
      simp_rw [hsums] at hh
      rw [Finset.sum_coe_sort R (fun a => ‖∑ b ∈ S, lam b * A a b‖ ^ 2),
        Finset.sum_coe_sort R (fun a => if ¬rowGood i a then ‖∑ b ∈ S, lam b * A a b‖ ^ 2 else 0),
        Finset.sum_coe_sort S (fun b => ‖lam b‖ ^ 2),
        Finset.sum_coe_sort S (fun b => if ¬colGood i b then ‖lam b‖ ^ 2 else 0)] at hh
      exact hh
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin L))) => hsingle i)
    have hr := band_incidence L t R (fun i a => ¬rowGood i a)
      (fun a => ‖∑ b ∈ S, lam b * A a b‖ ^ 2) (fun i a => inferInstance) (fun _ _ => sq_nonneg _) (by intro a ha; simpa using hbad_row a ha)
    have hc := band_incidence L t S (fun i b => ¬colGood i b)
      (fun b => ‖lam b‖ ^ 2) (fun i b => inferInstance) (fun _ _ => sq_nonneg _) (by intro b hb; simpa using hbad_col b hb)
    have he : 0 ≤ ∑ b ∈ S, ‖lam b‖ ^ 2 := by positivity
    have hb := hbound lam
    have hsum : (L : ℝ) * (∑ a ∈ R, ‖∑ b ∈ S, lam b * A a b‖ ^ 2) ≤
        2 * (L : ℝ) * B_T * (∑ b ∈ S, ‖lam b‖ ^ 2) +
        3 * t * B * (∑ b ∈ S, ‖lam b‖ ^ 2) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hs
      have hr' := hr.trans (mul_le_mul_of_nonneg_left hb ht)
      have hc' := mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hB)
      calc
        _ ≤ t * (B * (∑ b ∈ S, ‖lam b‖ ^ (2:ℕ))) + (L : ℝ) * (2 * B_T * (∑ b ∈ S, ‖lam b‖ ^ (2:ℕ))) + 2 * B * (t * (∑ b ∈ S, ‖lam b‖ ^ (2:ℕ))) :=
          hs.trans (add_le_add (add_le_add hr' le_rfl) hc')
        _ = _ := by ring
    apply (mul_le_mul_iff_right₀ hLpos).mp
    calc
      _ ≤ 2 * (L : ℝ) * B_T * (∑ b ∈ S, ‖lam b‖ ^ 2) +
          3 * t * B * (∑ b ∈ S, ‖lam b‖ ^ 2) := hsum
      _ = _ := by field_simp <;> ring
  refine ⟨hresult, ?_⟩
  intro hleast hlarge
  have hcoef : 0 ≤ 2 * B_T + 3 * (t / (L : ℝ)) * B := by positivity
  have hb := hleast.2 ⟨hcoef, hresult⟩
  have hratio : 3 * (t / (L : ℝ)) ≤ (1 / 2 : ℝ) := by
    rw [show 3 * (t / (L : ℝ)) = (3 * t) / L by ring]
    exact (div_le_iff₀ hLpos).mpr (by linarith)
  have hm := mul_le_mul_of_nonneg_right hratio hB
  linarith

end DedekindZetaZeroFree.LargeSieve.Vendor

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.RationalPrimeInflationAndDyadicTransport
section










section

namespace DedekindZetaZeroFree.LargeSieve.Sieve.RationalBandInflation

open scoped NumberField Classical

set_option maxHeartbeats 800000 in

theorem arithmetic_band_data (F : Type) [Field F] [NumberField F]
    (q : Ideal (𝓞 F)) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (M N V : ℝ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hV : M ≤ V) :
    let d : ℕ := Module.finrank ℚ F
    let H : ℝ := max 2 (max ((NumberField.discr F).natAbs : ℝ)
      (Ideal.absNorm q : ℝ))
    let L : ℕ := Nat.ceil (6 * (d : ℝ) / δ) + 1
    let J : ℕ := L * d
    let Y : ℝ := H ^ d * V * (2 * M * N) ^ δ
    0 ≤ (d : ℝ) / δ ∧ 1 ≤ L ∧ 6 * ((d : ℝ) / δ) ≤ (L : ℝ) ∧
      0 < Y ∧ ∃ p : Fin L → ℕ, Function.Injective p ∧
        (∀ i, (p i).Prime ∧
          max (NumberField.discr F).natAbs (Ideal.absNorm q) < p i) ∧
        (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 2 * M * N →
          (((Finset.univ : Finset (Fin L)).filter (fun i => p i ∣ n)).card : ℝ)
            ≤ (d : ℝ) / δ) ∧
        (∀ i (a : Ideal (𝓞 F)), M < (Ideal.absNorm a : ℝ) →
          (Ideal.absNorm a : ℝ) ≤ 2 * M →
          Y < (Ideal.absNorm (a * rationalPrincipalIdeal F (p i)) : ℝ) ∧
          (Ideal.absNorm (a * rationalPrincipalIdeal F (p i)) : ℝ) ≤
            (2 : ℝ) ^ (J + 1) * Y) := by
  dsimp
  set d : ℕ := Module.finrank ℚ F
  set H : ℝ := max 2 (max ((NumberField.discr F).natAbs : ℝ)
    (Ideal.absNorm q : ℝ))
  set L : ℕ := Nat.ceil (6 * (d : ℝ) / δ) + 1
  set J : ℕ := L * d
  set Z : ℝ := 2 * M * N
  set Y : ℝ := H ^ d * V * Z ^ δ
  have hd : 0 < d := Module.finrank_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hH : 2 ≤ H := le_max_left _ _
  have hHpos : 0 < H := by linarith
  have hZ : 2 ≤ Z := by dsimp [Z]; nlinarith
  have hZpos : 0 < Z := by linarith
  have hMpos : 0 < M := by linarith
  have hVpos : 0 < V := by linarith
  have hVM : 1 ≤ V / M := (one_le_div hMpos).mpr hV
  have hVMpos : 0 < V / M := by linarith
  have hδd : 0 < δ / (d : ℝ) := div_pos hδ hdR
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hceil : 6 * ((d : ℝ) / δ) ≤ (L : ℝ) := by
    calc
      6 * ((d : ℝ) / δ) = 6 * (d : ℝ) / δ := by ring
      _ ≤ (Nat.ceil (6 * (d : ℝ) / δ) : ℝ) := Nat.le_ceil _
      _ ≤ (L : ℝ) := by dsimp [L]; push_cast; linarith
  have hY : 0 < Y := by dsimp [Y]; positivity
  let x : ℝ := H * (V / M) ^ (1 / (d : ℝ)) * Z ^ (δ / (d : ℝ))
  have hpowVM : ((V / M) ^ (1 / (d : ℝ))) ^ d = V / M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hVMpos)]
    have hh : (1 / (d : ℝ)) * (d : ℝ) = 1 := by field_simp
    rw [hh, Real.rpow_one]
  have hpowZ : (Z ^ (δ / (d : ℝ))) ^ d = Z ^ δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZpos.le]
    congr 1
    field_simp
  have hxpow : x ^ d = Y / M := by
    dsimp [x, Y]
    rw [mul_pow, mul_pow, hpowVM, hpowZ]
    field_simp
  have hVM1 : 1 ≤ (V / M) ^ (1 / (d : ℝ)) :=
    Real.one_le_rpow hVM (by positivity)
  have hZ1 : 1 ≤ Z ^ (δ / (d : ℝ)) := Real.one_le_rpow (by linarith) hδd.le
  have hxgeH : H ≤ x := by dsimp [x]; nlinarith [mul_nonneg (sub_nonneg.mpr hVM1) (sub_nonneg.mpr hZ1)]
  have hxZ : Z ^ (δ / (d : ℝ)) ≤ x := by
    dsimp [x]
    have hprod : 1 ≤ H * (V / M) ^ (1 / (d : ℝ)) := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hprod) (le_trans (by norm_num) hZ1)]
  obtain ⟨p, hinj, hp⟩ := exists_rationalBertrand_sequence x (by linarith) L hL
  refine ⟨div_nonneg hdR.le hδ.le, hL, hceil, hY, p, hinj, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(hp i).1, ?_⟩
    have hbound : (max (NumberField.discr F).natAbs (Ideal.absNorm q) : ℝ) ≤ H := by
      dsimp [H]
      simpa only [Nat.cast_max] using
        (le_max_right (2 : ℝ) (max ((NumberField.discr F).natAbs : ℝ) (Ideal.absNorm q : ℝ)))
    have hpgt : x < (p i : ℝ) := by
      have hpow : (1 : ℝ) ≤ 2 ^ (i : ℕ) := one_le_pow₀ (by norm_num)
      nlinarith [(hp i).2.1]
    exact_mod_cast (lt_of_le_of_lt (le_trans hbound hxgeH) hpgt)
  · intro n hn hnZ
    apply rationalPrime_divisor_incidence Finset.univ p (fun _ _ _ _ h => hinj h)
      Z (d : ℝ) δ hZ hd1 hδ
    · intro i _
      refine ⟨(hp i).1, ?_⟩
      have hpow : (1 : ℝ) ≤ 2 ^ (i : ℕ) := one_le_pow₀ (by norm_num)
      have : x < (p i : ℝ) := by nlinarith [(hp i).2.1]
      exact lt_of_le_of_lt hxZ this
    · exact hn
    · exact hnZ
  · intro i a ha ha2
    have hpgt : x < (p i : ℝ) := by
      have hh : (1 : ℝ) ≤ 2 ^ (i : ℕ) := one_le_pow₀ (by norm_num)
      nlinarith [(hp i).2.1]
    have hpn : x ^ d < (p i : ℝ) ^ d := pow_lt_pow_left₀ hpgt (by linarith) hd.ne'
    have hpn_le : (p i : ℝ) ^ d ≤ (2 : ℝ) ^ J * x ^ d := by
      have hstep : (p i : ℝ) ^ d ≤ ((2 : ℝ) ^ ((i : ℕ) + 1) * x) ^ d :=
        (pow_le_pow_left₀ (by positivity) (hp i).2.2 d)
      have hindex : ((i : ℕ) + 1) * d ≤ J := by
        dsimp [J]
        exact Nat.mul_le_mul_right d (by omega)
      have htwo : (2 : ℝ) ^ (((i : ℕ) + 1) * d) ≤ 2 ^ J :=
        pow_le_pow_right₀ (by norm_num) hindex
      rw [mul_pow, ← pow_mul] at hstep
      exact le_trans hstep (mul_le_mul_of_nonneg_right htwo (by positivity))
    have hnorm : (Ideal.absNorm (a * rationalPrincipalIdeal F (p i)) : ℝ) =
        (Ideal.absNorm a : ℝ) * (p i : ℝ) ^ d := by
      rw [map_mul, rationalPrincipalIdeal_absNorm F (hp i).1]
      simp only [Nat.cast_mul, Nat.cast_pow, d]
    have hppos : 0 < (p i : ℝ) := by exact_mod_cast (hp i).1.pos
    rw [hnorm]
    constructor
    · rw [hxpow] at hpn
      have : M * (Y / M) = Y := by field_simp
      nlinarith [mul_pos (sub_pos.mpr ha) (by positivity : 0 < (p i : ℝ) ^ d)]
    · have h2J : 0 ≤ (2 : ℝ) ^ J := by positivity
      have hfactor : (2 : ℝ) ^ (J + 1) = 2 * 2 ^ J := by rw [pow_succ]; ring
      rw [hfactor, hxpow] at *
      have heq : M * (Y / M) = Y := by field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr ha2) (by positivity : 0 ≤ (p i : ℝ) ^ d),
        mul_nonneg (sub_nonneg.mpr hpn_le) (by linarith : 0 ≤ M)]

end DedekindZetaZeroFree.LargeSieve.Sieve.RationalBandInflation

end

section

namespace DedekindZetaZeroFree.LargeSieve.Sieve.RationalBandInflation

open scoped NumberField Classical

noncomputable def bandRows (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Y : ℝ) (J : ℕ) : Finset (Ideal (𝓞 F)) :=
  (Finset.range (J + 1)).biUnion (fun j => paperShell F c ((2 : ℝ) ^ j * Y))

private theorem pairwiseDisjoint_bandShells (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Y : ℝ) (hY : 0 < Y) (J : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range (J + 1)) : Set ℕ)
      (fun j => paperShell F c ((2 : ℝ) ^ j * Y)) := by
  intro i _ j _ hij
  change Disjoint (paperShell F c ((2 : ℝ) ^ i * Y)) (paperShell F c ((2 : ℝ) ^ j * Y))
  rw [Finset.disjoint_left]
  intro a hia hja
  obtain ⟨-, -, hi1, hi2⟩ := (mem_paperShell F c ((2 : ℝ) ^ i * Y) a).mp hia
  obtain ⟨-, -, hj1, hj2⟩ := (mem_paperShell F c ((2 : ℝ) ^ j * Y) a).mp hja
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hp : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul : (2 : ℝ) ^ (i + 1) * Y ≤ (2 : ℝ) ^ j * Y :=
      mul_le_mul_of_nonneg_right hp (le_of_lt hY)
    have hi2' : (Ideal.absNorm a : ℝ) ≤ (2 : ℝ) ^ (i + 1) * Y := by
      have h : (2 : ℝ) ^ (i + 1) * Y = 2 * ((2 : ℝ) ^ i * Y) := by
        rw [pow_succ]; ring
      rw [h]; exact hi2
    linarith
  · have hp : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul : (2 : ℝ) ^ (j + 1) * Y ≤ (2 : ℝ) ^ i * Y :=
      mul_le_mul_of_nonneg_right hp (le_of_lt hY)
    have hj2' : (Ideal.absNorm a : ℝ) ≤ (2 : ℝ) ^ (j + 1) * Y := by
      have h : (2 : ℝ) ^ (j + 1) * Y = 2 * ((2 : ℝ) ^ j * Y) := by
        rw [pow_succ]; ring
      rw [h]; exact hj2
    linarith

theorem dyadic_band_aggregation (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (Y : ℝ) (hY : 0 < Y) (J : ℕ) (N : ℝ) :
    (∀ a : Ideal (𝓞 F), Squarefree a → a ⊔ c = ⊤ →
      Y < (Ideal.absNorm a : ℝ) →
      (Ideal.absNorm a : ℝ) ≤ (2 : ℝ) ^ (J + 1) * Y →
      a ∈ bandRows F c Y J) ∧
    0 ≤ (∑ j ∈ Finset.range (J + 1), B1 F c Q ((2 : ℝ) ^ j * Y) N) ∧
    (∀ lam : Ideal (𝓞 F) → ℂ,
      ∑ a ∈ bandRows F c Y J, ‖rowSum Q N lam a‖ ^ 2 ≤
        (∑ j ∈ Finset.range (J + 1), B1 F c Q ((2 : ℝ) ^ j * Y) N) *
          energy F c N lam) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  ·
    intro a hsf hcop hlo hhi
    have hex : ∃ k : ℕ, (Ideal.absNorm a : ℝ) ≤ (2 : ℝ) ^ (k + 1) * Y := ⟨J, hhi⟩
    have hjle : Nat.find hex ≤ J := Nat.find_min' hex hhi
    have hspec : (Ideal.absNorm a : ℝ) ≤ (2 : ℝ) ^ (Nat.find hex + 1) * Y :=
      Nat.find_spec hex
    have hlow : (2 : ℝ) ^ Nat.find hex * Y < (Ideal.absNorm a : ℝ) := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
      · rw [h0, pow_zero, one_mul]; exact hlo
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        have hmin : ¬ ((Ideal.absNorm a : ℝ) ≤ (2 : ℝ) ^ (k + 1) * Y) :=
          Nat.find_min hex (by omega)
        rw [hk]
        exact lt_of_not_ge hmin
    have hup : (Ideal.absNorm a : ℝ) ≤ 2 * ((2 : ℝ) ^ Nat.find hex * Y) := by
      have h : (2 : ℝ) ^ (Nat.find hex + 1) * Y = 2 * ((2 : ℝ) ^ Nat.find hex * Y) := by
        rw [pow_succ]; ring
      rw [h] at hspec
      exact hspec
    show a ∈ (Finset.range (J + 1)).biUnion (fun j => paperShell F c ((2 : ℝ) ^ j * Y))
    refine Finset.mem_biUnion.mpr ⟨Nat.find hex, ?_, ?_⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hjle)
    · exact (mem_paperShell F c ((2 : ℝ) ^ Nat.find hex * Y) a).mpr
        ⟨hsf, hcop, hlow, hup⟩
  · exact Finset.sum_nonneg fun j _ => B1_nonneg Q ((2 : ℝ) ^ j * Y) N
  ·
    intro lam
    have hdisj := pairwiseDisjoint_bandShells F c Y hY J
    have hsplit : (∑ a ∈ bandRows F c Y J, ‖rowSum Q N lam a‖ ^ 2) =
        ∑ j ∈ Finset.range (J + 1), Q1 F c Q ((2 : ℝ) ^ j * Y) N lam := by
      rw [bandRows, Finset.sum_biUnion hdisj]
      rfl
    calc ∑ a ∈ bandRows F c Y J, ‖rowSum Q N lam a‖ ^ 2
        = ∑ j ∈ Finset.range (J + 1), Q1 F c Q ((2 : ℝ) ^ j * Y) N lam := hsplit
      _ ≤ ∑ j ∈ Finset.range (J + 1),
            B1 F c Q ((2 : ℝ) ^ j * Y) N * energy F c N lam :=
          Finset.sum_le_sum fun j _ => Q1_le_B1_mul_energy Q ((2 : ℝ) ^ j * Y) N lam
      _ = (∑ j ∈ Finset.range (J + 1), B1 F c Q ((2 : ℝ) ^ j * Y) N) *
            energy F c N lam := (Finset.sum_mul ..).symm

end DedekindZetaZeroFree.LargeSieve.Sieve.RationalBandInflation

end

section

namespace DedekindZetaZeroFree.LargeSieve.Sieve.RationalBandInflation

open scoped NumberField Classical

theorem rational_row_transport (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) (hcq : c ∣ q)
    (hcond : ∀ b : Ideal (𝓞 F), Squarefree b → b ⊔ c = ⊤ →
      Q.cond b ∣ b * q)
    (p : ℕ) (hp : p.Prime)
    (hlarge : max (NumberField.discr F).natAbs (Ideal.absNorm q) < p)
    (M N : ℝ) :
    Function.Injective (fun a : Ideal (𝓞 F) => a * rationalPrincipalIdeal F p) ∧
      (∀ a ∈ paperShell F c M, ¬p ∣ Ideal.absNorm a →
        Squarefree (a * rationalPrincipalIdeal F p) ∧
          (a * rationalPrincipalIdeal F p) ⊔ c = ⊤) ∧
      (∀ b ∈ paperShell F c N, ‖(Q.χ b) (rationalPrincipalIdeal F p)‖ ≤ 1) ∧
      (∀ b ∈ paperShell F c N, ¬p ∣ Ideal.absNorm b →
        ‖(Q.χ b) (rationalPrincipalIdeal F p)‖ = 1) ∧
      (∀ a b : Ideal (𝓞 F),
        (Q.χ b) (a * rationalPrincipalIdeal F p) =
          (Q.χ b) (rationalPrincipalIdeal F p) * (Q.χ b) a) := by
  classical
  set P : Ideal (𝓞 F) := rationalPrincipalIdeal F p with hPdef
  have hPne : P ≠ ⊥ := by
    rw [hPdef]; exact rationalPrincipalIdeal_ne_bot F hp
  have hsqP : Squarefree P := by
    rw [hPdef]
    exact (rationalPrincipalIdeal_squarefree_coprime F hp q hq hlarge).1
  have hqpos : 0 < Ideal.absNorm q := by
    rw [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]; exact hq
  have hpq : ¬ p ∣ Ideal.absNorm q := by
    intro h
    have h1 : p ≤ Ideal.absNorm q := Nat.le_of_dvd hqpos h
    have h2 := le_max_right (NumberField.discr F).natAbs (Ideal.absNorm q)
    omega
  have hcne : c ≠ ⊥ := by
    intro hc
    obtain ⟨d, hd⟩ := hcq
    exact hq (by rw [hd, hc]; simp)
  have hcpos : 0 < Ideal.absNorm c := by
    rw [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]; exact hcne
  have hcq_le : q ≤ c := Ideal.dvd_iff_le.mp hcq
  have habsc_dvd : Ideal.absNorm c ∣ Ideal.absNorm q :=
    Ideal.absNorm_dvd_absNorm_of_le hcq_le
  have hpc : ¬ p ∣ Ideal.absNorm c := by
    intro h
    have h1 : p ≤ Ideal.absNorm c := Nat.le_of_dvd hcpos h
    have h2 : Ideal.absNorm c ≤ Ideal.absNorm q := Nat.le_of_dvd hqpos habsc_dvd
    have h3 := le_max_right (NumberField.discr F).natAbs (Ideal.absNorm q)
    omega
  have hPsupc : P ⊔ c = ⊤ := by
    rw [hPdef]
    exact rationalPrincipalIdeal_sup_eq_top F hp c hcne hpc
  have hPsup_of : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → ¬ p ∣ Ideal.absNorm I → P ⊔ I = ⊤ := by
    intro I hI h
    rw [hPdef]
    exact rationalPrincipalIdeal_sup_eq_top F hp I hI h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a a' haa
    exact mul_right_cancel₀ hPne haa
  · intro a ha hpa
    rw [mem_paperShell] at ha
    obtain ⟨hsqa, hac, -, -⟩ := ha
    have hane : a ≠ ⊥ := hsqa.ne_zero
    have hsupaP : a ⊔ P = ⊤ := by
      rw [sup_comm]; exact hPsup_of a hane hpa
    have hrel : IsRelPrime a P := by
      intro d hda hdP
      have hdt : d ∣ (⊤ : Ideal (𝓞 F)) := by
        rw [← hsupaP]
        exact Ideal.dvd_iff_le.mpr
          (sup_le (Ideal.dvd_iff_le.mp hda) (Ideal.dvd_iff_le.mp hdP))
      have hdtop : d = ⊤ := le_antisymm le_top (Ideal.dvd_iff_le.mp hdt)
      exact Ideal.isUnit_iff.mpr hdtop
    have hsq : Squarefree (a * P) :=
      squarefree_mul_iff.mpr ⟨hrel, hsqa, hsqP⟩
    have hcop : IsCoprime (a * P) c :=
      IsCoprime.mul_left (Ideal.isCoprime_iff_sup_eq.mpr hac)
        (Ideal.isCoprime_iff_sup_eq.mpr hPsupc)
    exact ⟨hsq, Ideal.isCoprime_iff_sup_eq.mp hcop⟩
  · intro b hb
    rw [mem_paperShell] at hb
    obtain ⟨hsqb, hbc, -, -⟩ := hb
    set z : ℂ := (Q.χ b) P with hzdef
    have hquad : z ^ 3 = z := Q.quadratic b P hsqb hbc
    have hfac : z * (z - 1) * (z + 1) = 0 := by linear_combination hquad
    rcases mul_eq_zero.mp hfac with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · rw [h']; simp
      · have : z = 1 := sub_eq_zero.mp h'
        rw [this]; simp
    · have : z = -1 := add_eq_zero_iff_eq_neg.mp h
      rw [this]; simp
  · intro b hb hpb
    rw [mem_paperShell] at hb
    obtain ⟨hsqb, hbc, -, -⟩ := hb
    have hcondne : Q.cond b ≠ ⊥ := (Q.primitive b hsqb hbc).1
    have hdvd : Q.cond b ∣ b * q := hcond b hsqb hbc
    have habs : Ideal.absNorm (Q.cond b) ∣ Ideal.absNorm b * Ideal.absNorm q := by
      have h := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdvd)
      rwa [map_mul Ideal.absNorm b q] at h
    have hpcond : ¬ p ∣ Ideal.absNorm (Q.cond b) := by
      intro h
      rcases hp.dvd_mul.mp (h.trans habs) with h3 | h3
      · exact hpb h3
      · exact hpq h3
    have hsup : P ⊔ Q.cond b = ⊤ := hPsup_of (Q.cond b) hcondne hpcond
    set z : ℂ := (Q.χ b) P with hzdef
    have hz0 : z ≠ 0 := by
      intro hz
      rcases ((Q.χ b).eq_zero_iff' P).mp hz with hbot | hnot
      · exact hPne hbot
      · exact hnot hsup
    have hquad : z ^ 3 = z := Q.quadratic b P hsqb hbc
    have hz2 : z * z = 1 := by
      have h3 : z * (z * z) = z * 1 := by
        calc z * (z * z) = z ^ 3 := by ring
          _ = z := hquad
          _ = z * 1 := by ring
      exact mul_left_cancel₀ hz0 h3
    rcases mul_self_eq_one_iff.mp hz2 with h | h
    · rw [h]; simp
    · rw [h]; simp
  · intro a b
    rw [(Q.χ b).map_mul' a P]
    ring

end DedekindZetaZeroFree.LargeSieve.Sieve.RationalBandInflation

end

section

namespace DedekindZetaZeroFree.LargeSieve.Sieve.RationalBandInflation

open scoped NumberField Classical

theorem B1_isLeast_quadratic_bound (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (M N : ℝ) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ lam : Ideal (𝓞 F) → ℂ,
      Q1 F c Q M N lam ≤ C * energy F c N lam} (B1 F c Q M N) := by
  constructor
  · exact ⟨B1_nonneg Q M N, fun lam => Q1_le_B1_mul_energy Q M N lam⟩
  · rintro C ⟨hC0, hC⟩
    refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro x (hx | ⟨lam, hlam, rfl⟩)
    · have hx0 : x = 0 := by simpa using hx
      rw [hx0]
      exact hC0
    · calc
        Q1 F c Q M N lam ≤ C * energy F c N lam := hC lam
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hlam hC0
        _ = C := mul_one C

end DedekindZetaZeroFree.LargeSieve.Sieve.RationalBandInflation

end

section

namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

theorem rational_band_inflation (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (hc : c ≠ ⊥)
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) (hcq : c ∣ q)
    (hcond : ∀ b : Ideal (𝓞 F), Squarefree b → b ⊔ c = ⊤ →
      Q.cond b ∣ b * q)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (M N V : ℝ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hV : M ≤ V) :
    let d : ℕ := Module.finrank ℚ F
    let H : ℝ := max 2 (max ((NumberField.discr F).natAbs : ℝ)
      (Ideal.absNorm q : ℝ))
    let A : ℝ := H ^ d
    let L : ℕ := Nat.ceil (6 * (d : ℝ) / δ) + 1
    let J : ℕ := L * d
    let Y : ℝ := A * V * (2 * M * N) ^ δ
    B1 F c Q M N ≤
      4 * ∑ j ∈ Finset.range (J + 1), B1 F c Q ((2 : ℝ) ^ j * Y) N := by
  classical
  let d : ℕ := Module.finrank ℚ F
  let H : ℝ := max 2 (max ((NumberField.discr F).natAbs : ℝ)
    (Ideal.absNorm q : ℝ))
  let L : ℕ := Nat.ceil (6 * (d : ℝ) / δ) + 1
  let J : ℕ := L * d
  let Y : ℝ := H ^ d * V * (2 * M * N) ^ δ
  change B1 F c Q M N ≤
    4 * ∑ j ∈ Finset.range (J + 1), B1 F c Q ((2 : ℝ) ^ j * Y) N
  obtain ⟨ht, hL, habsorb, hY, p, hinjp, hprime, hinc, hnorm⟩ :=
    RationalBandInflation.arithmetic_band_data F q δ hδ hδ1 M N V hM hN hV
  let R := paperShell F c M
  let S := paperShell F c N
  let T := RationalBandInflation.bandRows F c Y J
  let rowGood : Fin L → Ideal (𝓞 F) → Prop := fun i a => ¬p i ∣ Ideal.absNorm a
  let colGood : Fin L → Ideal (𝓞 F) → Prop := fun i b => ¬p i ∣ Ideal.absNorm b
  let P : Fin L → Ideal (𝓞 F) := fun i => rationalPrincipalIdeal F (p i)
  have htransport := fun i : Fin L =>
    RationalBandInflation.rational_row_transport F c Q q hq hcq hcond
      (p i) (hprime i).1 (hprime i).2 M N
  obtain ⟨hcover, hBT, htarget⟩ :=
    RationalBandInflation.dyadic_band_aggregation F c Q Y hY J N
  let f : ∀ i : Fin L, {a : Ideal (𝓞 F) // a ∈ R ∧ rowGood i a} →
      {a : Ideal (𝓞 F) // a ∈ T} := fun i a =>
    ⟨a.val * P i, by
      obtain ⟨hsf, hcop⟩ := (htransport i).2.1 a.val a.property.1 a.property.2
      obtain ⟨-, -, hlo, hhi⟩ := (mem_paperShell F c M a.val).mp a.property.1
      obtain ⟨hlo', hhi'⟩ := hnorm i a.val hlo hhi
      exact hcover (a.val * P i) hsf hcop hlo' hhi'⟩
  have hf : ∀ i, Function.Injective (f i) := by
    intro i a a' haa
    apply Subtype.ext
    apply (htransport i).1
    exact congrArg Subtype.val haa
  have hrowbad : ∀ a ∈ R,
      (((Finset.univ : Finset (Fin L)).filter (fun i => ¬rowGood i a)).card : ℝ)
        ≤ (d : ℝ) / δ := by
    intro a ha
    obtain ⟨-, -, hlo, hhi⟩ := (mem_paperShell F c M a).mp ha
    have hn : (1 : ℝ) ≤ (Ideal.absNorm a : ℝ) := by linarith
    have hnZ : (Ideal.absNorm a : ℝ) ≤ 2 * M * N := by nlinarith
    simpa only [rowGood, not_not] using hinc (Ideal.absNorm a) (by exact_mod_cast hn) hnZ
  have hcolbad : ∀ b ∈ S,
      (((Finset.univ : Finset (Fin L)).filter (fun i => ¬colGood i b)).card : ℝ)
        ≤ (d : ℝ) / δ := by
    intro b hb
    obtain ⟨-, -, hlo, hhi⟩ := (mem_paperShell F c N b).mp hb
    have hn : (1 : ℝ) ≤ (Ideal.absNorm b : ℝ) := by linarith
    have hnZ : (Ideal.absNorm b : ℝ) ≤ 2 * M * N := by nlinarith
    simpa only [colGood, not_not] using hinc (Ideal.absNorm b) (by exact_mod_cast hn) hnZ
  have hleast := RationalBandInflation.B1_isLeast_quadratic_bound F c Q M N
  have hleast' : IsLeast {C : ℝ | 0 ≤ C ∧ ∀ lam : Ideal (𝓞 F) → ℂ,
      ∑ a ∈ R, ‖∑ b ∈ S, lam b * (Q.χ b) a‖ ^ 2 ≤
        C * (∑ b ∈ S, ‖lam b‖ ^ 2)} (B1 F c Q M N) := by
    simpa only [Q1, rowSum, energy] using hleast
  apply (DedekindZetaZeroFree.LargeSieve.Vendor.finite_band_average R S T L hL rowGood colGood f
    (fun i b => (Q.χ b) (P i)) (fun a b => (Q.χ b) a) (fun a b => (Q.χ b) a)
    hf
    (by intro i b hb; exact (htransport i).2.2.1 b hb)
    (by intro i b hb hgood; exact (htransport i).2.2.2.1 b hb hgood)
    (by intro i a b hb hgood; exact (htransport i).2.2.2.2 a.val b)
    ((d : ℝ) / δ) (B1 F c Q M N)
    (∑ j ∈ Finset.range (J + 1), B1 F c Q ((2 : ℝ) ^ j * Y) N)
    ht hleast'.1.1 hBT (by intro a ha; simpa only [rowGood, not_not] using hrowbad a ha)
    (by intro b hb; simpa only [colGood, not_not] using hcolbad b hb) hleast'.1.2
    (by simpa only [rowSum, energy] using htarget)).2 hleast' habsorb

theorem B1_bottom_eq_zero (F : Type) [Field F] [NumberField F]
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F ⊥)
    (M N : ℝ) (hM : 1 ≤ M) : B1 F ⊥ Q M N = 0 := by

  have hMshell : paperShell F ⊥ M = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro I hI
    rw [mem_paperShell] at hI
    obtain ⟨-, htop, hlt, -⟩ := hI
    have hItop : I = ⊤ := by simpa using htop
    rw [hItop, Ideal.absNorm_top] at hlt
    push_cast at hlt
    linarith
  have hQ1 : ∀ lam : Ideal (𝓞 F) → ℂ, Q1 F ⊥ Q M N lam = 0 := by
    intro lam
    simp [Q1, hMshell]
  rw [B1]
  have hset : ({0} ∪ {x : ℝ | ∃ lam : Ideal (𝓞 F) → ℂ,
      energy F ⊥ N lam ≤ 1 ∧ x = Q1 F ⊥ Q M N lam}) = {0} := by
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq]
    constructor
    · rintro (h | ⟨lam, -, rfl⟩)
      · exact h
      · exact hQ1 lam
    · intro hx; exact Or.inl hx
  rw [hset, csSup_singleton]

end DedekindZetaZeroFree.LargeSieve.Sieve

end

end
