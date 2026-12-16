-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0394
public import DZ436.P0422
public import DZ436.P0397
public import DZ436.P0404

@[expose] public section

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.NormalizedShellTranspose
section











namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

private lemma transpose_partition {A : Type*} [DecidableEq A]
    (R : Finset A) (blocks : ℕ → Finset A) (P : Finset ℕ) (U : Finset A)
    (hU : P.biUnion blocks = U) (hR : R ⊆ U) :
    R = P.biUnion (fun i => R ∩ blocks i) := by
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_inter]
  constructor
  · intro ha
    have := hR ha
    rw [← hU, Finset.mem_biUnion] at this
    obtain ⟨i, hi, hai⟩ := this
    exact ⟨i, hi, ha, hai⟩
  · rintro ⟨i, hi, ha, _⟩; exact ha

private lemma transpose_partition_disjoint {A : Type*} [DecidableEq A]
    (R : Finset A) (blocks : ℕ → Finset A) (P : Finset ℕ)
    (h : Set.PairwiseDisjoint (↑P : Set ℕ) blocks) :
    Set.PairwiseDisjoint (↑P : Set ℕ) (fun i => R ∩ blocks i) := by
  intro i hi j hj hij
  exact (h hi hj hij).mono Finset.inter_subset_right Finset.inter_subset_right

private lemma transpose_admissible
    (F : Type) [Field F] [NumberField F] (c q : Ideal (𝓞 F))
    (hcq : c ∣ q) (B : ℝ) (hB : 1 ≤ B) (R : Finset (Ideal (𝓞 F)))
    (hR : R ⊆ paperShell F q B ∨ (B = 1 ∧ R ⊆ {⊤})) :
    R ⊆ idealAdmissibleFinset F c (2 * B) ∧
      ∀ a ∈ R, Squarefree a ∧ a ⊔ q = ⊤ := by
  have hc : q ≤ c := Ideal.dvd_iff_le.mp hcq
  rcases hR with hR | ⟨rfl, hR⟩
  · have ha : ∀ a ∈ R, Squarefree a ∧ a ⊔ q = ⊤ ∧
        (Ideal.absNorm a : ℝ) ≤ 2 * B := by
      intro a ha
      obtain ⟨hsf, hcop, _, hnorm⟩ := (mem_paperShell F q B a).mp (hR ha)
      exact ⟨hsf, hcop, hnorm⟩
    refine ⟨?_, fun a h => ⟨(ha a h).1, (ha a h).2.1⟩⟩
    intro a h
    exact (mem_idealAdmissibleFinset F c (2 * B) a).mpr
      ⟨(ha a h).1, top_unique (by rw [← (ha a h).2.1]; exact sup_le_sup_left hc a),
        (ha a h).2.2⟩
  · have ha : ∀ a ∈ R, a = ⊤ := fun a h => Finset.mem_singleton.mp (hR h)
    constructor
    · intro a h
      rw [ha a h, top_mem_idealAdmissibleFinset_iff]; norm_num
    · intro a h
      rw [ha a h]
      exact ⟨by simpa [Ideal.one_eq_top] using squarefree_one (R := Ideal (𝓞 F)), by simp⟩

private lemma transpose_form_eq {A B : Type*} [DecidableEq A] [DecidableEq B]
    (R : Finset A) (S : Finset B) (K : B → A → ℂ) (lam : B → ℂ) :
    (∑ a ∈ R, ‖∑ b ∈ S, lam b * K b a‖ ^ 2) =
      ‖(Matrix.toEuclideanLin (fun (a : R) (b : S) => K b a)).toContinuousLinearMap
        (WithLp.toLp 2 (fun b : S => lam b) : EuclideanSpace ℂ S)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_subtype (s := R) (p := fun a => a ∈ R) (fun _ => Iff.rfl)
    (f := fun a => ‖∑ b ∈ S, lam b * K b a‖ ^ 2)]
  apply Finset.sum_congr rfl
  intro a _
  congr 2
  change (∑ b ∈ S, lam b * K b a) = ∑ b : S, K b a * lam b
  rw [Finset.sum_subtype (s := S) (p := fun b => b ∈ S) (fun _ => Iff.rfl)
    (f := fun b => lam b * K b a)]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private lemma transpose_energy_eq {B : Type*} [DecidableEq B]
    (S : Finset B) (lam : B → ℂ) :
    (∑ b ∈ S, ‖lam b‖ ^ 2) =
      ‖(WithLp.toLp 2 (fun b : S => lam b) : EuclideanSpace ℂ S)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_subtype (s := S) (p := fun b => b ∈ S) (fun _ => Iff.rfl)
    (f := fun b => ‖lam b‖ ^ 2)]

private lemma transpose_norm_bound {A B : Type*} [DecidableEq A] [DecidableEq B]
    (R : Finset A) (S : Finset B) (K : B → A → ℂ) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ lam : B → ℂ, ∑ a ∈ R, ‖∑ b ∈ S, lam b * K b a‖ ^ 2 ≤
      D * ∑ b ∈ S, ‖lam b‖ ^ 2) :
    ‖(Matrix.toEuclideanLin (fun (a : R) (b : S) => K b a)).toContinuousLinearMap‖ ^ 2 ≤ D := by
  let T := (Matrix.toEuclideanLin (fun (a : R) (b : S) => K b a)).toContinuousLinearMap
  have hT : ‖T‖ ≤ Real.sqrt D := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg D)
    intro v
    let lam : B → ℂ := fun b => if hb : b ∈ S then v ⟨b, hb⟩ else 0
    have hv : (WithLp.toLp 2 (fun b : S => lam b) : EuclideanSpace ℂ S) = v := by
      ext b
      simp [lam]
    have hh := h lam
    rw [transpose_form_eq, transpose_energy_eq, hv] at hh
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    simpa [T, mul_pow, Real.sq_sqrt hD] using hh
  have := pow_le_pow_left₀ (norm_nonneg T) hT 2
  simpa [T, Real.sq_sqrt hD] using this

private lemma transpose_reverse_bound
    (F : Type) [Field F] [NumberField F] (c : Ideal (𝓞 F))
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (α e C : ℝ) (he : 0 < e) (hC : 1 ≤ C)
    (hexp : ∀ (i j : ℕ) (R S : Finset (Ideal (𝓞 F))),
      R ⊆ idealDyadicBlock F c i → S ⊆ idealDyadicBlock F c j →
      ∀ lam : Ideal (𝓞 F) → ℂ,
      ∑ a ∈ R, ‖∑ b ∈ S, lam b * (Q.χ b) a‖ ^ 2 ≤
        C * Real.rpow (dyadicScale i * dyadicScale j) e *
          (dyadicScale i + Real.rpow (dyadicScale j) α) * ∑ b ∈ S, ‖lam b‖ ^ 2)
    (ha : 0 ≤ α) (B X : ℝ) (hB : 1 ≤ B) (hX : 1 ≤ X)
    (R S : Finset (Ideal (𝓞 F)))
    (hR : R ⊆ idealAdmissibleFinset F c (2 * B))
    (hS : S ⊆ idealAdmissibleFinset F c (2 * X))
    (lam : Ideal (𝓞 F) → ℂ) :
    ∑ b ∈ S, ‖∑ a ∈ R, lam a * (Q.χ a) b‖ ^ 2 ≤
      (2 + 1 / (e * Real.log 2)) ^ 2 * C *
        Real.rpow (4 * B * X) (2 * e) * (2 * X + Real.rpow (2 * B) α) *
          ∑ a ∈ R, ‖lam a‖ ^ 2 := by
  have hB0 : 0 ≤ B := by linarith
  have hX0 : 0 ≤ X := by linarith
  have h2B : 1 ≤ 2 * B := by linarith
  have h2X : 1 ≤ 2 * X := by linarith
  let P := Finset.range (Vendor.dyadicLength (2 * X) + 1)
  let T := Finset.range (Vendor.dyadicLength (2 * B) + 1)
  let row := fun i => S ∩ clippedDyadicBlock F c (2 * X) i
  let col := fun j => R ∩ clippedDyadicBlock F c (2 * B) j
  let U := C * Real.rpow (4 * B * X) e * (2 * X + Real.rpow (2 * B) α)
  have hU : 0 ≤ U := by
    dsimp [U]
    have : 0 ≤ C := by linarith
    positivity
  have hpart := Vendor.finite_partition_quadratic_bound S R P T row col
    (transpose_partition S _ _ _ (biUnion_clippedDyadicBlock F c (2 * X) h2X) hS)
    (transpose_partition R _ _ _ (biUnion_clippedDyadicBlock F c (2 * B) h2B) hR)
    (transpose_partition_disjoint S _ _ (pairwiseDisjoint_clippedDyadicBlock F c (2 * X) h2X))
    (transpose_partition_disjoint R _ _ (pairwiseDisjoint_clippedDyadicBlock F c (2 * B) h2B))
    (fun a b => (Q.χ a) b) lam U hU (by
      intro i hi j hj
      have hi' := dyadicScale_bounds (2 * X) h2X i hi
      have hj' := dyadicScale_bounds (2 * B) h2B j hj
      have hh := hexp i j (row i) (col j)
        (fun a ha => clippedDyadicBlock_subset_idealDyadicBlock F c (2 * X) i
          (Finset.mem_inter.mp ha).2)
        (fun a ha => clippedDyadicBlock_subset_idealDyadicBlock F c (2 * B) j
          (Finset.mem_inter.mp ha).2) lam
      refine hh.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      have hm : dyadicScale i * dyadicScale j ≤ 4 * B * X := by
        calc _ ≤ (2 * X) * (2 * B) := mul_le_mul hi'.2 hj'.2 (by linarith [hj'.1]) (by positivity)
             _ = _ := by ring
      have hp : Real.rpow (dyadicScale i * dyadicScale j) e ≤ Real.rpow (4 * B * X) e := by
        simp only [Real.rpow_eq_pow]
        exact Real.rpow_le_rpow (by nlinarith [hi'.1, hj'.1]) hm he.le
      have hs : dyadicScale i + Real.rpow (dyadicScale j) α ≤ 2 * X + Real.rpow (2 * B) α := by
        simp only [Real.rpow_eq_pow]
        exact add_le_add hi'.2 (Real.rpow_le_rpow (by linarith [hj'.1]) hj'.2 ha)
      have hi0 : 0 ≤ dyadicScale i := by linarith [hi'.1]
      have hj0 : 0 ≤ dyadicScale j := by linarith [hj'.1]
      have hC0 : 0 ≤ C := by linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left hp hC0) hs
        (by simp only [Real.rpow_eq_pow]; positivity)
        (by simp only [Real.rpow_eq_pow]; positivity))
  have hk : 0 ≤ 2 + 1 / (e * Real.log 2) :=
    (Vendor.dyadicLength_small_power_constant_pos he).le
  have hp : (P.card : ℝ) * (T.card : ℝ) ≤
      (2 + 1 / (e * Real.log 2)) ^ 2 * Real.rpow (4 * B * X) e := by
    have hh := mul_le_mul (Vendor.dyadicLength_small_power he h2X)
      (Vendor.dyadicLength_small_power he h2B)
      (by positivity : (0 : ℝ) ≤ (Vendor.dyadicLength (2 * B) : ℝ) + 1)
      (by positivity : 0 ≤ (2 + 1 / (e * Real.log 2)) * (2 * X) ^ e)
    have hid : Real.rpow (4 * B * X) e = (2 * X) ^ e * (2 * B) ^ e := by
      rw [Real.rpow_eq_pow, show 4 * B * X = (2 * X) * (2 * B) by ring,
        Real.mul_rpow (by positivity) (by positivity)]
    simp only [Real.rpow_eq_pow] at hid ⊢
    rw [hid]
    simp only [P, T, Finset.card_range, Nat.cast_add, Nat.cast_one]
    convert hh using 1 <;> ring

  refine hpart.trans ?_
  have hh := mul_le_mul_of_nonneg_right hp hU
  have hid : Real.rpow (4 * B * X) e * Real.rpow (4 * B * X) e =
      Real.rpow (4 * B * X) (2 * e) := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_add (by positivity)]
    congr 1; ring
  have hh' : (P.card : ℝ) * (T.card : ℝ) * U ≤
      (2 + 1 / (e * Real.log 2)) ^ 2 * C *
        Real.rpow (4 * B * X) (2 * e) * (2 * X + Real.rpow (2 * B) α) := by
    simp only [Real.rpow_eq_pow] at hid ⊢ hh
    rw [← hid]
    convert hh using 1 <;> dsimp [U] <;> ring
  exact mul_le_mul_of_nonneg_right hh' (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem bilinear_normalized_shell_transpose
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) (hcq : c ∣ q)
    (hreciprocity : ∀ a b : Ideal (𝓞 F), Squarefree a → a ⊔ q = ⊤ →
      Squarefree b → b ⊔ q = ⊤ →
      (Q.χ a) b = (Q.χ b) a * Q.C (Q.cls a) (Q.cls b))
    (α : ℝ) (hα : α ∈ Set.Icc (1 : ℝ) 2)
    (hExponent : HasSieveExponent F c Q α) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 1 ≤ C ∧
      ∀ (B X : ℝ), 1 ≤ B → 1 ≤ X →
      ∀ (R S : Finset (Ideal (𝓞 F))),
        (R ⊆ paperShell F q B ∨ (B = 1 ∧ R ⊆ {⊤})) →
        (S ⊆ paperShell F q X ∨ (X = 1 ∧ S ⊆ {⊤})) →
        ∀ lam : Ideal (𝓞 F) → ℂ,
          ∑ a ∈ R, ‖∑ b ∈ S, lam b * (Q.χ b) a‖ ^ 2 ≤
            C * Real.rpow (B * X) η * (X + Real.rpow B α) *
              ∑ b ∈ S, ‖lam b‖ ^ 2 := by
  intro η hη
  let e := η / 2
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨Cext, hCext, hexp⟩ := bilinear_endpoint_exponent_extension F c Q α hα hExponent e he
  letI : Group Q.G := Q.instGroup
  letI : Finite Q.G := Q.instFinite
  letI : Fintype Q.G := Fintype.ofFinite Q.G
  let k := 2 + 1 / (e * Real.log 2)
  let D := (Fintype.card Q.G : ℝ) ^ 2 * k ^ 2 * Cext * (4 : ℝ) ^ η * (2 : ℝ) ^ α
  refine ⟨max 1 D, le_max_left _ _, ?_⟩
  intro B X hB hX R S hR hS lam
  obtain ⟨hRc, hRq⟩ := transpose_admissible F c q hcq B hB R hR
  obtain ⟨hSc, hSq⟩ := transpose_admissible F c q hcq X hX S hS
  let A : Matrix R S ℂ := fun a b => (Q.χ b) a
  let A' : Matrix S R ℂ := fun b a => (Q.χ a) b
  let U := k ^ 2 * Cext * Real.rpow (4 * B * X) (2 * e) *
    (2 * X + Real.rpow (2 * B) α)
  have hB0 : 0 ≤ B := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hC0 : 0 ≤ Cext := by linarith
  have hU : 0 ≤ U := by
    dsimp [U]
    positivity
  have hrev : ‖A'.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤ U := by
    apply transpose_norm_bound S R (fun a b => (Q.χ a) b) U hU
    intro l
    exact transpose_reverse_bound F c Q α e Cext he hCext hexp
      (by linarith [hα.1]) B X hB hX R S hRc hSc l
  have hphase : ∀ g h : Q.G, ‖Q.C h g‖ ≤ 1 := by
    intro g h
    have h2 := congrArg norm (Q.C_sq h g)
    rw [norm_pow, norm_one] at h2
    nlinarith [norm_nonneg (Q.C h g)]
  have hduality := Vendor.FiniteOperator.separated_phase_norm_le A A'
    (fun a => Q.cls a) (fun b => Q.cls b) (fun g h => Q.C h g) hphase (by
      intro a b
      dsimp [A, A']
      rw [hreciprocity b a (hSq b b.2).1 (hSq b b.2).2 (hRq a a.2).1 (hRq a a.2).2]
      ring)
  have hbound : ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
      (Fintype.card Q.G : ℝ) ^ 2 * U :=
    hduality.trans (mul_le_mul_of_nonneg_left hrev (sq_nonneg _))
  have harith : (Fintype.card Q.G : ℝ) ^ 2 * U ≤
      max 1 D * Real.rpow (B * X) η * (X + Real.rpow B α) := by
    have heq : 2 * e = η := by dsimp [e]; ring
    have hid : (4 * B * X) ^ (2 * e) = (4 : ℝ) ^ η * (B * X) ^ η := by
      rw [heq, show 4 * B * X = 4 * (B * X) by ring,
        Real.mul_rpow (by norm_num) (mul_nonneg hB0 hX0)]
    have h2a : (2 : ℝ) ≤ (2 : ℝ) ^ α := by
      have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα.1
      simpa only [Real.rpow_one] using hh
    have hs : 2 * X + (2 * B) ^ α ≤ (2 : ℝ) ^ α * (X + B ^ α) := by
      rw [Real.mul_rpow (by norm_num) hB0, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right h2a hX0) le_rfl
    have hg : 0 ≤ (Fintype.card Q.G : ℝ) ^ 2 * k ^ 2 * Cext * (4 * B * X) ^ (2 * e) := by
      positivity
    have hh := mul_le_mul_of_nonneg_left hs hg
    have hh' : (Fintype.card Q.G : ℝ) ^ 2 * U ≤
        D * (B * X) ^ η * (X + B ^ α) := by
      dsimp [U, D]
      rw [hid]
      rw [hid] at hh
      convert hh using 1 <;> ring
    refine hh'.trans ?_
    simp only [Real.rpow_eq_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 D) (by positivity)) (by positivity)
  rw [transpose_form_eq, transpose_energy_eq]
  let v : EuclideanSpace ℂ S := WithLp.toLp 2 (fun b : S => lam b)
  calc ‖A.toEuclideanLin.toContinuousLinearMap v‖ ^ 2
      ≤ (‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
    _ = ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * ‖v‖ ^ 2 := by ring
    _ ≤ (max 1 D * Real.rpow (B * X) η * (X + Real.rpow B α)) * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hbound.trans harith) (sq_nonneg _)

theorem bilinear_normalized_shell_transpose_contractions
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) (hcq : c ∣ q)
    (hreciprocity : ∀ a b : Ideal (𝓞 F), Squarefree a → a ⊔ q = ⊤ →
      Squarefree b → b ⊔ q = ⊤ →
      (Q.χ a) b = (Q.χ b) a * Q.C (Q.cls a) (Q.cls b))
    (α : ℝ) (hα : α ∈ Set.Icc (1 : ℝ) 2)
    (hExponent : HasSieveExponent F c Q α) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 1 ≤ C ∧
      ∀ (B X : ℝ), 1 ≤ B → 1 ≤ X →
      ∀ (R S : Finset (Ideal (𝓞 F))),
        (R ⊆ paperShell F q B ∨ (B = 1 ∧ R ⊆ {⊤})) →
        (S ⊆ paperShell F q X ∨ (X = 1 ∧ S ⊆ {⊤})) →
        ∀ (u v lam : Ideal (𝓞 F) → ℂ),
          (∀ a ∈ R, ‖u a‖ ≤ 1) → (∀ b ∈ S, ‖v b‖ ≤ 1) →
          ∑ a ∈ R, ‖∑ b ∈ S, u a * (lam b * (Q.χ b) a) * v b‖ ^ 2 ≤
            C * Real.rpow (B * X) η * (X + Real.rpow B α) *
              ∑ b ∈ S, ‖lam b‖ ^ 2 := by
  intro η hη
  obtain ⟨C, hC, hmain⟩ := bilinear_normalized_shell_transpose F c Q q hq hcq hreciprocity α hα hExponent η hη
  refine ⟨C, hC, ?_⟩
  intro B X hB hX R S hR hS u v lam hu hv
  have hnorm : ∀ a ∈ R, ‖∑ b ∈ S, u a * (lam b * (Q.χ b) a) * v b‖ ^ 2
      ≤ ‖∑ b ∈ S, (lam b * v b) * (Q.χ b) a‖ ^ 2 := by
    intro a ha
    have hrow : (∑ b ∈ S, u a * (lam b * (Q.χ b) a) * v b)
        = u a * (∑ b ∈ S, (lam b * v b) * (Q.χ b) a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_); ring
    rw [hrow, norm_mul]
    have hu' : ‖u a‖ ≤ 1 := hu a ha
    calc (‖u a‖ * ‖∑ b ∈ S, (lam b * v b) * (Q.χ b) a‖) ^ 2
        = ‖u a‖ ^ 2 * ‖∑ b ∈ S, (lam b * v b) * (Q.χ b) a‖ ^ 2 := by ring
      _ ≤ 1 * ‖∑ b ∈ S, (lam b * v b) * (Q.χ b) a‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hu') (by positivity)
      _ = ‖∑ b ∈ S, (lam b * v b) * (Q.χ b) a‖ ^ 2 := by ring
  have henergy_le : ∑ b ∈ S, ‖lam b * v b‖ ^ 2 ≤ ∑ b ∈ S, ‖lam b‖ ^ 2 := by
    refine Finset.sum_le_sum (fun b hb => ?_)
    rw [norm_mul]
    have hv' : ‖v b‖ ≤ 1 := hv b hb
    calc (‖lam b‖ * ‖v b‖) ^ 2 = ‖lam b‖ ^ 2 * ‖v b‖ ^ 2 := by ring
      _ ≤ ‖lam b‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hv') (by positivity)
      _ = ‖lam b‖ ^ 2 := by ring
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  have hK0 : 0 ≤ C * Real.rpow (B * X) η * (X + Real.rpow B α) := by
    simp only [Real.rpow_eq_pow]
    positivity
  exact le_trans (Finset.sum_le_sum hnorm)
    (le_trans (hmain B X hB hX R S hR hS (fun b => lam b * v b))
      (mul_le_mul_of_nonneg_left henergy_le hK0))

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.TwoOrientationPrefixEnvelope
section







section

namespace DedekindZetaZeroFree.LargeSieve.Sieve.SplitPrefixEnvelope

open scoped NumberField Classical

private lemma prefix_numeric_bound (α η Ce : ℝ) (ha : α ∈ Set.Icc (1 : ℝ) 2)
    (he : 0 < η) (hCe : 1 ≤ Ce) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ B Y : ℝ, 1 ≤ B → 1 ≤ Y →
      ∀ M N : ℝ, 1 ≤ M → M ≤ 2 * B →
        1 ≤ N → N ≤ 2 * Y →
      (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength (2 * B) + 1 : ℝ) *
        (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength (2 * Y) + 1 : ℝ) *
        (Ce * Real.rpow (M * N) (η / 2) *
          (M + Real.rpow (N) α)) ≤
      C * Real.rpow (B * Y) η * (B + Real.rpow Y α) := by
  let d := η / 2
  let D := 2 + 1 / (d * Real.log 2)
  have hd : 0 < d := by dsimp [d]; positivity
  have hD : 0 < D := DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength_small_power_constant_pos hd
  let C0 := D * D * Ce * 4 * ((4 : ℝ) ^ d * (4 : ℝ) ^ d)
  refine ⟨max 1 C0, le_max_left _ _, ?_⟩
  intro B Y hB hY M N hi hiB hj hjY
  have hB0 : 0 ≤ B := by linarith
  have hY0 : 0 ≤ Y := by linarith
  have hP : 0 < B * Y := mul_pos (by linarith) (by linarith)
  have h2B : 1 ≤ 2 * B := by linarith
  have h2Y : 1 ≤ 2 * Y := by linarith
  have hA := DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength_small_power hd h2B
  have hJ := DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength_small_power hd h2Y
  have hprod : M * N ≤ 4 * (B * Y) := by
    calc _ ≤ (2 * B) * (2 * Y) := mul_le_mul hiB hjY (by linarith) (by linarith)
         _ = _ := by ring
  have hp : (M * N) ^ d ≤ (4 * (B * Y)) ^ d :=
    Real.rpow_le_rpow (mul_nonneg (by linarith) (by linarith)) hprod hd.le
  have hna : (N) ^ α ≤ 4 * Y ^ α := by
    calc _ ≤ (2 * Y) ^ α := Real.rpow_le_rpow (by linarith) hjY (by linarith [ha.1])
         _ = (2 : ℝ) ^ α * Y ^ α := Real.mul_rpow (by norm_num) hY0
         _ ≤ 4 * Y ^ α := by
           apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hY0 _)
           have hh := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) ha.2
           norm_num [Real.rpow_two] at hh ⊢
           exact hh
  have hs : M + (N) ^ α ≤ 4 * (B + Y ^ α) := by
    nlinarith
  have hCe0 : 0 ≤ Ce := by linarith
  have hloc : Ce * (M * N) ^ d *
      (M + (N) ^ α) ≤
      Ce * (4 * (B * Y)) ^ d * (4 * (B + Y ^ α)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hp hCe0) hs
      (by positivity) (by positivity)
  have hcount : (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength (2 * B) + 1 : ℝ) *
      (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength (2 * Y) + 1 : ℝ) ≤
      (D * (2 * B) ^ d) * (D * (2 * Y) ^ d) :=
    mul_le_mul hA hJ (by positivity) (by positivity)
  have htotal := mul_le_mul hcount hloc (by positivity) (by positivity)
  have heq : (D * (2 * B) ^ d) * (D * (2 * Y) ^ d) *
      (Ce * (4 * (B * Y)) ^ d * (4 * (B + Y ^ α))) =
      C0 * (B * Y) ^ η * (B + Y ^ α) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hB0,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hY0,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hP.le]
    have hfour : (2 : ℝ) ^ d * (2 : ℝ) ^ d = (4 : ℝ) ^ d := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hby : B ^ d * Y ^ d = (B * Y) ^ d := (Real.mul_rpow hB0 hY0).symm
    have hpp : (B * Y) ^ d * (B * Y) ^ d = (B * Y) ^ η := by
      rw [← Real.rpow_add hP]; congr 1; dsimp [d]; ring
    calc _ = D * D * Ce * 4 * ((2 : ℝ) ^ d * (2 : ℝ) ^ d * (4 : ℝ) ^ d) *
          (B ^ d * Y ^ d * (B * Y) ^ d) * (B + Y ^ α) := by ring
         _ = _ := by rw [hfour, hby, hpp]
  rw [heq] at htotal
  change _ ≤ max 1 C0 * (B * Y) ^ η * (B + Y ^ α)
  exact htotal.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 1 C0) (by positivity)) (by positivity))

theorem direct_prefix_bound
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (hcq : c ∣ q)
    (α : ℝ) (hα : α ∈ Set.Icc (1 : ℝ) 2)
    (hExponent : HasSieveExponent F c Q α) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 1 ≤ C ∧
      ∀ (B X : ℝ), 1 ≤ B → 0 < X →
      ∀ (R S : Finset (Ideal (𝓞 F))),
        R ⊆ idealAdmissibleFinset F q (2 * B) →
        S ⊆ idealAdmissibleFinset F q (2 * X) →
      ∀ (u v lam : Ideal (𝓞 F) → ℂ),
        (∀ a ∈ R, ‖u a‖ ≤ 1) → (∀ b ∈ S, ‖v b‖ ≤ 1) →
        ∑ a ∈ R, ‖∑ b ∈ S, u a * (lam b * (Q.χ b) a) * v b‖ ^ 2 ≤
          C * Real.rpow (B * max 1 X) η *
            (B + Real.rpow (max 1 X) α) * ∑ b ∈ S, ‖lam b‖ ^ 2 := by
  classical
  intro η hη
  obtain ⟨Ce, hCe, hendpoint⟩ := bilinear_endpoint_exponent_extension_contractions
    F c Q α hα hExponent (η / 2) (by positivity)
  obtain ⟨C, hC, hn⟩ := prefix_numeric_bound α η Ce hα hη hCe
  refine ⟨C, hC, ?_⟩
  intro B X hB hX R S hR hS u v lam hu hv
  let Y := max 1 X
  have hY : 1 ≤ Y := le_max_left _ _
  have hB0 : 0 ≤ B := by linarith
  have hY0 : 0 ≤ Y := by linarith
  have h2B : 1 ≤ 2 * B := by linarith
  have h2Y : 1 ≤ 2 * Y := by linarith
  have hcore : ∀ Z : ℝ, idealAdmissibleFinset F q Z ⊆ idealAdmissibleFinset F c Z := by
    intro Z a ha
    obtain ⟨hsf, hcop, hnorm⟩ := (mem_idealAdmissibleFinset F q Z a).mp ha
    exact (mem_idealAdmissibleFinset F c Z a).mpr
      ⟨hsf, top_unique (hcop ▸ sup_le_sup_left (Ideal.dvd_iff_le.mp hcq) a), hnorm⟩
  have hRc : R ⊆ idealAdmissibleFinset F c (2 * B) := hR.trans (hcore _)
  have hSc : S ⊆ idealAdmissibleFinset F c (2 * Y) := by
    intro b hb
    obtain ⟨hsf, hcop, hnorm⟩ :=
      (mem_idealAdmissibleFinset F c (2 * X) b).mp (hcore _ (hS hb))
    exact (mem_idealAdmissibleFinset F c (2 * Y) b).mpr
      ⟨hsf, hcop, hnorm.trans (mul_le_mul_of_nonneg_left (le_max_right 1 X) (by norm_num))⟩
  let I := Finset.range (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength (2 * B) + 1)
  let J := Finset.range (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength (2 * Y) + 1)
  let RB := fun i => clippedDyadicBlock F c (2 * B) i ∩ R
  let SB := fun j => clippedDyadicBlock F c (2 * Y) j ∩ S
  have hcover : ∀ (Z : ℝ) (hZ : 1 ≤ Z) (A : Finset (Ideal (𝓞 F))),
      A ⊆ idealAdmissibleFinset F c Z →
      (Finset.range (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength Z + 1)).biUnion
        (fun i => clippedDyadicBlock F c Z i ∩ A) = A := by
    intro Z hZ A hA
    ext a
    constructor
    · intro ha
      obtain ⟨i, hi, hai⟩ := Finset.mem_biUnion.mp ha
      exact (Finset.mem_inter.mp hai).2
    · intro ha
      have hah : a ∈ (Finset.range (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength Z + 1)).biUnion
          (clippedDyadicBlock F c Z) := by
        rw [biUnion_clippedDyadicBlock F c Z hZ]
        exact hA ha
      obtain ⟨i, hi, hai⟩ := Finset.mem_biUnion.mp hah
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_inter.mpr ⟨hai, ha⟩⟩
  have hdisj : ∀ (Z : ℝ) (hZ : 1 ≤ Z) (A : Finset (Ideal (𝓞 F))),
      Set.PairwiseDisjoint (↑(Finset.range (DedekindZetaZeroFree.LargeSieve.Vendor.dyadicLength Z + 1)) : Set ℕ)
        (fun i => clippedDyadicBlock F c Z i ∩ A) := by
    intro Z hZ A i hi j hj hij
    exact (pairwiseDisjoint_clippedDyadicBlock F c Z hZ hi hj hij).mono
      Finset.inter_subset_left Finset.inter_subset_left
  let L := Ce * Real.rpow ((2 * B) * (2 * Y)) (η / 2) *
    (2 * B + Real.rpow (2 * Y) α)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hlocal : ∀ i ∈ I, ∀ j ∈ J, ∀ l : Ideal (𝓞 F) → ℂ,
      ∑ a ∈ RB i, ‖∑ b ∈ SB j, l b * (u a * (Q.χ b) a * v b)‖ ^ 2 ≤
        L * ∑ b ∈ SB j, ‖l b‖ ^ 2 := by
    intro i hi j hj l
    have hr : RB i ⊆ idealDyadicBlock F c i :=
      Finset.inter_subset_left.trans (clippedDyadicBlock_subset_idealDyadicBlock F c _ i)
    have hs : SB j ⊆ idealDyadicBlock F c j :=
      Finset.inter_subset_left.trans (clippedDyadicBlock_subset_idealDyadicBlock F c _ j)
    have hbound := hendpoint i j (RB i) (SB j) hr hs u v l
      (fun a ha => hu a (Finset.mem_inter.mp ha).2)
      (fun b hb => hv b (Finset.mem_inter.mp hb).2)
    have hrew : (∑ a ∈ RB i, ‖∑ b ∈ SB j, l b * (u a * (Q.χ b) a * v b)‖ ^ 2) =
        ∑ a ∈ RB i, ‖∑ b ∈ SB j, u a * (l b * (Q.χ b) a) * v b‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro a ha
      congr 2
      apply Finset.sum_congr rfl
      intro b hb
      ring
    rw [hrew]
    refine hbound.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    obtain ⟨hi1, hi2⟩ := dyadicScale_bounds (2 * B) h2B i hi
    obtain ⟨hj1, hj2⟩ := dyadicScale_bounds (2 * Y) h2Y j hj
    have hprod : dyadicScale i * dyadicScale j ≤ (2 * B) * (2 * Y) :=
      mul_le_mul hi2 hj2 (by linarith) (by linarith)
    have hp := Real.rpow_le_rpow
      (show 0 ≤ dyadicScale i * dyadicScale j by positivity) hprod (show 0 ≤ η / 2 by positivity)
    have hs' : dyadicScale i + Real.rpow (dyadicScale j) α ≤
        2 * B + Real.rpow (2 * Y) α := by
      exact add_le_add hi2 (Real.rpow_le_rpow (by linarith) hj2 (by linarith [hα.1]))
    simp only [Real.rpow_eq_pow] at hs' ⊢
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by linarith)) hs'
      (by positivity) (mul_nonneg (by linarith) (by rw [Real.rpow_eq_pow]; positivity))
  have hassembled := finite_partition_quadratic_bound I J R S RB SB
    (hcover _ h2B R hRc) (hcover _ h2Y S hSc) (hdisj _ h2B R) (hdisj _ h2Y S)
    (fun b a => u a * (Q.χ b) a * v b) L hL hlocal lam
  have hrew : (∑ a ∈ R, ‖∑ b ∈ S, u a * (lam b * (Q.χ b) a) * v b‖ ^ 2) =
      ∑ a ∈ R, ‖∑ b ∈ S, lam b * (u a * (Q.χ b) a * v b)‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro a ha
    congr 2
    apply Finset.sum_congr rfl
    intro b hb
    ring
  rw [hrew]
  refine hassembled.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hh := hn B Y hB hY (2 * B) (2 * Y) h2B le_rfl h2Y le_rfl
  simpa [I, J, L, Finset.card_range] using hh

end DedekindZetaZeroFree.LargeSieve.Sieve.SplitPrefixEnvelope

end

section

namespace DedekindZetaZeroFree.LargeSieve.Sieve.SplitPrefixEnvelope

open scoped NumberField Classical

private lemma prefix_partition {A : Type*} [DecidableEq A]
    (R : Finset A) (blocks : ℕ → Finset A) (P : Finset ℕ) (U : Finset A)
    (hU : P.biUnion blocks = U) (hR : R ⊆ U) :
    R = P.biUnion (fun i => R ∩ blocks i) := by
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_inter]
  constructor
  · intro ha
    have := hR ha
    rw [← hU, Finset.mem_biUnion] at this
    obtain ⟨i, hi, hai⟩ := this
    exact ⟨i, hi, ha, hai⟩
  · rintro ⟨i, hi, ha, _⟩; exact ha

private lemma prefix_partition_disjoint {A : Type*} [DecidableEq A]
    (R : Finset A) (blocks : ℕ → Finset A) (P : Finset ℕ)
    (h : Set.PairwiseDisjoint (↑P : Set ℕ) blocks) :
    Set.PairwiseDisjoint (↑P : Set ℕ) (fun i => R ∩ blocks i) := by
  intro i hi j hj hij
  exact (h hi hj hij).mono Finset.inter_subset_right Finset.inter_subset_right

private lemma prefix_block_type
    (F : Type) [Field F] [NumberField F] (q : Ideal (𝓞 F))
    (T : ℝ) (R : Finset (Ideal (𝓞 F))) (j : ℕ) :
    (R ∩ clippedDyadicBlock F q T j) ⊆ paperShell F q (dyadicScale j) ∨
      (dyadicScale j = 1 ∧ (R ∩ clippedDyadicBlock F q T j) ⊆ {⊤}) := by
  have hh : R ∩ clippedDyadicBlock F q T j ⊆ idealDyadicBlock F q j :=
    fun a ha => clippedDyadicBlock_subset_idealDyadicBlock F q T j
      (Finset.mem_inter.mp ha).2
  cases j with
  | zero => exact Or.inr ⟨rfl, hh⟩
  | succ k => exact Or.inl hh

theorem transposed_prefix_bound
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) (hcq : c ∣ q)
    (hreciprocity : ∀ a b : Ideal (𝓞 F), Squarefree a → a ⊔ q = ⊤ →
      Squarefree b → b ⊔ q = ⊤ →
      (Q.χ a) b = (Q.χ b) a * Q.C (Q.cls a) (Q.cls b))
    (α : ℝ) (hα : α ∈ Set.Icc (1 : ℝ) 2)
    (hExponent : HasSieveExponent F c Q α) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 1 ≤ C ∧
      ∀ (B X : ℝ), 1 ≤ B → 0 < X →
      ∀ (R S : Finset (Ideal (𝓞 F))),
        R ⊆ idealAdmissibleFinset F q (2 * B) →
        S ⊆ idealAdmissibleFinset F q (2 * X) →
      ∀ (u v lam : Ideal (𝓞 F) → ℂ),
        (∀ a ∈ R, ‖u a‖ ≤ 1) → (∀ b ∈ S, ‖v b‖ ≤ 1) →
        ∑ a ∈ R, ‖∑ b ∈ S, u a * (lam b * (Q.χ b) a) * v b‖ ^ 2 ≤
          C * Real.rpow (B * max 1 X) η *
            (max 1 X + Real.rpow B α) * ∑ b ∈ S, ‖lam b‖ ^ 2 := by
  intro η hη
  let e := η / 2
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨Cext, hCext, hexp⟩ := bilinear_normalized_shell_transpose_contractions
    F c Q q hq hcq hreciprocity α hα hExponent e he
  let k := 2 + 1 / (e * Real.log 2)
  let D := k ^ 2 * Cext * (4 : ℝ) ^ η * (2 : ℝ) ^ α
  refine ⟨max 1 D, le_max_left _ _, ?_⟩
  intro B X hB hX R S hR hS u v lam hu hv
  let Y := max 1 X
  have hY : 1 ≤ Y := le_max_left _ _
  have hB0 : 0 ≤ B := by linarith
  have hY0 : 0 ≤ Y := by linarith
  have h2B : 1 ≤ 2 * B := by linarith
  have h2Y : 1 ≤ 2 * Y := by linarith
  have hC0 : 0 ≤ Cext := by linarith
  have ha : 0 ≤ α := by linarith [hα.1]
  have hSY : S ⊆ idealAdmissibleFinset F q (2 * Y) := by
    intro a ha
    obtain ⟨hsf, hcop, hn⟩ := (mem_idealAdmissibleFinset F q (2 * X) a).mp (hS ha)
    exact (mem_idealAdmissibleFinset F q (2 * Y) a).mpr
      ⟨hsf, hcop, hn.trans (mul_le_mul_of_nonneg_left (le_max_right 1 X) (by norm_num))⟩
  let P := Finset.range (Vendor.dyadicLength (2 * B) + 1)
  let T := Finset.range (Vendor.dyadicLength (2 * Y) + 1)
  let row := fun i => R ∩ clippedDyadicBlock F q (2 * B) i
  let col := fun j => S ∩ clippedDyadicBlock F q (2 * Y) j
  let U := Cext * Real.rpow (4 * B * Y) e * (2 * Y + Real.rpow (2 * B) α)
  have hU : 0 ≤ U := by
    dsimp [U]
    positivity
  have hpart := Vendor.finite_partition_quadratic_bound R S P T row col
    (prefix_partition R _ _ _ (biUnion_clippedDyadicBlock F q (2 * B) h2B) hR)
    (prefix_partition S _ _ _ (biUnion_clippedDyadicBlock F q (2 * Y) h2Y) hSY)
    (prefix_partition_disjoint R _ _ (pairwiseDisjoint_clippedDyadicBlock F q (2 * B) h2B))
    (prefix_partition_disjoint S _ _ (pairwiseDisjoint_clippedDyadicBlock F q (2 * Y) h2Y))
    (fun b a => u a * (Q.χ b) a * v b) lam U hU (by
      intro i hi j hj
      have hi' := dyadicScale_bounds (2 * B) h2B i hi
      have hj' := dyadicScale_bounds (2 * Y) h2Y j hj
      have hh := hexp (dyadicScale i) (dyadicScale j) hi'.1 hj'.1 (row i) (col j)
        (prefix_block_type F q (2 * B) R i) (prefix_block_type F q (2 * Y) S j)
        u v lam (fun a ha => hu a (Finset.mem_inter.mp ha).1)
        (fun b hb => hv b (Finset.mem_inter.mp hb).1)
      have hh0 : ∑ a ∈ row i, ‖∑ b ∈ col j, lam b * (u a * (Q.χ b) a * v b)‖ ^ 2 ≤
          Cext * Real.rpow (dyadicScale i * dyadicScale j) e *
            (dyadicScale j + Real.rpow (dyadicScale i) α) * ∑ b ∈ col j, ‖lam b‖ ^ 2 := by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hh
      refine hh0.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      have hi0 : 0 ≤ dyadicScale i := by linarith [hi'.1]
      have hj0 : 0 ≤ dyadicScale j := by linarith [hj'.1]
      have hm : dyadicScale i * dyadicScale j ≤ 4 * B * Y := by
        calc _ ≤ (2 * B) * (2 * Y) := mul_le_mul hi'.2 hj'.2 hj0 (by positivity)
             _ = _ := by ring
      have hp : Real.rpow (dyadicScale i * dyadicScale j) e ≤ Real.rpow (4 * B * Y) e := by
        simp only [Real.rpow_eq_pow]
        exact Real.rpow_le_rpow (mul_nonneg hi0 hj0) hm he.le
      have hs : dyadicScale j + Real.rpow (dyadicScale i) α ≤ 2 * Y + Real.rpow (2 * B) α := by
        simp only [Real.rpow_eq_pow]
        exact add_le_add hj'.2 (Real.rpow_le_rpow hi0 hi'.2 ha)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hp hC0) hs
        (by simp only [Real.rpow_eq_pow]; positivity)
        (by simp only [Real.rpow_eq_pow]; positivity))
  have hk : 0 ≤ k := (Vendor.dyadicLength_small_power_constant_pos he).le
  have hp : (P.card : ℝ) * (T.card : ℝ) ≤
      k ^ 2 * Real.rpow (4 * B * Y) e := by
    have hh := mul_le_mul (Vendor.dyadicLength_small_power he h2B)
      (Vendor.dyadicLength_small_power he h2Y)
      (by positivity : (0 : ℝ) ≤ (Vendor.dyadicLength (2 * Y) : ℝ) + 1)
      (by positivity : 0 ≤ (2 + 1 / (e * Real.log 2)) * (2 * B) ^ e)
    have hid : Real.rpow (4 * B * Y) e = (2 * B) ^ e * (2 * Y) ^ e := by
      rw [Real.rpow_eq_pow, show 4 * B * Y = (2 * B) * (2 * Y) by ring,
        Real.mul_rpow (by positivity) (by positivity)]
    simp only [Real.rpow_eq_pow] at hid ⊢
    rw [hid]
    simp only [P, T, Finset.card_range, Nat.cast_add, Nat.cast_one]
    convert hh using 1 <;> dsimp [k] <;> ring
  have hh := mul_le_mul_of_nonneg_right hp hU
  have hid : Real.rpow (4 * B * Y) e * Real.rpow (4 * B * Y) e =
      Real.rpow (4 * B * Y) (2 * e) := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_add (by positivity)]
    congr 1; ring
  have hh' : (P.card : ℝ) * (T.card : ℝ) * U ≤
      k ^ 2 * Cext * Real.rpow (4 * B * Y) (2 * e) * (2 * Y + Real.rpow (2 * B) α) := by
    simp only [Real.rpow_eq_pow] at hid ⊢ hh
    rw [← hid]
    convert hh using 1 <;> dsimp [U] <;> ring
  have harith : k ^ 2 * Cext * Real.rpow (4 * B * Y) (2 * e) *
      (2 * Y + Real.rpow (2 * B) α) ≤
      max 1 D * Real.rpow (B * Y) η * (Y + Real.rpow B α) := by
    have heq : 2 * e = η := by dsimp [e]; ring
    have hid' : (4 * B * Y) ^ (2 * e) = (4 : ℝ) ^ η * (B * Y) ^ η := by
      rw [heq, show 4 * B * Y = 4 * (B * Y) by ring,
        Real.mul_rpow (by norm_num) (mul_nonneg hB0 hY0)]
    have h2a : (2 : ℝ) ≤ (2 : ℝ) ^ α := by
      have ht := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα.1
      simpa only [Real.rpow_one] using ht
    have hs : 2 * Y + (2 * B) ^ α ≤ (2 : ℝ) ^ α * (Y + B ^ α) := by
      rw [Real.mul_rpow (by norm_num) hB0, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right h2a hY0) le_rfl
    have hg : 0 ≤ k ^ 2 * Cext * (4 * B * Y) ^ (2 * e) := by positivity
    have ht := mul_le_mul_of_nonneg_left hs hg
    have ht' : k ^ 2 * Cext * Real.rpow (4 * B * Y) (2 * e) *
        (2 * Y + Real.rpow (2 * B) α) ≤ D * (B * Y) ^ η * (Y + B ^ α) := by
      dsimp [D]
      rw [hid']
      rw [hid'] at ht
      convert ht using 1 <;> ring
    refine ht'.trans ?_
    simp only [Real.rpow_eq_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 D) (by positivity)) (by positivity)
  have hfinal := hpart.trans (mul_le_mul_of_nonneg_right (hh'.trans harith)
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hfinal

end DedekindZetaZeroFree.LargeSieve.Sieve.SplitPrefixEnvelope

end

section

namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

theorem bilinear_prefix_two_orientation_envelope
    (F : Type) [Field F] [NumberField F]
    (c : Ideal (𝓞 F)) (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) (hcq : c ∣ q)
    (hreciprocity : ∀ a b : Ideal (𝓞 F), Squarefree a → a ⊔ q = ⊤ →
      Squarefree b → b ⊔ q = ⊤ →
      (Q.χ a) b = (Q.χ b) a * Q.C (Q.cls a) (Q.cls b))
    (α : ℝ) (hα : α ∈ Set.Icc (1 : ℝ) 2)
    (hExponent : HasSieveExponent F c Q α) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 1 ≤ C ∧
      ∀ (B X : ℝ), 1 ≤ B → 0 < X →
      ∀ (R S : Finset (Ideal (𝓞 F))),
        R ⊆ idealAdmissibleFinset F q (2 * B) →
        S ⊆ idealAdmissibleFinset F q (2 * X) →
      ∀ (u v lam : Ideal (𝓞 F) → ℂ),
        (∀ a ∈ R, ‖u a‖ ≤ 1) → (∀ b ∈ S, ‖v b‖ ≤ 1) →
        ∑ a ∈ R, ‖∑ b ∈ S, u a * (lam b * (Q.χ b) a) * v b‖ ^ 2 ≤
          C * Real.rpow (B * max 1 X) η *
            min (B + Real.rpow (max 1 X) α) (max 1 X + Real.rpow B α) *
              ∑ b ∈ S, ‖lam b‖ ^ 2 := by
  intro η hη
  obtain ⟨Cd, hCd, hd⟩ := SplitPrefixEnvelope.direct_prefix_bound F c Q q hcq
    α hα hExponent η hη
  obtain ⟨Ct, hCt, ht⟩ := SplitPrefixEnvelope.transposed_prefix_bound F c Q q
    hq hcq hreciprocity α hα hExponent η hη
  refine ⟨max Cd Ct, le_trans hCd (le_max_left _ _), ?_⟩
  intro B X hB hX R S hR hS u v lam hu hv
  let d : ℝ := B + Real.rpow (max 1 X) α
  let t : ℝ := max 1 X + Real.rpow B α
  let P : ℝ := Real.rpow (B * max 1 X) η
  let E : ℝ := ∑ b ∈ S, ‖lam b‖ ^ 2
  have hP : 0 ≤ P := by
    dsimp [P]
    positivity
  have hE : 0 ≤ E := by
    dsimp [E]
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  have hd0 : 0 ≤ d := by
    dsimp [d]
    positivity
  have ht0 : 0 ≤ t := by
    dsimp [t]
    positivity
  have hdirect : (∑ a ∈ R, ‖∑ b ∈ S, u a * (lam b * (Q.χ b) a) * v b‖ ^ 2)
      ≤ max Cd Ct * P * d * E := by
    calc
      _ ≤ Cd * P * d * E := hd B X hB hX R S hR hS u v lam hu hv
      _ = Cd * (P * d * E) := by ring
      _ ≤ max Cd Ct * (P * d * E) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = max Cd Ct * P * d * E := by ring
  have htrans : (∑ a ∈ R, ‖∑ b ∈ S, u a * (lam b * (Q.χ b) a) * v b‖ ^ 2)
      ≤ max Cd Ct * P * t * E := by
    calc
      _ ≤ Ct * P * t * E := ht B X hB hX R S hR hS u v lam hu hv
      _ = Ct * (P * t * E) := by ring
      _ ≤ max Cd Ct * (P * t * E) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = max Cd Ct * P * t * E := by ring
  by_cases hdt : d ≤ t
  · simpa only [d, t, P, E, min_eq_left hdt] using hdirect
  · have htd : t ≤ d := le_of_not_ge hdt
    simpa only [d, t, P, E, min_eq_right htd] using htrans

end DedekindZetaZeroFree.LargeSieve.Sieve

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.DivisorRectangleEnvelopes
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

def U (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c) (B X : ℝ) : ℝ :=
  let R := Sieve.idealAdmissibleFinset F c (2 * B)
  let S := Sieve.idealAdmissibleFinset F c (2 * X)
  sSup ({0} ∪ {z : ℝ | ∃ lam : Ideal (𝓞 F) → ℂ,
    (∑ b ∈ S, ‖lam b‖ ^ 2) ≤ 1 ∧
    z = ∑ a ∈ R, ‖∑ b ∈ S, lam b * (Q.χ b) a‖ ^ 2})

theorem U_le_of_exponent
    (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c) (hc : c ≠ ⊥)
    (hreciprocity : ∀ a b : Ideal (𝓞 F), Squarefree a → a ⊔ c = ⊤ →
      Squarefree b → b ⊔ c = ⊤ →
      (Q.χ a) b = (Q.χ b) a * Q.C (Q.cls a) (Q.cls b))
    (α : ℝ) (hα : α ∈ Set.Icc (1 : ℝ) 2)
    (hE : Sieve.HasSieveExponent F c Q α) :
    ∀ η : ℝ, 0 < η → ∃ A : ℝ, 1 ≤ A ∧
      ∀ B X : ℝ, 1 ≤ B → 0 < X →
        U Q B X ≤ A * Real.rpow (B * max 1 X) η *
          min (B + Real.rpow (max 1 X) α) (max 1 X + Real.rpow B α) := by
  intro η hη
  obtain ⟨A, hA, hbound⟩ := Sieve.bilinear_prefix_two_orientation_envelope
    F c Q c hc (dvd_refl c) hreciprocity α hα hE η hη
  refine ⟨A, hA, ?_⟩
  intro B X hB hX
  have hp : 0 ≤ A * Real.rpow (B * max 1 X) η *
      min (B + Real.rpow (max 1 X) α) (max 1 X + Real.rpow B α) := by
    have ha : 0 ≤ A := by linarith
    have hb : 0 ≤ B := by linarith
    have hx : 0 ≤ max 1 X := le_trans (by norm_num) (le_max_left _ _)
    exact mul_nonneg (mul_nonneg ha (Real.rpow_nonneg (mul_nonneg hb hx) _))
      (le_min (add_nonneg hb (Real.rpow_nonneg hx _))
        (add_nonneg hx (Real.rpow_nonneg hb _)))
  apply csSup_le
  · exact ⟨0, Or.inl rfl⟩
  intro z hz
  rcases hz with hz | ⟨lam, hlam, rfl⟩
  · have hz0 : z = 0 := hz
    simpa only [hz0] using hp
  · have hh := hbound B X hB hX
      (Sieve.idealAdmissibleFinset F c (2 * B))
      (Sieve.idealAdmissibleFinset F c (2 * X))
      (Finset.Subset.refl _) (Finset.Subset.refl _)
      (fun _ => 1) (fun _ => 1) lam (by simp) (by simp)
    simp only [one_mul, mul_one] at hh
    calc
      _ ≤ _ := hh
      _ ≤ _ := mul_le_of_le_one_right hp hlam

def scales (X : ℝ) : Finset ℝ :=
  insert 1 ((Finset.range (Vendor.dyadicLength (2 * max 1 X))).image
    (fun i => (2 : ℝ) ^ i))

def InBin (P : ℝ) (f : Ideal (𝓞 F)) : Prop :=
  f ≠ ⊥ ∧ (if P = 1 then 1 ≤ norm f else P < norm f) ∧ norm f ≤ 2 * P

def rectangles (C : Context Q) : Finset (ℝ × ℝ) :=
  ((scales (C.N / norm C.d)) ×ˢ (scales (C.N / norm C.d))).filter
    (fun P => 1 ≤ P.1 ∧ 1 ≤ P.2 ∧
      P.1 ≤ 2 * C.N / norm C.d ∧ P.2 ≤ 2 * C.N / norm C.d ∧
      ∃ p ∈ C.pairs, ∃ f₁ f₂ : Ideal (𝓞 F),
        f₁ ∣ p.1 ∧ f₂ ∣ p.2 ∧ InBin P.1 f₁ ∧ InBin P.2 f₂)

def lowerConstant (c : Ideal (𝓞 F)) : ℝ := 1 / (4 * max 1 (norm c))

def largeScore (C : Context Q) (B : ℝ) (P : ℝ × ℝ) : ℝ :=
  Real.sqrt (U Q B (C.N / (norm C.d * P.1)) *
    U Q B (C.N / (norm C.d * P.2))) / Real.sqrt (P.1 * P.2)

def finiteSup (S : Finset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : ℝ :=
  sSup ({0} ∪ {x : ℝ | ∃ P ∈ S, x = f P})

def directRectangles (C : Context Q) (B : ℝ) : Finset (ℝ × ℝ) :=
  (rectangles C).filter (fun P =>
    lowerConstant c * Real.sqrt (C.M / B) * Real.rpow (C.M * C.N) C.δ /
      norm C.d ≤ P.1 * P.2)

def directEnvelope (C : Context Q) (B : ℝ) : ℝ :=
  finiteSup (directRectangles C B) (largeScore C B)

theorem rectangle_endpoints (C : Context Q) (P : ℝ × ℝ)
    (hP : P ∈ rectangles C) :
    1 ≤ P.1 ∧ 1 ≤ P.2 ∧ P.1 ≤ 2 * C.N / norm C.d ∧
      P.2 ≤ 2 * C.N / norm C.d := by
  have h := (Finset.mem_filter.mp hP).2
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end ErrorRectangles

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.DivisibleColumnOperator
section






/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Goldmakher–Louvel, A quadratic large sieve inequality over number fields (arXiv:1112.1642).
-/

noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.DivisiblePrefix
open ExplicitTerms
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

private lemma column_admissible (C : Context Q) {u : Ideal (𝓞 F)}
    (hu : u ∈ C.columns) : u ∈ Sieve.idealAdmissibleFinset F c (2 * C.N / norm C.d) :=
  (Finset.mem_filter.mp hu).1

private lemma homogeneous_domination {ι : Type*} (E H : (ι → ℂ) → ℝ)
    (hE : ∀ x, 0 ≤ E x)
    (hEs : ∀ x (t : ℝ), E (fun i => (t : ℂ) * x i) = t ^ 2 * E x)
    (hHs : ∀ x (t : ℝ), H (fun i => (t : ℂ) * x i) = t ^ 2 * H x)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, H x ≤ C * E x) (x : ι → ℂ) :
    H x ≤ sSup ({0} ∪ {y : ℝ | ∃ z, E z ≤ 1 ∧ y = H z}) * E x := by
  let S : Set ℝ := {0} ∪ {y : ℝ | ∃ z, E z ≤ 1 ∧ y = H z}
  have hS : BddAbove S := by
    refine ⟨C, ?_⟩
    rintro y (hy | ⟨z, hz, rfl⟩)
    · have : y = 0 := hy
      subst y
      exact hC
    · exact (hbound z).trans (mul_le_of_le_one_right hC hz)
  by_cases he : E x = 0
  · simpa [he] using hbound x
  have hepos : 0 < E x := lt_of_le_of_ne (hE x) (Ne.symm he)
  let t : ℝ := (Real.sqrt (E x))⁻¹
  have ht : t ^ 2 * E x = 1 := by
    dsimp [t]
    rw [inv_pow, Real.sq_sqrt (hE x), inv_mul_cancel₀ he]
  have hm : H (fun i => (t : ℂ) * x i) ≤ sSup S := by
    apply le_csSup hS
    exact Or.inr ⟨_, (hEs x t).trans_le (by rw [ht]), rfl⟩
  have hm' := mul_le_mul_of_nonneg_right hm (hE x)
  rw [hHs] at hm'
  simpa only [mul_assoc, ht, mul_left_comm, mul_one] using hm'
private lemma finite_form_bound {ι ρ : Type*} (S : Finset ι) (R : Finset ρ)
    (H : ι → ρ → ℂ) (z : ι → ℂ) :
    (∑ a ∈ R, ‖∑ b ∈ S, z b * H b a‖ ^ 2) ≤
      sSup ({0} ∪ {y : ℝ | ∃ w : ι → ℂ,
        (∑ b ∈ S, ‖w b‖ ^ 2) ≤ 1 ∧
          y = ∑ a ∈ R, ‖∑ b ∈ S, w b * H b a‖ ^ 2}) *
        ∑ b ∈ S, ‖z b‖ ^ 2 := by
  apply homogeneous_domination
    (fun w => ∑ b ∈ S, ‖w b‖ ^ 2)
    (fun w => ∑ a ∈ R, ‖∑ b ∈ S, w b * H b a‖ ^ 2)
    (by intro w; positivity)
    (by intro w t; simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, Finset.mul_sum])
    (by
      intro w t
      simp only [mul_assoc, ← Finset.mul_sum, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      )
    (∑ a ∈ R, ∑ b ∈ S, ‖H b a‖ ^ 2) (by positivity)
  intro w
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a ha
  calc
    _ ≤ (∑ b ∈ S, ‖w b * H b a‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ = (∑ b ∈ S, ‖w b‖ * ‖H b a‖) ^ 2 := by simp only [norm_mul]
    _ ≤ (∑ b ∈ S, ‖w b‖ ^ 2) * ∑ b ∈ S, ‖H b a‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq S _ _
    _ = _ := mul_comm _ _

private lemma restricted_prefix_bound (B X : ℝ) (R S : Finset (Ideal (𝓞 F)))
    (hR : R ⊆ Sieve.idealAdmissibleFinset F c (2 * B))
    (hS : S ⊆ Sieve.idealAdmissibleFinset F c (2 * X))
    (z : Ideal (𝓞 F) → ℂ) :
    (∑ a ∈ R, ‖∑ b ∈ S, z b * (Q.χ b) a‖ ^ 2) ≤
      ErrorRectangles.U Q B X * ∑ b ∈ S, ‖z b‖ ^ 2 := by
  let w : Ideal (𝓞 F) → ℂ := fun b => if b ∈ S then z b else 0
  have hs : ∀ a, (∑ b ∈ Sieve.idealAdmissibleFinset F c (2 * X),
      w b * (Q.χ b) a) = ∑ b ∈ S, z b * (Q.χ b) a := by
    intro a
    simp only [w, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    congr 1
    ext b
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
  have he : (∑ b ∈ Sieve.idealAdmissibleFinset F c (2 * X), ‖w b‖ ^ 2) =
      ∑ b ∈ S, ‖z b‖ ^ 2 := by
    simp only [w, apply_ite (fun x : ℂ => ‖x‖ ^ 2), norm_zero,
      zero_pow (by decide : 2 ≠ 0)]
    rw [← Finset.sum_filter]
    congr 1
    ext b
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
  calc
    _ ≤ ∑ a ∈ Sieve.idealAdmissibleFinset F c (2 * B),
        ‖∑ b ∈ Sieve.idealAdmissibleFinset F c (2 * X), w b * (Q.χ b) a‖ ^ 2 := by
      simp only [hs]
      exact Finset.sum_le_sum_of_subset_of_nonneg hR (by intros; positivity)
    _ ≤ _ := by
      simpa only [he, ErrorRectangles.U] using
        (finite_form_bound (Sieve.idealAdmissibleFinset F c (2 * X))
          (Sieve.idealAdmissibleFinset F c (2 * B)) (fun b a => (Q.χ b) a) w)

private lemma phase_norm (g h : Q.G) : ‖Q.C g h‖ = 1 := by
  have hh := congrArg (fun z : ℂ => ‖z‖) (Q.C_sq g h)
  rw [norm_pow, norm_one] at hh
  nlinarith [norm_nonneg (Q.C g h)]

private lemma transport_prefix_bound
    (D : Sieve.AllIndexNormalizedFamilyData Q) (core : D.bad = c)
    (B X : ℝ) (f : Ideal (𝓞 F))
    (R T : Finset (Ideal (𝓞 F)))
    (hR : R ⊆ Sieve.idealAdmissibleFinset F c (2 * B))
    (hT : T ⊆ Sieve.idealAdmissibleFinset F c (2 * X))
    (hft : ∀ t ∈ T, Squarefree (f * t) ∧ (f * t) ⊔ c = ⊤)
    (w : Ideal (𝓞 F) → ℂ) :
    (∑ a ∈ R, ‖∑ t ∈ T, w t * (Q.χ (f*t)) a‖ ^ 2) ≤
      (Nat.card Q.G : ℝ)^2 * ErrorRectangles.U Q B X * ∑ t ∈ T, ‖w t‖ ^ 2 := by
  classical
  letI : Fintype Q.G := Fintype.ofFinite Q.G
  let I := (Finset.univ : Finset Unit)
  let J := (Finset.univ : Finset (Q.G × Q.G))
  let RB := fun _ : Unit => R
  let VB := fun h : Q.G × Q.G => T.filter (fun t => (Q.cls t, Q.cls (f*t)) = h)
  have hr := (DedekindZetaZeroFree.LargeSieve.algebra_normalized_reciprocity F c Q D.bad D.bad_ne_bot
    D.original_dvd_bad (fun a ha haq => ⟨D.index_dvd_conductor a ha haq,
      D.conductor_dvd_index_bad a ha haq⟩)).2.1
  have hloc : ∀ g ∈ I, ∀ h ∈ J, ∀ z : Ideal (𝓞 F) → ℂ,
      (∑ a ∈ RB g, ‖∑ t ∈ VB h, z t * (Q.χ (f*t)) a‖ ^ 2) ≤
        ErrorRectangles.U Q B X * ∑ t ∈ VB h, ‖z t‖ ^ 2 := by
    intro g hg h hh z
    have hsubV : VB h ⊆ T := Finset.filter_subset _ _
    let p := fun a => (Q.χ a) f * Q.C h.2 (Q.cls a) * Q.C h.1 (Q.cls a)
    have hp : ∀ a ∈ R, ‖p a‖ ≤ 1 := by
      intro a ha
      have hm := (Sieve.mem_idealAdmissibleFinset _ _ _ _).mp (hR ha)
      simpa [p, norm_mul, phase_norm] using quadraticFamily_norm_le_one Q hm.1 hm.2.1 f
    have heq : ∀ a ∈ R, ∀ t ∈ VB h,
        (Q.χ (f*t)) a = (Q.χ t) a * p a := by
      intro a ha t ht
      have ham := (Sieve.mem_idealAdmissibleFinset _ _ _ _).mp (hR ha)
      have htm := (Sieve.mem_idealAdmissibleFinset _ _ _ _).mp (hT (hsubV ht))
      have hdm := hft t (hsubV ht)
      have hc := (Finset.mem_filter.mp ht).2
      have hc1 : Q.cls t = h.1 := congrArg Prod.fst hc
      have hc2 : Q.cls (f*t) = h.2 := congrArg Prod.snd hc
      have h1 := hr (f*t) a hdm.1 (by simpa only [core] using hdm.2) ham.1 (by simpa only [core] using ham.2.1)
      have h2 := hr t a htm.1 (by simpa only [core] using htm.2.1) ham.1 (by simpa only [core] using ham.2.1)
      have h3 : (Q.χ a) t = (Q.χ t) a * Q.C (Q.cls t) (Q.cls a) := by
        rw [h2, mul_assoc, ← pow_two, Q.C_sq, mul_one]
      rw [h1, (Q.χ a).map_mul', h3, hc1, hc2]
      dsimp [p]
      ring
    have hbound := restricted_prefix_bound (Q := Q) B X R (VB h) hR
      (hsubV.trans hT) z
    dsimp [RB]
    calc
      _ = ∑ a ∈ R, ‖(∑ t ∈ VB h, z t * (Q.χ t) a) * p a‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro a ha
        congr 2
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t ht
        rw [heq a ha t ht, mul_assoc]
      _ ≤ ∑ a ∈ R, ‖∑ t ∈ VB h, z t * (Q.χ t) a‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro a ha
        rw [norm_mul, mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _)
          (by have hh := hp a ha; nlinarith [norm_nonneg (p a)])
      _ ≤ _ := hbound
  have hh := Sieve.SplitPrefixEnvelope.finite_partition_quadratic_bound I J R T RB VB
    (by ext a; simp [I, RB]) (by ext t; simp [J, VB])
    (by intro i hi j hj hij; exact False.elim (hij (Subsingleton.elim i j)))
    (by
      intro i hi j hj hij
      apply Finset.disjoint_left.mpr
      intro t hti htj
      exact hij (((Finset.mem_filter.mp hti).2).symm.trans (Finset.mem_filter.mp htj).2))
    (fun t a => (Q.χ (f*t)) a) (ErrorRectangles.U Q B X)
    (Real.sSup_nonneg' ⟨0, Or.inl rfl, le_rfl⟩) hloc w
  simp only [I, J, Finset.card_univ, Fintype.card_unit, Nat.cast_one,
    one_mul, Fintype.card_prod, Fintype.card_eq_nat_card, Nat.cast_mul] at hh
  have hunit : Nat.card Unit = 1 := by simp
  simpa only [hunit, Nat.cast_one, one_mul, pow_two, Nat.card_prod, Nat.cast_mul] using hh

theorem realized_divisible_column_U
    (D : Sieve.AllIndexNormalizedFamilyData Q) (core : D.bad = c) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ C : Context Q, C.D = D → 1 ≤ C.N →
      ∀ (B P : ℝ), 1 ≤ B → 1 ≤ P →
      ∀ (f : Ideal (𝓞 F)), f ≠ ⊥ → Squarefree f → f ⊔ c = ⊤ → P ≤ norm f →
      ∀ (R V : Finset (Ideal (𝓞 F))),
        R ⊆ Sieve.idealAdmissibleFinset F c (2 * B) → V ⊆ C.columns →
      ∀ (r v z : Ideal (𝓞 F) → ℂ),
        (∀ a ∈ R, ‖r a‖ ≤ 1) → (∀ u ∈ V, ‖v u‖ ≤ 1) →
        (∑ a ∈ R, ‖∑ u ∈ V,
          if f ∣ u then r a * (z u * (Q.χ u) a) * v u else 0‖ ^ 2) ≤
          A * ErrorRectangles.U Q B (C.N / (norm C.d * P)) *
            ∑ u ∈ V, if f ∣ u then ‖z u‖ ^ 2 else 0 := by
  refine ⟨(Nat.card Q.G : ℝ)^2 + 1, (by nlinarith [sq_nonneg (Nat.card Q.G : ℝ)]), ?_⟩
  intro C hCD hN B P hB hP f hf0 hfsf hfc hPf R V hR hV r v z hr hv
  let X : ℝ := C.N / (norm C.d * P)
  let T := (Sieve.idealAdmissibleFinset F c (2 * X)).filter (fun t => f*t ∈ V)
  have hinj : Function.Injective (fun t : Ideal (𝓞 F) => f*t) := by
    intro t v h
    exact mul_left_cancel₀ hf0 h
  have hT : T ⊆ Sieve.idealAdmissibleFinset F c (2 * X) := Finset.filter_subset _ _
  have hftV : ∀ t ∈ T, f*t ∈ V := fun t ht => (Finset.mem_filter.mp ht).2
  have hft : ∀ t ∈ T, Squarefree (f*t) ∧ (f*t) ⊔ c = ⊤ := by
    intro t ht
    have hm := (Sieve.mem_idealAdmissibleFinset _ _ _ _).mp
      (column_admissible C (hV (hftV t ht)))
    exact ⟨hm.1, hm.2.1⟩
  have honto : ∀ u ∈ V.filter (fun u => f ∣ u), ∃ t ∈ T, f*t = u := by
    intro u hu
    obtain ⟨huV, hud⟩ := Finset.mem_filter.mp hu
    have huC := hV huV
    have hu0 := ((Sieve.mem_idealAdmissibleFinset _ _ _ _).mp
      (column_admissible C huC)).1.ne_zero
    obtain ⟨t, ht⟩ := hud
    have htdiv : t ∣ u := by rw [ht]; exact dvd_mul_left _ _
    obtain ⟨husf, huc, hunorm⟩ := (Sieve.mem_idealAdmissibleFinset _ _ _ _).mp
      (column_admissible C huC)
    have htsf : Squarefree t := husf.squarefree_of_dvd htdiv
    have htc : t ⊔ c = ⊤ :=
      eq_top_iff.mpr (huc ▸ sup_le_sup_right (Ideal.dvd_iff_le.mp htdiv) c)
    have hdpos : 0 < norm C.d := by
      dsimp [ExplicitTerms.norm]
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr C.hd0)
    have htpos : 0 ≤ norm t := Nat.cast_nonneg _
    have hprod : norm u = norm f * norm t := by simp [ht, ExplicitTerms.norm, map_mul]
    have htnorm : norm t ≤ 2 * C.N / (norm C.d * P) := by
      apply (le_div_iff₀ (mul_pos hdpos (lt_of_lt_of_le zero_lt_one hP))).mpr
      have hu' := (le_div_iff₀ hdpos).mp hunorm
      change norm u * norm C.d ≤ 2 * C.N at hu'
      calc
        norm t * (norm C.d * P) = (P * norm t) * norm C.d := by ring
        _ ≤ (norm f * norm t) * norm C.d :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPf htpos) (le_of_lt hdpos)
        _ ≤ 2 * C.N := by rwa [← hprod]
    have htp : t ∈ Sieve.idealAdmissibleFinset F c (2 * X) := by
      apply (Sieve.mem_idealAdmissibleFinset _ _ _ _).mpr
      refine ⟨htsf, htc, ?_⟩
      change norm t ≤ _
      convert htnorm using 1 <;> dsimp [X] <;> ring
    exact ⟨t, Finset.mem_filter.mpr ⟨htp, ht ▸ huV⟩, ht.symm⟩
  have hreindex : ∀ h : Ideal (𝓞 F) → ℂ,
      (∑ u ∈ V, if f ∣ u then h u else 0) = ∑ t ∈ T, h (f*t) := by
    intro h
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_bij (fun t ht => f*t)
    · intro t ht
      exact Finset.mem_filter.mpr ⟨hftV t ht, dvd_mul_right f t⟩
    · intro t ht v hv he
      exact hinj he
    · intro u hu
      obtain ⟨t, ht, he⟩ := honto u hu
      exact ⟨t, ht, he⟩
    · intros; rfl
  let w : Ideal (𝓞 F) → ℂ := fun t => z (f*t) * v (f*t)
  have henergy : (∑ t ∈ T, ‖w t‖ ^ 2) ≤
      ∑ u ∈ V, if f ∣ u then ‖z u‖ ^ 2 else 0 := by
    calc
      _ ≤ ∑ t ∈ T, ‖z (f*t)‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro t ht
        dsimp [w]
        rw [norm_mul, mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _)
          (by have hh := hv (f*t) (hftV t ht); nlinarith [norm_nonneg (v (f*t))])
      _ = ∑ u ∈ V.filter (fun u => f ∣ u), ‖z u‖ ^ 2 := by
        apply Finset.sum_bij (fun t ht => f*t)
        · intro t ht
          exact Finset.mem_filter.mpr ⟨hftV t ht, dvd_mul_right f t⟩
        · intro t ht v hv he
          exact hinj he
        · intro u hu
          obtain ⟨t, ht, he⟩ := honto u hu
          exact ⟨t, ht, he⟩
        · intros; rfl
      _ = _ := Finset.sum_filter _ _
  have hrow : (∑ a ∈ R, ‖∑ u ∈ V,
      if f ∣ u then r a * (z u * (Q.χ u) a) * v u else 0‖ ^ 2) ≤
      ∑ a ∈ R, ‖∑ t ∈ T, w t * (Q.χ (f*t)) a‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro a ha
    rw [hreindex]
    have he : (∑ t ∈ T, r a * (z (f*t) * (Q.χ (f*t)) a) * v (f*t)) =
        r a * ∑ t ∈ T, w t * (Q.χ (f*t)) a := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      dsimp [w]
      ring
    rw [he, norm_mul, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (by have hh := hr a ha; nlinarith [norm_nonneg (r a)])
  have hU : 0 ≤ ErrorRectangles.U Q B X := Real.sSup_nonneg' ⟨0, Or.inl rfl, le_rfl⟩
  calc
    _ ≤ _ := hrow
    _ ≤ (Nat.card Q.G : ℝ)^2 * ErrorRectangles.U Q B X * ∑ t ∈ T, ‖w t‖ ^ 2 :=
      transport_prefix_bound D core B X f R T hR hT hft w
    _ ≤ (Nat.card Q.G : ℝ)^2 * ErrorRectangles.U Q B X * (∑ u ∈ V, if f ∣ u then ‖z u‖ ^ 2 else 0) :=
      mul_le_mul_of_nonneg_left henergy (mul_nonneg (sq_nonneg _) hU)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : (Nat.card Q.G : ℝ)^2 ≤ (Nat.card Q.G : ℝ)^2 + 1) hU) (by positivity)

end DedekindZetaZeroFree.LargeSieve.Bilinear.DivisiblePrefix

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.Coefficients.RectangleEnvelopesAndEnergies
section






/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Goldmakher–Louvel, A quadratic large sieve inequality over number fields (arXiv:1112.1642).
-/

noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.Origin
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

def rectangles (C : Context Q) (B : ℝ) : Finset (ℝ × ℝ) :=
  (ErrorRectangles.rectangles C).filter (fun P => P.1 * P.2 ≤
    (8 * max 1 (norm c)) * (C.N / Real.sqrt (B * C.M)) *
      Real.rpow (C.M * C.N) C.δ)

def envelope (C : Context Q) (B : ℝ) : ℝ :=
  ErrorRectangles.finiteSup (rectangles C B) (fun P =>
    Real.sqrt (P.1 * P.2) *
      Real.sqrt (ErrorRectangles.U Q B (C.N / (norm C.d * P.1)) *
        ErrorRectangles.U Q B (C.N / (norm C.d * P.2))))

def coefficientForm (C : Context Q) (B : ℝ) (unit : Bool) : ℂ :=
  C.pairSum fun p hp =>
    (C.coefficient p / (Real.sqrt (norm (p.1 * p.2)) : ℂ)) *
      ∑ e ∈ C.mobiusDivisors,
        ((UniqueFactorizationMonoid.moebius e : ℂ) * C.primitive p hp e /
          (norm e : ℂ)) *
          ∑ a ∈ C.reflectedRows B unit,
            C.primitive p hp a * Context.originDivisors (p.1 * p.2) (C.Z1 B e)

def weightedEnergy (C : Context Q) : ℝ :=
  ∑ u ∈ C.columns, ‖C.lam (C.d * u) / (Real.sqrt (norm u) : ℂ)‖ ^ 2

def incidenceEnergy (C : Context Q) : ℝ :=
  ∑ u ∈ C.columns,
    (2 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors u).toFinset.card *
      ((idealDivisors u).card : ℝ) *
        ‖C.lam (C.d * u) / (Real.sqrt (norm u) : ℂ)‖ ^ 2

def assemblyCost (C : Context Q) : ℝ :=
  (C.mobiusDivisors.card : ℝ) *
    ((ErrorRectangles.scales (C.N / norm C.d)).card : ℝ) ^ 2

theorem envelope_nonneg (C : Context Q) (B : ℝ) : 0 ≤ envelope C B := by
  exact Real.sSup_nonneg' ⟨0, Or.inl rfl, le_rfl⟩

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.Origin

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.FourierRectangles.DivisorBucketsCostsAndThresholds
section







noncomputable section
open scoped NumberField Classical BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.FiniteFourierRectangles
open ExplicitTerms
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

def divisorScale (j : ℕ) : ℝ := (2 : ℝ) ^ j

def divisorBucket (F : Type) [Field F] [NumberField F] (T : ℝ) (j : ℕ) :
    Finset (Ideal (𝓞 F)) :=
  (boundedNormIdeals F T).filter (fun f => f ≠ ⊥ ∧
    divisorScale j ≤ norm f ∧ norm f < 2 * divisorScale j)

def rectangles (F : Type) [Field F] [NumberField F]
    (B M N n θ Cq : ℝ) : Finset (ℕ × ℕ) :=
  let J := Finset.range (Vendor.dyadicLength (2 * N / n) + 1)
  (J ×ˢ J).filter (fun ij =>
    divisorScale ij.1 ≤ 2 * N / n ∧
    divisorScale ij.2 ≤ 2 * N / n ∧
    divisorScale ij.1 * divisorScale ij.2 ≤ Cq * N * θ / Real.sqrt (B * M) ∧
    (divisorBucket F (2 * N / n) ij.1).Nonempty ∧
    (divisorBucket F (2 * N / n) ij.2).Nonempty)

def U (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c) (B X : ℝ) : ℝ :=
  ExplicitTerms.ErrorRectangles.U Q B X

def rectangleValue (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (B N n : ℝ) (ij : ℕ × ℕ) : ℝ :=
  Real.sqrt (divisorScale ij.1 * divisorScale ij.2 *
    U Q B (N / (n * divisorScale ij.1)) *
    U Q B (N / (n * divisorScale ij.2)))

def R (Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c)
    (B M N n θ Cq : ℝ) : ℝ :=
  sSup ({0} ∪ {z : ℝ | ∃ ij ∈ rectangles F B M N n θ Cq,
    z = rectangleValue Q B N n ij})

def maskedE3 (C : Context Q) (B : ℝ) (unit : Bool)
    (ρ : Ideal (𝓞 F) → ℂ) : ℂ :=
  C.pairSum fun p hp => C.coefficient p *
    ∑ e ∈ C.mobiusDivisors, C.prefactor e p hp *
      ∑ a ∈ C.reflectedRows B unit,
        ρ a * C.primitive p hp a * Context.middle C.reflectedKernel (p.1 * p.2)
          (Real.sqrt (C.dualScale e p / norm a)) (C.Y1 B e) (C.Z1 B e) C.L1

def weightedColumn (C : Context Q) (u : Ideal (𝓞 F)) : ℂ :=
  C.lam (C.d * u) / (Real.sqrt (norm u) : ℂ)

def weightedEnergy (C : Context Q) : ℝ :=
  ∑ u ∈ C.columns, ‖weightedColumn C u‖ ^ 2

def frequencyPhase (C : Context Q) (p : Ideal (𝓞 F) × Ideal (𝓞 F))
    (t s : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi *
    (t * Real.log (norm p.1 / (C.N / norm C.d)) +
     s * Real.log (norm p.2 / (C.N / norm C.d))) : ℝ) : ℂ) * Complex.I)

def frequencyCell (C : Context Q) (e a f₁ f₂ : Ideal (𝓞 F)) (t s : ℝ) : ℂ :=
  C.pairSum fun p hp =>
    if f₁ ∣ p.1 ∧ f₂ ∣ p.2 then
      weightedColumn C p.1 * star (weightedColumn C p.2) *
        C.primitive p hp e * C.primitive p hp a * frequencyPhase C p t s
    else 0

def rectangleCost (C : Context Q) (B : ℝ) (unit : Bool)
    (e : Ideal (𝓞 F)) (ij : ℕ × ℕ) (t s : ℝ) : ℝ :=
  ∑ f₁ ∈ divisorBucket F (2 * C.N / norm C.d) ij.1,
    ∑ f₂ ∈ divisorBucket F (2 * C.N / norm C.d) ij.2,
      ∑ a ∈ C.reflectedRows B unit, ‖frequencyCell C e a f₁ f₂ t s‖

def frequencyWeight (p : ℝ × ℝ) : ℝ :=
  ((1 + p.1 ^ 2) * (1 + p.2 ^ 2))⁻¹

def frequencyCost (C : Context Q) (B Cq : ℝ) (unit : Bool) (t s : ℝ) : ℝ :=
  ∑ e ∈ C.mobiusDivisors, (norm e)⁻¹ *
    ∑ ij ∈ rectangles F B C.M C.N (norm C.d) (Real.rpow (C.M * C.N) C.δ) Cq,
      rectangleCost C B unit e ij t s

def integratedCost (C : Context Q) (B Cq : ℝ) (unit : Bool) : ℝ :=
  ∫ p : ℝ × ℝ, frequencyWeight p * frequencyCost C B Cq unit p.1 p.2

def dualNormCost (C : Context Q) : ℝ :=
  ∑ b ∈ (boundedNormIdeals F C.L1).filter (fun b => b ≠ ⊥), (norm b)⁻¹ ^ 2

def Threshold (C : Context Q) (B Cq : ℝ) : Prop :=
  ∀ e ∈ C.mobiusDivisors,
    C.Z1 B e ≤ Cq * C.N * Real.rpow (C.M * C.N) C.δ / Real.sqrt (B * C.M)

end DedekindZetaZeroFree.LargeSieve.Bilinear.FiniteFourierRectangles

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.LargeDivisors.DualDyadicRectangles
section






noncomputable section
open scoped NumberField Classical BigOperators

namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.LargeDual

variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

def admissibleRectangles (C : Context Q) (B : ℝ) : Finset (ℝ × ℝ) :=
  (ErrorRectangles.rectangles C).filter (fun P =>
    ErrorRectangles.lowerConstant c * C.N / (norm C.d * Real.sqrt (B * C.M)) *
      Real.rpow (C.M * C.N) C.δ ≤ P.1 * P.2)

def binDivisors (P : ℝ) (u : Ideal (𝓞 F)) : Finset (Ideal (𝓞 F)) :=
  (idealDivisors u).filter (ErrorRectangles.InBin P)

def bucketDensity (C : Context Q) (B : ℝ) (e : Ideal (𝓞 F))
    (P : ℝ × ℝ) (p : Ideal (𝓞 F) × Ideal (𝓞 F)) : ℂ :=
  ∑ f₁ ∈ binDivisors P.1 p.1, ∑ f₂ ∈ binDivisors P.2 p.2,
    if C.Z1 B e < norm (f₁ * f₂) then
      (UniqueFactorizationMonoid.moebius (f₁ * f₂) : ℂ) / (norm (f₁ * f₂) : ℂ)
    else 0

def bucket (C : Context Q) (B : ℝ) (unit : Bool)
    (e : Ideal (𝓞 F)) (P : ℝ × ℝ) : ℂ :=
  C.pairSum fun p hp => C.coefficient p *
    C.prefactor e p hp *
      ∑ a ∈ C.reflectedRows B unit,
        C.primitive p hp a * C.kappa *
          (Real.sqrt (C.dualScale e p / norm a) : ℂ) * C.mass *
          bucketDensity C B e P p

private lemma norm_le_of_dvd {a b : Ideal (𝓞 F)} (hb : b ≠ ⊥) (h : a ∣ b) :
    norm a ≤ norm b := by
  unfold norm
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hb))
    (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp h))

private lemma norm_mul (a b : Ideal (𝓞 F)) : norm (a * b) = norm a * norm b := by
  simp [norm, map_mul]

private lemma bin_exists (X : ℝ) (hX : 1 ≤ 2 * X) (f : Ideal (𝓞 F))
    (hf0 : f ≠ ⊥) (hf : norm f ≤ 2 * X) :
    ∃ P ∈ ErrorRectangles.scales X, 1 ≤ P ∧ P ≤ 2 * X ∧ ErrorRectangles.InBin P f := by
  have hfn : 1 ≤ norm f := by
    unfold norm
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hf0)
  have hXX : 2 * X ≤ 2 * max 1 X := by gcongr; exact le_max_right _ _
  have hcover : ∃ j : ℕ, norm f ≤ (2 : ℝ) ^ j :=
    ⟨Vendor.dyadicLength (2 * max 1 X), hf.trans (hXX.trans (Vendor.dyadicLength_cover _))⟩
  let j := Nat.find hcover
  have hj : norm f ≤ (2 : ℝ) ^ j := Nat.find_spec hcover
  have hjle : j ≤ Vendor.dyadicLength (2 * max 1 X) :=
    Nat.find_min' hcover (hf.trans (hXX.trans (Vendor.dyadicLength_cover _)))
  rcases hj0 : j with _ | k
  · refine ⟨1, by simp [ErrorRectangles.scales], le_rfl, hX, hf0, ?_, ?_⟩
    · simpa using hfn
    · have hh : norm f ≤ 1 := by simpa [hj0] using hj
      linarith
  · have hk : k < Vendor.dyadicLength (2 * max 1 X) := by omega
    have hlow : (2 : ℝ) ^ k < norm f := by
      exact lt_of_not_ge (Nat.find_min hcover (by omega))
    refine ⟨(2 : ℝ) ^ k, ?_, one_le_pow₀ (by norm_num), hlow.le.trans hf, hf0, ?_, ?_⟩
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
    · split_ifs <;> linarith
    · simpa [hj0, pow_succ'] using hj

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

private lemma bin_admissible (C : Context Q) (B : ℝ)
    (hM : 1 ≤ C.M) (hN : 1 ≤ C.N) (hn : 1 ≤ norm C.d)
    {p : Ideal (𝓞 F) × Ideal (𝓞 F)} (hp : p ∈ C.pairs)
    {e : Ideal (𝓞 F)} (he0 : e ≠ ⊥)
    {P : ℝ × ℝ} (hrect : P ∈ ErrorRectangles.rectangles C)
    {a b : Ideal (𝓞 F)} (ha : ErrorRectangles.InBin P.1 a)
    (hb : ErrorRectangles.InBin P.2 b) (hl : C.Z1 B e < norm (a*b)) :
    P ∈ admissibleRectangles C B := by
  have hends := ErrorRectangles.rectangle_endpoints C P hrect
  have hab : norm (a*b) ≤ 4 * (P.1*P.2) := by
    rw [norm_mul]
    have hh := mul_le_mul ha.2.2 hb.2.2 (by unfold norm; positivity)
      (by linarith [hends.1] : 0 ≤ 2 * P.1)
    nlinarith
  have hen : 1 ≤ norm e := by
    unfold norm
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr he0)
  have hesqrt : 1 ≤ Real.sqrt (norm e) := by simpa using Real.sqrt_le_sqrt hen
  let T := C.N / (norm C.d * Real.sqrt (B*C.M)) * Real.rpow (C.M*C.N) C.δ
  have hT : 0 ≤ T := by
    dsimp [T]
    exact mul_nonneg (div_nonneg (by linarith) (mul_nonneg (by linarith) (Real.sqrt_nonneg _)))
      (Real.rpow_nonneg (by nlinarith) _)
  have hZ : C.Z1 B e = T * Real.sqrt (norm e) := by unfold Context.Z1 T; ring
  have htZ : T ≤ C.Z1 B e := by rw [hZ]; exact le_mul_of_one_le_right hT hesqrt
  have hc : ErrorRectangles.lowerConstant c ≤ 1/4 := by
    unfold ErrorRectangles.lowerConstant
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [le_max_left (1 : ℝ) (norm c)]
  apply Finset.mem_filter.mpr
  refine ⟨hrect, ?_⟩
  change ErrorRectangles.lowerConstant c * C.N / (norm C.d * Real.sqrt (B*C.M)) *
    Real.rpow (C.M*C.N) C.δ ≤ P.1*P.2
  have heq : ErrorRectangles.lowerConstant c * C.N / (norm C.d * Real.sqrt (B*C.M)) *
      Real.rpow (C.M*C.N) C.δ = ErrorRectangles.lowerConstant c * T := by dsimp [T]; ring
  rw [heq]
  have hh := mul_le_mul_of_nonneg_right hc hT
  nlinarith

private lemma density_product (C : Context Q) (Z : ℝ)
    (p : Ideal (𝓞 F) × Ideal (𝓞 F)) (hp : C.ValidPair p) :
    Context.largeDensity (p.1*p.2) Z =
      ∑ a ∈ idealDivisors p.1, ∑ b ∈ idealDivisors p.2,
        if Z < norm (a*b) then (UniqueFactorizationMonoid.moebius (a*b) : ℂ) / (norm (a*b) : ℂ) else 0 := by
  rw [Context.largeDensity, Finset.sum_filter]
  symm
  rw [← Finset.sum_product']
  apply Finset.sum_bij (fun ab _ => ab.1*ab.2)
  · intro ab hab
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    exact (mem_idealDivisors (mul_ne_zero hp.hu0 hp.hv0)).mpr
      (mul_dvd_mul ((mem_idealDivisors hp.hu0).mp ha) ((mem_idealDivisors hp.hv0).mp hb))
  · intro ab hab xy hxy heq
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨h1,h2⟩ := product_unique hp.huv
      ((mem_idealDivisors hp.hu0).mp ha) ((mem_idealDivisors hp.hv0).mp hb)
      ((mem_idealDivisors hp.hu0).mp hx) ((mem_idealDivisors hp.hv0).mp hy) heq
    exact Prod.ext h1 h2
  · intro f hf
    obtain ⟨a,b,ha,hb,heq⟩ := exists_dvd_and_dvd_of_dvd_mul
      ((mem_idealDivisors (mul_ne_zero hp.hu0 hp.hv0)).mp hf)
    exact ⟨(a,b), Finset.mem_product.mpr
      ⟨(mem_idealDivisors hp.hu0).mpr ha, (mem_idealDivisors hp.hv0).mpr hb⟩, heq.symm⟩
  · intro ab hab
    rfl

private lemma sum_if_out {α : Type*} (s : Finset α) (P : Prop) [Decidable P]
    (f : α → ℂ) : (if P then ∑ i ∈ s, f i else 0) = ∑ i ∈ s, if P then f i else 0 := by
  split_ifs <;> simp [*]

private lemma density_rectangles (C : Context Q) (B : ℝ)
    (hM : 1 ≤ C.M) (hN : 1 ≤ C.N) (hn : 1 ≤ norm C.d)
    (hnN : norm C.d ≤ 2*C.N)
    {p : Ideal (𝓞 F) × Ideal (𝓞 F)} (hp : p ∈ C.pairs)
    {e : Ideal (𝓞 F)} (he : e ∈ C.mobiusDivisors) :
    Context.largeDensity (p.1*p.2) (C.Z1 B e) =
      ∑ P ∈ admissibleRectangles C B, bucketDensity C B e P p := by
  have hpv := (Finset.mem_filter.mp hp).2
  have he0 := ne_bot_of_mem_idealDivisors he
  rw [density_product C _ p hpv]
  simp only [bucketDensity, binDivisors, Finset.sum_filter]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  conv_rhs =>
    simp only [sum_if_out]
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  have had := (mem_idealDivisors hpv.hu0).mp ha
  have hbd := (mem_idealDivisors hpv.hv0).mp hb
  by_cases hl : C.Z1 B e < norm (a*b)
  · have hpp := (Finset.mem_filter.mp hp).1
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hpp
    have huN : norm p.1 ≤ 2*C.N / norm C.d :=
      ((Sieve.mem_idealAdmissibleFinset F c _ _).mp (Finset.mem_filter.mp hu).1).2.2
    have hvN : norm p.2 ≤ 2*C.N / norm C.d :=
      ((Sieve.mem_idealAdmissibleFinset F c _ _).mp (Finset.mem_filter.mp hv).1).2.2
    have hX : 1 ≤ 2*(C.N / norm C.d) := by
      rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < norm C.d)]
      simpa using hnN
    obtain ⟨P₁,hP₁s,hP₁,hP₁N,hP₁a⟩ := bin_exists _ hX a (ne_bot_of_mem_idealDivisors ha)
      ((norm_le_of_dvd hpv.hu0 had).trans (by simpa [mul_div_assoc] using huN))
    obtain ⟨P₂,hP₂s,hP₂,hP₂N,hP₂b⟩ := bin_exists _ hX b (ne_bot_of_mem_idealDivisors hb)
      ((norm_le_of_dvd hpv.hv0 hbd).trans (by simpa [mul_div_assoc] using hvN))
    have hrect : (P₁,P₂) ∈ ErrorRectangles.rectangles C := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨hP₁s,hP₂s⟩,hP₁,hP₂,?_,?_,p,hp,a,b,had,hbd,hP₁a,hP₂b⟩ <;>
        simpa [mul_div_assoc] using (by assumption : _)
    have hAdm := bin_admissible C B hM hN hn hp he0 hrect hP₁a hP₂b hl
    symm
    rw [Finset.sum_eq_single (P₁,P₂)]
    · simp [hl, hP₁a, hP₂b]
    · intro R hR hne
      have hRs := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1)
      by_cases hRa : ErrorRectangles.InBin R.1 a
      · by_cases hRb : ErrorRectangles.InBin R.2 b
        · have h1 := bin_unique hRs.1 hP₁s hRa hP₁a
          have h2 := bin_unique hRs.2 hP₂s hRb hP₂b
          exact (hne (Prod.ext h1 h2)).elim
        · simp [hRb]
      · simp [hRa]
    · intro hnmem
      exact (hnmem hAdm).elim
  · simp [hl]

theorem finite_rectangle_expansion (C : Context Q) (B : ℝ) (unit : Bool)
    (hM : 1 ≤ C.M) (hN : 1 ≤ C.N) (hδ : 0 < C.δ)
    (hB : 1 ≤ B) (hBK : B ≤ C.K) (hKM : C.K ≤ C.M)
    (hn : 1 ≤ norm C.d) (hnN : norm C.d ≤ 2 * C.N) :
    E1 C B unit =
      ∑ e ∈ C.mobiusDivisors,
        ∑ P ∈ admissibleRectangles C B, bucket C B unit e P := by
  unfold E1 bucket Context.pairSum
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs =>
    arg 2
    ext e
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  split_ifs with hpv
  · conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e he
    rw [density_rectangles C B hM hN hn hnN hp he]
    simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    simp only [mul_assoc]
  · simp

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.LargeDual

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.LargeDivisors.ReflectedCoreRowPrefix
section






noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.SupportedRows

variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

theorem reflected_core_rows_subset (C : Context Q) (B : ℝ) (unit : Bool)
    (hunit : unit = true → B = 1) (hB : 1 ≤ B) :
    C.reflectedCoreRows B unit ⊆ Sieve.idealAdmissibleFinset F c (2 * B) := by
  intro r hr
  cases unit with
  | false =>
    have hm := (Sieve.mem_paperShell F c B r).mp (Finset.mem_filter.mp hr).1
    exact (Sieve.mem_idealAdmissibleFinset F c (2 * B) r).mpr
      ⟨hm.1, hm.2.1, hm.2.2.2⟩
  | true =>
    have hr' : r = ⊤ := Finset.mem_singleton.mp (Finset.mem_filter.mp hr).1
    subst r
    exact (Sieve.top_mem_idealAdmissibleFinset_iff F c (2 * B)).mpr (by linarith)

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.SupportedRows

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.Divisors.IdealDivisorBins
section






/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Goldmakher–Louvel, A quadratic large sieve inequality over number fields (arXiv:1112.1642).
-/

noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.DivisorBins
variable {F : Type} [Field F] [NumberField F]

def divisorBin (P : ℝ) : Finset (Ideal (𝓞 F)) :=
  (boundedNormIdeals F (2 * P)).filter (ErrorRectangles.InBin P)

theorem bin_exists (X : ℝ) (hX : 1 ≤ 2 * X) (f : Ideal (𝓞 F))
    (hf0 : f ≠ ⊥) (hf : norm f ≤ 2 * X) :
    ∃ P ∈ ErrorRectangles.scales X, 1 ≤ P ∧ P ≤ 2 * X ∧ ErrorRectangles.InBin P f := by
  have hfn : 1 ≤ norm f := by
    unfold norm
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hf0)
  have hXX : 2 * X ≤ 2 * max 1 X := by gcongr; exact le_max_right _ _
  have hcover : ∃ j : ℕ, norm f ≤ (2 : ℝ) ^ j :=
    ⟨Vendor.dyadicLength (2 * max 1 X), hf.trans (hXX.trans (Vendor.dyadicLength_cover _))⟩
  let j := Nat.find hcover
  have hj : norm f ≤ (2 : ℝ) ^ j := Nat.find_spec hcover
  have hjle : j ≤ Vendor.dyadicLength (2 * max 1 X) :=
    Nat.find_min' hcover (hf.trans (hXX.trans (Vendor.dyadicLength_cover _)))
  rcases hj0 : j with _ | k
  · refine ⟨1, by simp [ErrorRectangles.scales], le_rfl, hX, hf0, ?_, ?_⟩
    · simpa using hfn
    · have hh : norm f ≤ 1 := by simpa [hj0] using hj
      linarith
  · have hk : k < Vendor.dyadicLength (2 * max 1 X) := by omega
    have hlow : (2 : ℝ) ^ k < norm f := by
      exact lt_of_not_ge (Nat.find_min hcover (by omega))
    refine ⟨(2 : ℝ) ^ k, ?_, one_le_pow₀ (by norm_num), hlow.le.trans hf, hf0, ?_, ?_⟩
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
    · split_ifs <;> linarith
    · simpa [hj0, pow_succ'] using hj

theorem bin_unique {X P R : ℝ} {f : Ideal (𝓞 F)}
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

theorem sum_bin (u : Ideal (𝓞 F)) (hu : u ≠ ⊥) (P : ℝ) (H : Ideal (𝓞 F) → ℂ) :
    (∑ a ∈ idealDivisors u, if ErrorRectangles.InBin P a then H a else 0) =
      ∑ a ∈ divisorBin (F := F) P, if a ∣ u then H a else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_congr _ (by intros; rfl)
  ext a
  simp only [Finset.mem_filter, mem_idealDivisors hu, divisorBin,
    mem_boundedNormIdeals]
  constructor
  · rintro ⟨had, hbin⟩
    exact ⟨⟨hbin.2.2, hbin⟩, had⟩
  · rintro ⟨⟨_, hbin⟩, had⟩
    exact ⟨had, hbin⟩

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.DivisorBins

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.Bilinear.Divisors.CoreEnergyAndPairMasks
section






section
noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.SupportedPairMask
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}

private lemma offdiag_iff (u v : Ideal (𝓞 F)) :
    u*v ≠ ⊤ ↔ u ≠ ⊤ ∨ v ≠ ⊤ := by
  have h : u*v = ⊤ ↔ u = ⊤ ∧ v = ⊤ := by
    constructor
    · intro hh
      exact ⟨top_unique (hh ▸ Ideal.mul_le_left), top_unique (hh ▸ Ideal.mul_le_right)⟩
    · rintro ⟨rfl,rfl⟩; simp
  simp only [ne_eq, h, not_and_or]

private lemma column_spec (C : Context Q) {u : Ideal (𝓞 F)} (hu : u ∈ C.columns) :
    Squarefree u ∧ u ≠ ⊥ ∧ u ⊔ c = ⊤ ∧ Squarefree (C.d*u) ∧
    (C.d*u) ⊔ c = ⊤ ∧ C.d ⊔ u = ⊤ := by
  obtain ⟨huA, huM, huG⟩ := Finset.mem_filter.mp hu
  obtain ⟨husf, huc, -⟩ := (Sieve.mem_idealAdmissibleFinset F c _ u).mp huA
  obtain ⟨hdusf, hduc, -⟩ := (Sieve.mem_paperShell F c C.N (C.d*u)).mp huM
  refine ⟨husf, husf.ne_zero, huc, hdusf, hduc, ?_⟩
  have hrel := (squarefree_mul_iff.mp hdusf).1
  exact Ideal.isUnit_iff.mp (hrel (Ideal.dvd_iff_le.mpr le_sup_left)
    (Ideal.dvd_iff_le.mpr le_sup_right))
private lemma valid_pair_of_columns (C : Context Q) {u v : Ideal (𝓞 F)}
    (hu : u ∈ C.columns) (hv : v ∈ C.columns) (huv : u ⊔ v = ⊤)
    (hoff : u*v ≠ ⊤) : Context.ValidPair C (u,v) := by
  obtain ⟨husf, hu0, huc, hdusf, hduc, hdu⟩ := column_spec C hu
  obtain ⟨hvsf, hv0, hvc, hdvsf, hdvc, hdv⟩ := column_spec C hv
  have hclass : Q.cls (C.d*u) = Q.cls (C.d*v) :=
    (Finset.mem_filter.mp hu).2.2.trans (Finset.mem_filter.mp hv).2.2.symm
  have hc : Q.cls u = Q.cls v := by
    letI := Q.instGroup
    rw [Q.cls_mul _ _ C.hdc huc, Q.cls_mul _ _ C.hdc hvc] at hclass
    exact mul_left_cancel hclass
  refine ⟨hu0,hv0,husf,hvsf,huc,hvc,hdusf,hdvsf,hduc,hdvc,huv,?_,hclass,hc,hoff⟩
  exact ((Ideal.isCoprime_iff_sup_eq.mpr hdu).mul_right
    (Ideal.isCoprime_iff_sup_eq.mpr hdv)).sup_eq

theorem pair_mask_split (C : Context Q) (f g : Ideal (𝓞 F))
    (h : Ideal (𝓞 F) → Ideal (𝓞 F) → ℂ) :
    (∑ p ∈ C.pairs, if f ∣ p.1 ∧ g ∣ p.2 then h p.1 p.2 else 0) =
    (∑ u ∈ C.columns.filter (fun u => f ∣ u ∧ u ≠ ⊤),
      ∑ v ∈ C.columns.filter (fun v => g ∣ v), if u ⊔ v = ⊤ then h u v else 0) +
    (∑ u ∈ C.columns.filter (fun u => f ∣ u ∧ u = ⊤),
      ∑ v ∈ C.columns.filter (fun v => g ∣ v ∧ v ≠ ⊤), if u ⊔ v = ⊤ then h u v else 0) := by
  unfold Context.pairs
  rw [Finset.sum_filter, Finset.sum_product]
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  rw [show (0 : ℂ) = ∑ _v ∈ C.columns, (0 : ℂ) from (Finset.sum_const_zero).symm,
    ← Finset.sum_ite_irrel, ← Finset.sum_ite_irrel]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  have hvalid : Context.ValidPair C (u,v) ↔ u ⊔ v = ⊤ ∧ (u ≠ ⊤ ∨ v ≠ ⊤) := by
    constructor
    · intro hp; exact ⟨hp.huv, (offdiag_iff u v).mp hp.offDiagonal⟩
    · rintro ⟨huv,hoff⟩; exact valid_pair_of_columns C hu hv huv ((offdiag_iff u v).mpr hoff)
  simp only [hvalid]
  by_cases hf : f ∣ u <;> by_cases hg : g ∣ v <;>
    by_cases huv : u ⊔ v = ⊤ <;> by_cases hu0 : u = ⊤ <;> by_cases hv0 : v = ⊤ <;>
    simp [hf,hg,huv,hu0,hv0]

end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.SupportedPairMask

end

end

section
noncomputable section
open scoped NumberField Classical BigOperators
namespace DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.SupportedRows
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F)}
variable {Q : DedekindZetaZeroFree.QuadraticHeckeFamily F c}
def energy (C : Context Q) (f : Ideal (𝓞 F)) : ℝ :=
  ∑ u ∈ C.columns, if f ∣ u then (2:ℝ)^(UniqueFactorizationMonoid.normalizedFactors u).toFinset.card * ‖C.lam (C.d*u)‖^2 else 0
private lemma column_spec_local (C : Context Q) {u : Ideal (𝓞 F)} (hu : u ∈ C.columns) :
    Squarefree u ∧ u ≠ ⊥ ∧ u ⊔ c = ⊤ ∧ Squarefree (C.d*u) ∧
    (C.d*u) ⊔ c = ⊤ ∧ C.d ⊔ u = ⊤ := by
  obtain ⟨huA, huM, huG⟩ := Finset.mem_filter.mp hu
  obtain ⟨husf, huc, -⟩ := (Sieve.mem_idealAdmissibleFinset F c _ u).mp huA
  obtain ⟨hdusf, hduc, -⟩ := (Sieve.mem_paperShell F c C.N (C.d*u)).mp huM
  refine ⟨husf, husf.ne_zero, huc, hdusf, hduc, ?_⟩
  have hrel := (squarefree_mul_iff.mp hdusf).1
  exact Ideal.isUnit_iff.mp (hrel (Ideal.dvd_iff_le.mpr le_sup_left)
    (Ideal.dvd_iff_le.mpr le_sup_right))
private lemma finite_coprime_sum_bound
    (R U V : Finset (Ideal (𝓞 F)))
    (hU : ∀ u ∈ U, u ≠ ⊥) (hV : ∀ v ∈ V, v ≠ ⊥)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hUA : ∀ z : Ideal (𝓞 F) → ℂ, (∑ r ∈ R, ‖∑ u ∈ U, z u * (Q.χ u) r‖^2) ≤ A * ∑ u ∈ U, ‖z u‖^2)
    (hVB : ∀ z : Ideal (𝓞 F) → ℂ, (∑ r ∈ R, ‖∑ v ∈ V, z v * (Q.χ v) r‖^2) ≤ B * ∑ v ∈ V, ‖z v‖^2)
    (x y : Ideal (𝓞 F) → ℂ) :
    (∑ r ∈ R, ‖∑ u ∈ U, ∑ v ∈ V, if u ⊔ v = ⊤ then
      x u * star (y v) * (Q.χ u) r * star ((Q.χ v) r) else 0‖) ≤
      Real.sqrt (A*B) * Real.sqrt
        ((∑ u ∈ U, (2:ℝ)^(UniqueFactorizationMonoid.normalizedFactors u).toFinset.card * ‖x u‖^2) *
         (∑ v ∈ V, (2:ℝ)^(UniqueFactorizationMonoid.normalizedFactors v).toFinset.card * ‖y v‖^2)) := by
  have h := Sieve.DivisorSeparation.rectangle_operator_bound Q
    {⊤} {⊤} R U V hU hV A B hA hB
    (by intro d hd z; have hd' : d = ⊤ := Finset.mem_singleton.mp hd; subst d; simpa using hUA z)
    (by intro d hd z; have hd' : d = ⊤ := Finset.mem_singleton.mp hd; subst d; simpa using hVB z) x y
  simp only [Sieve.DivisorSeparation.idealDivisorRectangle, Finset.sum_singleton,
    Finset.card_singleton, Nat.cast_one, one_mul] at h
  have htop : ∀ u : Ideal (𝓞 F), (⊤ : Ideal (𝓞 F)) ∣ u := fun u =>
    by simpa only [← Ideal.one_eq_top] using one_dvd u
  have hfilter : ∀ u : Ideal (𝓞 F), ({⊤} : Finset (Ideal (𝓞 F))).filter (fun d => d ∣ u) = {⊤} := by
    intro u; apply Finset.filter_eq_self.mpr
    intro d hd; rw [Finset.mem_singleton.mp hd]; exact htop u
  simp only [htop, and_true, hfilter, Finset.card_singleton,
    Nat.cast_one, mul_one, starRingEnd_apply] at h
  rw [mul_assoc (A*B)] at h
  have hs := Real.le_sqrt_of_sq_le h
  simpa only [Real.sqrt_mul (mul_nonneg hA hB)] using hs
private lemma coprime_filtered_bound
    (C : Context Q) (R V₁ V₂ : Finset (Ideal (𝓞 F)))
    (f₁ f₂ : Ideal (𝓞 F))
    (hV₁ : V₁ ⊆ C.columns) (hV₂ : V₂ ⊆ C.columns)
    (hf₁ : ∀ u ∈ V₁, f₁ ∣ u) (hf₂ : ∀ u ∈ V₂, f₂ ∣ u)
    (U₁ U₂ : ℝ) (hU₁ : 0 ≤ U₁) (hU₂ : 0 ≤ U₂)
    (hop₁ : ∀ z : Ideal (𝓞 F) → ℂ, (∑ a ∈ R, ‖∑ u ∈ V₁, z u * (Q.χ u) a‖^2) ≤ U₁ * ∑ u ∈ V₁, ‖z u‖^2)
    (hop₂ : ∀ z : Ideal (𝓞 F) → ℂ, (∑ a ∈ R, ‖∑ u ∈ V₂, z u * (Q.χ u) a‖^2) ≤ U₂ * ∑ u ∈ V₂, ‖z u‖^2)
    (x y : Ideal (𝓞 F) → ℂ)
    (hx : ∀ u ∈ C.columns, ‖x u‖ ≤ ‖C.lam (C.d*u)‖) (hy : ∀ u ∈ C.columns, ‖y u‖ ≤ ‖C.lam (C.d*u)‖) :
    (∑ a ∈ R, ‖∑ u ∈ V₁, ∑ v ∈ V₂, if u ⊔ v = ⊤ then
      x u * star (y v) *
        (Q.χ u) a * star ((Q.χ v) a) else 0‖) ≤
      Real.sqrt (U₁*U₂) * Real.sqrt (energy C f₁ * energy C f₂) := by
  have he : ∀ (V : Finset (Ideal (𝓞 F))) (f : Ideal (𝓞 F)) (z : Ideal (𝓞 F) → ℂ),
      V ⊆ C.columns → (∀ u ∈ V, f ∣ u) → (∀ u ∈ C.columns, ‖z u‖ ≤ ‖C.lam (C.d*u)‖) →
      (∑ u ∈ V, (2:ℝ)^(UniqueFactorizationMonoid.normalizedFactors u).toFinset.card *
        ‖z u‖^2) ≤ energy C f := by
    intro V f z hV hf hz
    unfold energy
    apply Finset.sum_le_sum_of_injOn (fun u => u)
    · intro u hu v hv heq; exact heq
    · intro u hu; exact hV (by simpa using hu)
    · intro u hu
      rw [if_pos (hf u hu)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (norm_nonneg _) (hz u (hV hu)) 2
    · intros; split_ifs <;> positivity
  have hh := finite_coprime_sum_bound R V₁ V₂
    (fun u hu => (column_spec_local C (hV₁ hu)).2.1)
    (fun u hu => (column_spec_local C (hV₂ hu)).2.1)
    U₁ U₂ hU₁ hU₂ hop₁ hop₂
    x y
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  apply mul_le_mul (he V₁ f₁ x hV₁ hf₁ hx) (he V₂ f₂ y hV₂ hf₂ hy)
  · positivity
  · unfold energy; positivity

def coreBlock (C : Context Q) (f₁ f₂ : Ideal (𝓞 F))
    (x y : Ideal (𝓞 F) → ℂ) (r : Ideal (𝓞 F)) : ℂ :=
  ∑ p ∈ C.pairs, if f₁ ∣ p.1 ∧ f₂ ∣ p.2 then
    x p.1 * star (y p.2) * (Q.χ p.1) r * star ((Q.χ p.2) r) else 0

theorem core_divisible_pair_bound (D : Sieve.AllIndexNormalizedFamilyData Q) :
    ∃ A : ℝ, 0 < A ∧ ∀ C : Context Q, C.D = D → 1 ≤ C.N →
    ∀ B P₁ P₂ : ℝ, 1 ≤ B → 1 ≤ P₁ → 1 ≤ P₂ →
    ∀ f₁ f₂ : Ideal (𝓞 F), f₁ ≠ ⊥ → f₂ ≠ ⊥ → P₁ ≤ norm f₁ → P₂ ≤ norm f₂ →
    ∀ R : Finset (Ideal (𝓞 F)), R ⊆ Sieve.idealAdmissibleFinset F c (2*B) →
    ∀ x y : Ideal (𝓞 F) → ℂ,
    (∀ u ∈ C.columns, ‖x u‖ ≤ ‖C.lam (C.d*u)‖) →
    (∀ u ∈ C.columns, ‖y u‖ ≤ ‖C.lam (C.d*u)‖) →
    (∑ r ∈ R, ‖coreBlock C f₁ f₂ x y r‖) ≤
      A * Real.sqrt (ErrorRectangles.U Q B (C.N/(norm C.d*P₁)) *
        ErrorRectangles.U Q B (C.N/(norm C.d*P₂))) *
        Real.sqrt (energy C f₁ * energy C f₂) := by
  by_cases hex : ∃ C : Context Q, C.D = D
  · obtain ⟨C₀,hC₀⟩ := hex
    have core : D.bad = c := by rw [← hC₀]; exact C₀.core
    obtain ⟨A,hA,hop⟩ := DivisiblePrefix.realized_divisible_column_U D core
    refine ⟨2*A, by linarith, ?_⟩
    intro C hCD hN B P₁ P₂ hB hP₁ hP₂ f₁ f₂ hf₁ hf₂ hPf₁ hPf₂ R hR x y hx hy
    let V₁ := C.columns.filter (fun u => f₁ ∣ u ∧ u ≠ ⊤)
    let V₂ := C.columns.filter (fun u => f₂ ∣ u)
    let V₃ := C.columns.filter (fun u => f₁ ∣ u ∧ u = ⊤)
    let V₄ := C.columns.filter (fun u => f₂ ∣ u ∧ u ≠ ⊤)
    let U₁ := A * ErrorRectangles.U Q B (C.N/(norm C.d*P₁))
    let U₂ := A * ErrorRectangles.U Q B (C.N/(norm C.d*P₂))
    have hU : ∀ P, 0 ≤ A * ErrorRectangles.U Q B (C.N/(norm C.d*P)) := by
      intro P; exact mul_nonneg (by linarith) (Real.sSup_nonneg' ⟨0,Or.inl rfl,le_rfl⟩)
    have hOp : ∀ P f, 1 ≤ P → f ≠ ⊥ → P ≤ norm f →
        ∀ V : Finset (Ideal (𝓞 F)), V ⊆ C.columns → (∀ u ∈ V, f ∣ u) →
        ∀ z : Ideal (𝓞 F) → ℂ,
        (∑ r ∈ R, ‖∑ u ∈ V, z u * (Q.χ u) r‖^2) ≤
          A * ErrorRectangles.U Q B (C.N/(norm C.d*P)) * ∑ u ∈ V, ‖z u‖^2 := by
      intro P f hP hf hPf V hV hfV z

      by_cases hne : V.Nonempty
      · obtain ⟨u,hu⟩ := hne
        obtain ⟨husf,hu0,huc,-⟩ := column_spec_local C (hV hu)
        have hfsf := husf.squarefree_of_dvd (hfV u hu)
        have hfc : f ⊔ c = ⊤ := eq_top_iff.mpr (huc ▸ sup_le_sup_right (Ideal.dvd_iff_le.mp (hfV u hu)) c)
        have hh := hop C hCD hN B P hB hP f hf hfsf hfc hPf R V hR hV
          (fun _ => 1) (fun _ => 1) z (by simp) (by simp)
        simp only [one_mul,mul_one] at hh
        have he : ∀ r, (∑ u ∈ V, if f ∣ u then z u * (Q.χ u) r else 0) = ∑ u ∈ V, z u * (Q.χ u) r := by
          intro r; apply Finset.sum_congr rfl; intro u hu; rw [if_pos (hfV u hu)]
        have heE : (∑ u ∈ V, if f ∣ u then ‖z u‖^2 else 0) = ∑ u ∈ V, ‖z u‖^2 := by
          apply Finset.sum_congr rfl; intro u hu; rw [if_pos (hfV u hu)]
        simpa only [he,heE] using hh
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    have h₁ := coprime_filtered_bound C R V₁ V₂ f₁ f₂
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (fun u hu => (Finset.mem_filter.mp hu).2.1)
      (fun u hu => (Finset.mem_filter.mp hu).2)
      U₁ U₂ (hU _) (hU _)
      (hOp P₁ f₁ hP₁ hf₁ hPf₁ V₁ (Finset.filter_subset _ _) (fun u hu => (Finset.mem_filter.mp hu).2.1))
      (hOp P₂ f₂ hP₂ hf₂ hPf₂ V₂ (Finset.filter_subset _ _) (fun u hu => (Finset.mem_filter.mp hu).2)) x y hx hy
    have h₂ := coprime_filtered_bound C R V₃ V₄ f₁ f₂
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (fun u hu => (Finset.mem_filter.mp hu).2.1)
      (fun u hu => (Finset.mem_filter.mp hu).2.1)
      U₁ U₂ (hU _) (hU _)
      (hOp P₁ f₁ hP₁ hf₁ hPf₁ V₃ (Finset.filter_subset _ _) (fun u hu => (Finset.mem_filter.mp hu).2.1))
      (hOp P₂ f₂ hP₂ hf₂ hPf₂ V₄ (Finset.filter_subset _ _) (fun u hu => (Finset.mem_filter.mp hu).2.1)) x y hx hy
    have hsqrt : Real.sqrt (U₁*U₂) = A * Real.sqrt
        (ErrorRectangles.U Q B (C.N/(norm C.d*P₁)) * ErrorRectangles.U Q B (C.N/(norm C.d*P₂))) := by
      dsimp [U₁,U₂]
      rw [show (A*ErrorRectangles.U Q B (C.N/(norm C.d*P₁)))*(A*ErrorRectangles.U Q B (C.N/(norm C.d*P₂))) =
        A^2 * (ErrorRectangles.U Q B (C.N/(norm C.d*P₁))*ErrorRectangles.U Q B (C.N/(norm C.d*P₂))) by ring,
        Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq (by linarith : 0 ≤ A)]
    calc
      _ ≤ (∑ r ∈ R, ‖∑ u ∈ V₁, ∑ v ∈ V₂, if u ⊔ v = ⊤ then x u * star (y v) * (Q.χ u) r * star ((Q.χ v) r) else 0‖) +
        (∑ r ∈ R, ‖∑ u ∈ V₃, ∑ v ∈ V₄, if u ⊔ v = ⊤ then x u * star (y v) * (Q.χ u) r * star ((Q.χ v) r) else 0‖) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro r hr
          unfold coreBlock
          rw [SupportedPairMask.pair_mask_split C f₁ f₂ (fun u v =>
            x u * star (y v) * (Q.χ u) r * star ((Q.χ v) r))]
          exact norm_add_le _ _
      _ ≤ _ := add_le_add h₁ h₂
      _ = _ := by rw [hsqrt]; ring
  · refine ⟨1,zero_lt_one,?_⟩
    intro C hC
    exact False.elim (hex ⟨C,hC⟩)
end DedekindZetaZeroFree.LargeSieve.Bilinear.ExplicitTerms.SupportedRows

end

end

end
