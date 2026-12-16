-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Data.Finset.Sym
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.NormalizedSexticPowerIdentities
section









namespace DedekindZetaZeroFree.FiniteGauss

variable {k : Type*} [Field k] [Fintype k]

noncomputable def gaussPower (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (j : ℕ) : ℂ :=
  gaussSum (χ ^ j) ψ

noncomputable def normalizedGaussPower
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (j : ℕ) : ℂ :=
  gaussPower χ ψ j / (Real.sqrt (Fintype.card k) : ℂ)

theorem gaussPower_two_mul_four
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ)
    (hQ : Fintype.card k % 12 = 1) (hχ : orderOf χ = 6) (hψ : ψ ≠ 1) :
    gaussPower χ ψ 2 * gaussPower χ ψ 4 = (Fintype.card k : ℂ) := by
  have ho : orderOf (χ ^ 2) = 3 := by
    rw [orderOf_pow' _ (by norm_num : (2 : ℕ) ≠ 0), hχ]
    norm_num
  have hn : χ ^ 2 ≠ 1 :=
    pow_ne_one_of_lt_orderOf (by norm_num) (by omega)
  have hv : (χ ^ 2) (-1) = 1 :=
    MulChar.val_neg_one_eq_one_of_odd_order (by decide : Odd 3) (by
      rw [← pow_mul]
      norm_num
      exact hχ ▸ pow_orderOf_eq_one χ)
  have H := gaussSum_mul_gaussSum_pow_orderOf_sub_one hn
    (AddChar.IsPrimitive.of_ne_one hψ)
  simpa [gaussPower, ho, ← pow_mul, hv] using H

theorem gaussPower_two_sq
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ)
    (hQ : Fintype.card k % 12 = 1) (hχ : orderOf χ = 6) (hψ : ψ ≠ 1) :
    gaussPower χ ψ 2 ^ 2 = jacobiSum (χ ^ 2) (χ ^ 2) * gaussPower χ ψ 4 := by
  have hn : χ ^ 2 * χ ^ 2 ≠ 1 := by
    rw [← pow_add]
    exact pow_ne_one_of_lt_orderOf (by norm_num) (by omega)
  have H := (jacobiSum_mul_nontrivial hn ψ).symm
  rw [← pow_add] at H
  simpa only [gaussPower, pow_two, mul_comm] using H

theorem normalizedGaussPower_two_cube
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ)
    (hQ : Fintype.card k % 12 = 1) (hχ : orderOf χ = 6) (hψ : ψ ≠ 1) :
    normalizedGaussPower χ ψ 2 ^ 3 =
      jacobiSum (χ ^ 2) (χ ^ 2) / (Real.sqrt (Fintype.card k) : ℂ) := by
  have hpos : (0 : ℝ) < Fintype.card k := by
    exact_mod_cast Fintype.card_pos
  have hs : (Real.sqrt (Fintype.card k) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hpos).ne'
  have hs2 : (Real.sqrt (Fintype.card k) : ℂ) ^ 2 = Fintype.card k := by
    norm_cast
    exact Real.sq_sqrt hpos.le
  have h1 := gaussPower_two_mul_four χ ψ hQ hχ hψ
  have h2 := gaussPower_two_sq χ ψ hQ hχ hψ
  have hg : gaussPower χ ψ 2 ^ 3 =
      jacobiSum (χ ^ 2) (χ ^ 2) * Fintype.card k := by
    calc
      _ = gaussPower χ ψ 2 ^ 2 * gaussPower χ ψ 2 := by ring
      _ = _ := by rw [h2, mul_assoc, mul_comm (gaussPower χ ψ 4), h1]
  unfold normalizedGaussPower
  rw [div_pow]
  apply (div_eq_div_iff (pow_ne_zero _ hs) hs).2
  rw [hg]
  rw [show (Real.sqrt (Fintype.card k) : ℂ) ^ 3 =
    (Fintype.card k : ℂ) * (Real.sqrt (Fintype.card k) : ℂ) by
      rw [pow_succ, hs2]]
  ring

private lemma quad_unique (η θ : MulChar k ℂ) (hη : η ^ 2 = 1) (hθ : θ ^ 2 = 1)
    (hnη : η ≠ 1) (hnθ : θ ≠ 1) : η = θ := by
 obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
 have hv (ξ : MulChar k ℂ) (hs : ξ ^ 2 = 1) (hn : ξ ≠ 1) : ξ g = -1 := by
  have h1 : ξ g ≠ 1 := by
   intro h
   apply hn
   exact (MulChar.eq_iff hg ξ 1).mpr (by simpa using h)
  have h2 : ξ g ^ 2 = 1 := by rw [← MulChar.pow_apply_coe, hs, MulChar.one_apply_coe]
  exact (sq_eq_one_iff.mp h2).resolve_left h1
 exact (MulChar.eq_iff hg η θ).mpr ((hv η hη hnη).trans (hv θ hθ hnθ).symm)
private lemma char_ne_two (hQ : Fintype.card k % 12 = 1) : ringChar k ≠ 2 := by
 intro h
 have H := FiniteField.even_card_of_char_two h
 omega
private lemma count (χ : MulChar k ℂ) (hQ : Fintype.card k % 12 = 1) (hχ : orderOf χ = 6) (t : k) [DecidableEq k] :
 ((Finset.univ.filter fun x : k => x ^ 2 = t).card : ℂ) = (χ ^ 3) t + 1 := by
 classical
 have hs : (χ ^ 3) ^ 2 = 1 := by rw [← pow_mul]; norm_num; exact hχ ▸ pow_orderOf_eq_one χ
 let θ := (quadraticChar k).ringHomComp (Int.castRingHom ℂ)
 have hθ : θ ^ 2 = 1 := by
  dsimp [θ]
  rw [MulChar.ringHomComp_pow, (quadraticChar_isQuadratic k).sq_eq_one, MulChar.ringHomComp_one]
 have hnθ : θ ≠ 1 := (MulChar.ringHomComp_ne_one_iff (by intro a b h; change (a : ℂ) = b at h; exact_mod_cast h)).mpr (quadraticChar_ne_one (char_ne_two hQ))
 have he := quad_unique (χ ^ 3) θ hs hθ (pow_ne_one_of_lt_orderOf (by norm_num) (by omega)) hnθ
 rw [he]
 have H := quadraticChar_card_sqrts (char_ne_two hQ) t
 have H' := congrArg (fun z : ℤ => (z : ℂ)) H
 simpa [θ, MulChar.ringHomComp_apply] using H'

private lemma jac_dup (χ : MulChar k ℂ) (hQ : Fintype.card k % 12 = 1) (hχ : orderOf χ = 6) :
 jacobiSum χ χ = star (χ (4 : k)) * jacobiSum (χ ^ 3) χ := by
 classical
 have h2 : (2 : k) ≠ 0 := by
  intro h
  exact char_ne_two hQ (CharP.ringChar_of_prime_eq_zero Nat.prime_two h)
 have h4 : (4 : k) ≠ 0 := by
  have : (4 : k) = 2 * 2 := by ring
  rw [this]; exact mul_ne_zero h2 h2
 have hχ4 : χ (4 : k) ≠ 0 := χ.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr h4)
 have hs : (∑ y : k, χ (1 - y ^ 2)) = jacobiSum (χ ^ 3) χ := by
  have H := Finset.sum_fiberwise (Finset.univ : Finset k) (fun y : k => y ^ 2)
    (fun y : k => χ (1 - y ^ 2))
  have hf (t : k) : (∑ y ∈ Finset.univ.filter (fun y : k => y ^ 2 = t), χ (1 - y ^ 2)) =
       ((χ ^ 3) t + 1) * χ (1 - t) := by
   calc
    _ = ∑ y ∈ Finset.univ.filter (fun y : k => y ^ 2 = t), χ (1 - t) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [(Finset.mem_filter.mp hy).2]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, count χ hQ hχ t]
  simp_rw [hf] at H
  rw [← H]
  simp only [add_mul]
  simp only [Finset.sum_add_distrib, one_mul, jacobiSum]
  have hz : (∑ t : k, χ (1 - t)) = 0 := by
   rw [show (∑ t : k, χ (1 - t)) = ∑ t : k, χ t from (Equiv.subLeft (1 : k)).sum_comp χ]
   exact MulChar.sum_eq_zero_of_ne_one (pow_one χ ▸ pow_ne_one_of_lt_orderOf (by norm_num) (by omega))
  rw [hz, add_zero]
 have ha : jacobiSum χ χ = star (χ (4 : k)) * ∑ y : k, χ (1 - y ^ 2) := by
  rw [jacobiSum, Finset.mul_sum]
  have he : ∑ x : k, χ x * χ (1 - x) = ∑ y : k, χ ((1 - y) / 2) * χ (1 - (1 - y) / 2) := by
   let e : k ≃ k := (Equiv.subLeft 1).trans (Equiv.mulRight₀ (2 : k)⁻¹ (inv_ne_zero h2))
   simpa [e, div_eq_mul_inv] using (e.sum_comp (fun x : k => χ x * χ (1 - x))).symm
  rw [he]
  apply Finset.sum_congr rfl
  intro y _
  rw [← map_mul]
  have hr : (1 - y) / 2 * (1 - (1 - y) / 2) = (1 - y ^ 2) / 4 := by
   field_simp
   <;> ring
  rw [hr, div_eq_mul_inv, map_mul, MulChar.star_apply', MulChar.inv_apply']
  ring
 rw [ha, hs]
private lemma gauss_dup (χ : MulChar k ℂ) (ψ : AddChar k ℂ)
 (hQ : Fintype.card k % 12 = 1) (hχ : orderOf χ = 6) (hψ : ψ ≠ 1) :
 gaussPower χ ψ 1 * gaussPower χ ψ 4 = star (χ (4 : k)) * gaussPower χ ψ 2 * gaussPower χ ψ 3 := by
 have hn : χ ≠ 1 := by
  intro h; simp [h] at hχ
 have hn2 : χ * χ ≠ 1 := by
  rw [← pow_two]
  exact pow_ne_one_of_lt_orderOf (by norm_num) (by omega)
 have hn4 : χ ^ 3 * χ ≠ 1 := by
  rw [← pow_succ]
  exact pow_ne_one_of_lt_orderOf (by norm_num) (by omega)
 have H1 := jacobiSum_mul_nontrivial hn2 ψ
 have H2 := jacobiSum_mul_nontrivial hn4 ψ
 rw [← pow_two, jac_dup χ hQ hχ] at H1
 rw [← pow_succ] at H2
 have hQ0 : (Fintype.card k : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
 have hg := gaussSum_ne_zero_of_nontrivial hQ0 hn (AddChar.IsPrimitive.of_ne_one hψ)
 unfold gaussPower
 simp only [pow_one]
 apply mul_right_cancel₀ hg
 calc
  gaussSum χ ψ * gaussSum (χ ^ 4) ψ * gaussSum χ ψ =
   gaussSum (χ ^ 4) ψ * (gaussSum χ ψ * gaussSum χ ψ) := by ring
  _ = gaussSum (χ ^ 4) ψ * (gaussSum (χ ^ 2) ψ * (star (χ (4:k)) * jacobiSum (χ ^ 3) χ)) := by rw [H1]
  _ = star (χ (4:k)) * gaussSum (χ ^ 2) ψ * (gaussSum (χ ^ 4) ψ * jacobiSum (χ ^ 3) χ) := by ring
  _ = _ := by rw [H2]; ring

theorem normalizedGaussPower_sextic_duplication
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ)
    (hQ : Fintype.card k % 12 = 1) (hχ : orderOf χ = 6) (hψ : ψ ≠ 1) :
    normalizedGaussPower χ ψ 1 * normalizedGaussPower χ ψ 2 =
      star (χ (4 : k)) * normalizedGaussPower χ ψ 3 *
        normalizedGaussPower χ ψ 2 ^ 3 := by
 have hpos : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
 have hs : (Real.sqrt (Fintype.card k) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hpos).ne'
 have hs2 : (Real.sqrt (Fintype.card k) : ℂ) ^ 2 = Fintype.card k := by
  norm_cast; exact Real.sq_sqrt hpos.le
 have H1 := gauss_dup χ ψ hQ hχ hψ
 have H2 := gaussPower_two_mul_four χ ψ hQ hχ hψ
 have H : gaussPower χ ψ 1 * gaussPower χ ψ 2 * (Fintype.card k : ℂ) =
    star (χ (4:k)) * gaussPower χ ψ 3 * gaussPower χ ψ 2 ^ 3 := by
  calc
   _ = gaussPower χ ψ 1 * gaussPower χ ψ 4 * gaussPower χ ψ 2 ^ 2 := by rw [← H2]; ring
   _ = _ := by rw [H1]; ring
 unfold normalizedGaussPower
 field_simp
 rw [hs2]
 linear_combination H

end DedekindZetaZeroFree.FiniteGauss

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.FiniteQuadraticNormalization
section







namespace DedekindZetaZeroFree

noncomputable def finiteQuadraticPolarization {G : Type*} [AddCommGroup G] (Q : G → Circle)
    (x y : G) : Circle :=
  Q (x + y) / (Q x * Q y)

theorem weil_finite_quadratic_gauss_modulus
    {G : Type*} [AddCommGroup G] [Fintype G] (Q : G → Circle)
    (hQzero : Q 0 = 1)
    (hBleft : ∀ x x' y : G,
      finiteQuadraticPolarization Q (x + x') y =
        finiteQuadraticPolarization Q x y * finiteQuadraticPolarization Q x' y)
    (hBright : ∀ x y y' : G,
      finiteQuadraticPolarization Q x (y + y') =
        finiteQuadraticPolarization Q x y * finiteQuadraticPolarization Q x y')
    (hBnondegenerate : ∀ x : G, x ≠ 0 →
      ∃ y : G, finiteQuadraticPolarization Q x y ≠ 1) :
    ‖∑ x : G, (Q x : ℂ)‖ ^ 2 = (Fintype.card G : ℝ) := by
  classical
  have hsum (h : G) :
      ∑ y : G, (finiteQuadraticPolarization Q h y : ℂ) =
        if h = 0 then (Fintype.card G : ℂ) else 0 := by
    by_cases hh : h = 0
    · subst h
      simp [finiteQuadraticPolarization, hQzero]
    · obtain ⟨y₀, hy₀⟩ := hBnondegenerate h hh
      have hc : (finiteQuadraticPolarization Q h y₀ : ℂ) ≠ 1 := by
        intro heq
        apply hy₀
        exact Circle.coe_injective heq
      have htranslate :
          (finiteQuadraticPolarization Q h y₀ : ℂ) *
            ∑ y : G, (finiteQuadraticPolarization Q h y : ℂ) =
            ∑ y : G, (finiteQuadraticPolarization Q h y : ℂ) := by
        rw [Finset.mul_sum]
        exact Fintype.sum_equiv (Equiv.addLeft y₀) _ _ fun y ↦ by
          exact (congrArg (fun z : Circle ↦ (z : ℂ)) (hBright h y₀ y)).symm
      simpa [hh] using eq_zero_of_mul_eq_self_left hc htranslate
  have hterm (h y : G) : (Q (h + y) : ℂ) * star (Q y : ℂ) =
      (Q h : ℂ) * (finiteQuadraticPolarization Q h y : ℂ) := by
    change (Q (h + y) : ℂ) * (starRingEnd ℂ) (Q y : ℂ) = _
    erw [← Circle.coe_inv_eq_conj]
    have heq : Q (h + y) * (Q y)⁻¹ = Q h * finiteQuadraticPolarization Q h y := by
      unfold finiteQuadraticPolarization
      simp only [div_eq_mul_inv, mul_inv_rev]
      calc
        Q (h + y) * (Q y)⁻¹ = (Q h * (Q h)⁻¹) * (Q (h + y) * (Q y)⁻¹) := by rw [mul_inv_cancel, one_mul]
        _ = Q h * (Q (h + y) * ((Q y)⁻¹ * (Q h)⁻¹)) := by ac_rfl
    exact congrArg (fun z : Circle ↦ (z : ℂ)) heq
  have hc : ((‖∑ x : G, (Q x : ℂ)‖ ^ 2 : ℝ) : ℂ) = (Fintype.card G : ℂ) := by
    rw [Complex.ofReal_pow]
    erw [← Complex.mul_conj']
    rw [map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      ∑ y : G, ∑ x : G, (Q x : ℂ) * star (Q y : ℂ) =
          ∑ y : G, ∑ h : G, (Q (h + y) : ℂ) * star (Q y : ℂ) := by
        congr 1
        funext y
        exact (Equiv.sum_comp (Equiv.addRight y) _).symm
      _ = ∑ h : G, (Q h : ℂ) * ∑ y : G, (finiteQuadraticPolarization Q h y : ℂ) := by
        simp_rw [hterm]
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      _ = (Fintype.card G : ℂ) := by simp [hsum, hQzero]
  exact_mod_cast hc

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.SexticPairPhaseCancellation
section







namespace DedekindZetaZeroFree.SexticPairwiseExponent

theorem exponent (e₁ e₂ l₁ l₂ : ℕ) :
    2 * (e₁ + 3 * l₁) * (e₂ + 3 * l₂) + 4 * e₁ * e₂ =
      6 * (e₁ * e₂ + e₁ * l₂ + e₂ * l₁ + 3 * l₁ * l₂) := by
  ring

theorem raw_phase_cancel (β γ : ℂ) (hβγ : β = γ) (hβ : β ^ 6 = 1)
    (t₁ t₂ k₁ k₂ : ℕ) :
    β ^ ((t₁ : ℤ) * k₂ + ((t₁ : ℤ) - k₁) * t₂) *
      γ ^ ((t₂ : ℤ) * k₁ + ((t₂ : ℤ) - k₂) * t₁) =
        β ^ (2 * t₁ * t₂) := by
  subst hβγ
  have hβ0 : β ≠ 0 := by
    intro h
    rw [h] at hβ
    norm_num at hβ
  rw [← zpow_add₀ hβ0]
  have hA : ((t₁ : ℤ) * k₂ + ((t₁ : ℤ) - k₁) * t₂) +
      ((t₂ : ℤ) * k₁ + ((t₂ : ℤ) - k₂) * t₁) = (2 * t₁ * t₂ : ℕ) := by
    push_cast
    ring
  rw [hA, zpow_natCast]

end DedekindZetaZeroFree.SexticPairwiseExponent

end
