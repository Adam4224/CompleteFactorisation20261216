-- Modified for the Lean 4.36.0 release, 15 December 2026. Upstream attribution and terms in vendor/README.md.
module
/-
Copyright (c) 2026 Antonio Mennillo.
SPDX-License-Identifier: AGPL-3.0-or-later
-/
public import Mathlib

@[expose] public section

/-!
# The count of ideals of given norm in a quadratic field

The hypothesis `ConteggioIdeali K chi8` is proved for `K = ℚ(√2)`, where the number of integral
ideals of norm `n` is `Σ_{d ∣ n} χ₈(d)`.

The general part holds for every Dedekind domain that is free and finite over `ℤ`.

* `card_absNorm_mul_di_coprimi` — the count of ideals is multiplicative on coprime norms.
* `card_absNorm_potenza_di_primo` — the ideals of norm `p ^ k` are counted from the list of the
  primes containing `p`, with their norms.
* `contaIdeali`, `contaIdeali_moltiplicativa` — the count as a multiplicative arithmetic function.

The quadratic part holds for every number field and every Dirichlet character.

* `SpezzamentoQuadratico K χ` — the splitting law of primes dictated by `χ`.
* `conteggioIdeali_di_spezzamento` — `SpezzamentoQuadratico K χ → ConteggioIdeali K χ`.

The case `ℚ(√2)` is treated for a field of degree 2 with an integer `θ` of square `2`.

* `spezzamentoQuadratico_sqrt2`, `conteggioIdeali_sqrt2`.
* `conteggioIdeali_modello` — the concrete model `ℚ[X]/(X² − 2)`.
* `ERH_Qsqrt2_da_tetto_archi` — the final implication, with the bound on the arcs as single
  premise. Conditional: the premise is not proved here.
-/

open NumberField Ideal

namespace ArcsBound

/-! ## 1. Multiplicativity of the count on coprime norms -/

section Generale

variable {S : Type*} [CommRing S]

/-- [two ideals with coprime integers are comaximal] · RUNG — · CLOSED · — · further: —
Classical. If `m ∈ A`, `n ∈ B` and `m`, `n` are coprime, then `A ⊔ B = ⊤`, by Bézout's identity. -/
theorem sup_eq_top_di_coprimi {A B : Ideal S} {m n : ℕ} (h : m.Coprime n)
    (hA : (m : S) ∈ A) (hB : (n : S) ∈ B) : A ⊔ B = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr h
  have h1 : (1 : S) = (u : S) * (m : S) + (v : S) * (n : S) := by
    have := congrArg (Int.cast : ℤ → S) huv
    push_cast at this
    exact this.symm
  rw [h1]
  exact add_mem (Ideal.mem_sup_left (A.mul_mem_left _ hA)) (Ideal.mem_sup_right (B.mul_mem_left _ hB))

variable [IsDedekindDomain S]

/-- [a factor is recovered from the product] · RUNG — · CLOSED · — · further: —
Classical. If `A` has norm `m` and `B` has norm `n`, with `m`, `n` coprime, then
`A = A·B ⊔ (m)`. -/
theorem fattore_dal_prodotto {m n : ℕ} (h : m.Coprime n) {A B : Ideal S}
    (hA : absNorm A = m) (hB : absNorm B = n) : A = A * B ⊔ span {(m : S)} := by
  have hmA : (m : S) ∈ A := hA ▸ absNorm_mem A
  have hnB : (n : S) ∈ B := hB ▸ absNorm_mem B
  have hle : span {(m : S)} ≤ A := (Ideal.span_singleton_le_iff_mem A).mpr hmA
  have htop : B ⊔ span {(m : S)} = ⊤ :=
    sup_eq_top_di_coprimi h.symm hnB (Ideal.mem_span_singleton_self _)
  refine le_antisymm ?_ (sup_le Ideal.mul_le_left hle)
  calc A = A * (B ⊔ span {(m : S)}) := by rw [htop, Ideal.mul_top]
    _ = A * B ⊔ A * span {(m : S)} := Ideal.mul_sup _ _ _
    _ ≤ A * B ⊔ span {(m : S)} := sup_le_sup_left Ideal.mul_le_right _

variable [Module.Free ℤ S] [Module.Finite ℤ S]

/-- [norm of the `m`-primary part] · RUNG — · CLOSED · — · further: —
Classical. If `L` has norm `m·n` with `m`, `n` coprime and nonzero, then `L` is the product of
`L ⊔ (m)` and `L ⊔ (n)`, of norms `m` and `n`. -/
theorem scomposizione_coprima {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n)
    {L : Ideal S} (hL : absNorm L = m * n) :
    (L ⊔ span {(m : S)}) * (L ⊔ span {(n : S)}) = L ∧
      absNorm (L ⊔ span {(m : S)}) = m ∧ absNorm (L ⊔ span {(n : S)}) = n := by
  set I := L ⊔ span {(m : S)} with hI
  set J := L ⊔ span {(n : S)} with hJ
  have hmn : ((m * n : ℕ) : S) ∈ L := hL ▸ absNorm_mem L
  have hIJ : I ⊔ J = ⊤ :=
    sup_eq_top_di_coprimi h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hprod : I * J = L := by
    refine le_antisymm ?_ ?_
    · rw [hI, hJ, Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
      refine sup_le (sup_le Ideal.mul_le_left ?_) (sup_le ?_ ?_)
      · show _ ≤ L
        exact Ideal.mul_le_left
      · show _ ≤ L
        exact Ideal.mul_le_right
      · rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
        simpa using hmn
    · rw [Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr hIJ)]
      exact le_inf le_sup_left le_sup_left
  have hab : absNorm I * absNorm J = m * n := by rw [← map_mul, hprod, hL]
  have ha : absNorm I ∣ m := by
    have h1 : absNorm I ∣ m ^ Module.finrank ℤ S := by
      rw [← absNorm_span_natCast]
      exact absNorm_dvd_absNorm_of_le le_sup_right
    have h2 : (absNorm I).Coprime n := Nat.Coprime.coprime_dvd_left h1 (h.pow_left _)
    exact h2.dvd_of_dvd_mul_right (hab ▸ dvd_mul_right _ _)
  have hb : absNorm J ∣ n := by
    have h1 : absNorm J ∣ n ^ Module.finrank ℤ S := by
      rw [← absNorm_span_natCast]
      exact absNorm_dvd_absNorm_of_le le_sup_right
    have h2 : (absNorm J).Coprime m := Nat.Coprime.coprime_dvd_left h1 (h.symm.pow_left _)
    exact h2.dvd_of_dvd_mul_left (hab ▸ dvd_mul_left _ _)
  have ha' := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) ha
  have hb' := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hb
  have hmpos := Nat.pos_of_ne_zero hm
  have hnpos := Nat.pos_of_ne_zero hn
  refine ⟨hprod, ?_, ?_⟩
  · by_contra hne
    have : absNorm I < m := lt_of_le_of_ne ha' hne
    nlinarith
  · by_contra hne
    have : absNorm J < n := lt_of_le_of_ne hb' hne
    nlinarith

/-- [multiplicativity of the count of ideals on coprime norms] · RUNG — · CLOSED · — · further: —
Classical. In a Dedekind domain free and finite over `ℤ`, for `m`, `n` coprime and nonzero the
ideals of norm `m·n` are as many as the pairs of ideals of norms `m` and `n`, and the bijection is
`(I, J) ↦ I·J`. -/
theorem card_absNorm_mul_di_coprimi (S : Type*) [CommRing S] [IsDedekindDomain S]
    [Module.Free ℤ S] [Module.Finite ℤ S] {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : m.Coprime n) :
    Nat.card {I : Ideal S // absNorm I = m * n} =
      Nat.card {I : Ideal S // absNorm I = m} * Nat.card {I : Ideal S // absNorm I = n} := by
  rw [← Nat.card_prod]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun x : {I : Ideal S // absNorm I = m} × {I : Ideal S // absNorm I = n} =>
      (⟨x.1.1 * x.2.1, by rw [map_mul, x.1.2, x.2.2]⟩ : {I : Ideal S // absNorm I = m * n}))
    ⟨?_, ?_⟩)
  · rintro ⟨⟨I, hI⟩, ⟨J, hJ⟩⟩ ⟨⟨I', hI'⟩, ⟨J', hJ'⟩⟩ hEq
    simp only [Subtype.mk.injEq] at hEq
    have h1 : I = I' := by
      rw [fattore_dal_prodotto h hI hJ, fattore_dal_prodotto h hI' hJ', hEq]
    have h2 : J = J' := by
      rw [fattore_dal_prodotto h.symm hJ hI, fattore_dal_prodotto h.symm hJ' hI', mul_comm J I,
        mul_comm J' I', hEq]
    simp [h1, h2]
  · rintro ⟨L, hL⟩
    obtain ⟨hprod, hI, hJ⟩ := scomposizione_coprima hm hn h hL
    exact ⟨⟨⟨_, hI⟩, ⟨_, hJ⟩⟩, Subtype.ext hprod⟩

end Generale

/-! ## 2. The ideals whose norm is a prime power -/

section PotenzeDiPrimo

variable {S : Type*} [CommRing S] [IsDedekindDomain S]

/-- [norm of a product of powers] · RUNG — · CLOSED · — · further: —
Classical. If `P i` has norm `p ^ f i`, the product `∏ P i ^ e i` has norm `p ^ Σ e i · f i`. -/
theorem absNorm_prod_potenze {ι : Type*} [Fintype ι] (p : ℕ) (P : ι → Ideal S) (f : ι → ℕ)
    (hnorm : ∀ i, absNorm (P i) = p ^ f i) (e : ι → ℕ) :
    absNorm (∏ i, P i ^ e i) = p ^ ∑ i, e i * f i := by
  rw [map_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, hnorm, ← pow_mul, mul_comm]

/-- [the exponents are read off the product] · RUNG — · CLOSED · — · further: —
Classical. For pairwise distinct primes, `e ↦ ∏ P i ^ e i` is injective, by unique factorisation
of ideals. -/
theorem prod_potenze_iniettiva {ι : Type*} [Fintype ι] (P : ι → Ideal S)
    (hinj : Function.Injective P) (hprime : ∀ i, Prime (P i)) :
    Function.Injective (fun e : ι → ℕ => ∏ i, P i ^ e i) := by
  classical
  intro e e' h
  funext j
  have key : ∀ e : ι → ℕ, Multiset.count (P j)
      (UniqueFactorizationMonoid.normalizedFactors (∏ i, P i ^ e i)) = e j := by
    intro e
    have h1 : ∏ i, P i ^ e i = (∑ i, e i • ({P i} : Multiset (Ideal S))).prod := by
      rw [Multiset.prod_sum]
      simp [Multiset.prod_nsmul]
    rw [h1, UniqueFactorizationMonoid.normalizedFactors_prod_of_prime]
    · rw [Multiset.count_sum']
      simp [Multiset.count_nsmul, Multiset.count_singleton, hinj.eq_iff]
    · intro Q hQ
      rw [Multiset.mem_sum] at hQ
      obtain ⟨i, -, hi⟩ := hQ
      have := Multiset.mem_of_mem_nsmul hi
      rw [Multiset.mem_singleton] at this
      exact this ▸ hprime i
  have h' : ∏ i, P i ^ e i = ∏ i, P i ^ e' i := h
  rw [← key e, ← key e', h']

/-- [the ideals of norm `p ^ k` from the list of the primes above `p`] · RUNG — · CLOSED · — · further: —
Classical. In a Dedekind domain, let `P : ι → Ideal S` be the list without repetitions of the prime
ideals containing the prime `p`, with `absNorm (P i) = p ^ f i`. Then the ideals of norm `p ^ k`
are as many as the exponent vectors `e : ι → ℕ` with `Σ e i · f i = k`, and the bijection is
`e ↦ ∏ P i ^ e i`. -/
theorem card_absNorm_potenza_di_primo {ι : Type*} [Fintype ι] {p : ℕ} (hp : p.Prime)
    (P : ι → Ideal S) (f : ι → ℕ) (hinj : Function.Injective P) (hprime : ∀ i, (P i).IsPrime)
    (hnorm : ∀ i, absNorm (P i) = p ^ f i)
    (hall : ∀ Q : Ideal S, Q.IsPrime → (p : S) ∈ Q → ∃ i, P i = Q) (k : ℕ) :
    Nat.card {I : Ideal S // absNorm I = p ^ k} =
      Nat.card {e : ι → ℕ // ∑ i, e i * f i = k} := by
  classical
  have hne : ∀ i, P i ≠ ⊥ := fun i h0 =>
    pow_ne_zero (f i) hp.ne_zero ((hnorm i).symm.trans (by rw [h0, absNorm_bot]))
  have hpr : ∀ i, Prime (P i) := fun i => Ideal.prime_of_isPrime (hne i) (hprime i)
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun e : {e : ι → ℕ // ∑ i, e i * f i = k} =>
      (⟨∏ i, P i ^ e.1 i, by rw [absNorm_prod_potenze p P f hnorm, e.2]⟩ :
        {I : Ideal S // absNorm I = p ^ k})) ⟨?_, ?_⟩)
  · intro e e' h
    exact Subtype.ext (prod_potenze_iniettiva P hinj hpr (congrArg Subtype.val h))
  · rintro ⟨I, hI⟩
    have hI0 : I ≠ ⊥ := fun h0 =>
      pow_ne_zero k hp.ne_zero (hI.symm.trans (by rw [h0, absNorm_bot]))
    set m := UniqueFactorizationMonoid.normalizedFactors I with hm_def
    have hm : ∀ Q ∈ m, ∃ i, P i = Q := by
      intro Q hQ
      have hQp : Prime Q := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
      have hle : I ≤ Q :=
        Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ)
      have hQprime := Ideal.isPrime_of_prime hQp
      have hmem : ((p ^ k : ℕ) : S) ∈ Q := hle (hI ▸ absNorm_mem I)
      push_cast at hmem
      exact hall Q hQprime (hQprime.mem_of_pow_mem k hmem)
    have hprod : ∏ i, P i ^ Multiset.count (P i) m = I := by
      rw [← Ideal.prod_normalizedFactors_eq_self hI0, ← hm_def,
        Finset.prod_multiset_count_of_subset m (Finset.univ.image P) (by
          intro Q hQ
          obtain ⟨i, rfl⟩ := hm Q (Multiset.mem_toFinset.mp hQ)
          simp),
        Finset.prod_image (fun i _ j _ h => hinj h)]
    have hsum : ∑ i, Multiset.count (P i) m * f i = k := by
      have := absNorm_prod_potenze p P f hnorm (fun i => Multiset.count (P i) m)
      rw [hprod, hI] at this
      exact (Nat.pow_right_injective hp.two_le this).symm
    exact ⟨⟨_, hsum⟩, Subtype.ext hprod⟩

/-- [exponent vectors, two primes of degree 1] · RUNG — · CLOSED · — · further: —
Classical. The pairs of naturals with sum `k` are `k + 1` in number. -/
theorem card_esponenti_due (k : ℕ) :
    Nat.card {e : Fin 2 → ℕ // ∑ i, e i * 1 = k} = k + 1 := by
  rw [← Nat.card_fin (k + 1)]
  refine Nat.card_congr
    { toFun := fun e => ⟨e.1 0, by have := e.2; simp [Fin.sum_univ_two] at this; omega⟩
      invFun := fun i => ⟨![i.1, k - i.1], by simp [Fin.sum_univ_two]; omega⟩
      left_inv := ?_
      right_inv := fun i => by simp }
  rintro ⟨e, he⟩
  simp only [Fin.sum_univ_two, mul_one] at he
  ext j
  fin_cases j
  · simp
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    omega

/-- [exponent vectors, a single prime of degree `d`] · RUNG — · CLOSED · — · further: —
Classical. There is an exponent `e` with `e · d = k` if and only if `d ∣ k`, and then it is unique. -/
theorem card_esponenti_uno {d : ℕ} (hd : d ≠ 0) (k : ℕ) :
    Nat.card {e : Unit → ℕ // ∑ i, e i * d = k} = if d ∣ k then 1 else 0 := by
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨fun _ => c, by simp [mul_comm]⟩, ?_⟩
    rintro ⟨e, he⟩
    simp only [Finset.univ_unique, Finset.sum_singleton] at he
    ext u
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd) (he.trans (mul_comm d c))
  · rw [Nat.card_eq_zero]
    left
    constructor
    rintro ⟨e, he⟩
    simp only [Finset.univ_unique, Finset.sum_singleton] at he
    exact h ⟨e default, by rw [← he, mul_comm]⟩

end PotenzeDiPrimo

/-! ## 3. The count as an arithmetic function -/

section Conta

/-- [the count of ideals as an arithmetic function] · RUNG — · — · — · further: —
Definition. `n ↦ #{I : absNorm I = n}` for `n ≠ 0`, and `0` at `0`. -/
noncomputable def contaIdeali (S : Type*) [CommRing S] [IsDedekindDomain S] :
    ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else (Nat.card {I : Ideal S // absNorm I = n} : ℂ), by simp⟩

variable (S : Type*) [CommRing S] [IsDedekindDomain S]

/-- [value of the count away from zero] · RUNG — · CLOSED · — · further: —
Ours. For `n ≠ 0`, `contaIdeali S n` is the number of ideals of norm `n`. -/
theorem contaIdeali_apply {n : ℕ} (hn : n ≠ 0) :
    contaIdeali S n = (Nat.card {I : Ideal S // absNorm I = n} : ℂ) := by
  simp [contaIdeali, hn]

/-- [the count of ideals is multiplicative] · RUNG — · CLOSED · — · further: —
Classical. In a Dedekind domain free and finite over `ℤ`, `n ↦ #{I : absNorm I = n}` is a
multiplicative arithmetic function. -/
theorem contaIdeali_moltiplicativa [Module.Free ℤ S] [Module.Finite ℤ S] :
    (contaIdeali S).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨?_, ?_⟩
  · have h1 : Nat.card {I : Ideal S // absNorm I = 1} = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      exact ⟨⟨⊤, by simp⟩, fun ⟨I, hI⟩ => Subtype.ext (absNorm_eq_one_iff.mp hI)⟩
    rw [contaIdeali_apply S one_ne_zero, h1, Nat.cast_one]
  · intro m n hm hn h
    rw [contaIdeali_apply S (mul_ne_zero hm hn), contaIdeali_apply S hm, contaIdeali_apply S hn,
      card_absNorm_mul_di_coprimi S hm hn h, Nat.cast_mul]

end Conta

end ArcsBound
