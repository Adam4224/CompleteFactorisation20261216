-- Modified for the Lean 4.36.0 release, 15 December 2026. Upstream attribution and terms in vendor/README.md.
module
/-
Copyright (c) 2026 Antonio Mennillo.
SPDX-License-Identifier: AGPL-3.0-or-later
-/
public import ArcsBound.ConteggioIdeali

@[expose] public section

/-!
# The Dedekind zeta function of a cyclotomic field as the product of the primitive `L`-functions

For a number field `K` with `IsCyclotomicExtension {q} ℚ K`, `q ≠ 0` arbitrary, the number of
integral ideals of `𝓞 K` of norm `n` is the `n`-th coefficient of the Dirichlet convolution of all
the Dirichlet characters modulo `q`, each replaced by its primitive character. Hence
`ζ_K(s) = Π_{χ mod q} L(s, χ_prim)` for `Re s > 1`.

Proved here, with no named hypothesis.

* Local series. `serieLocale p a = Σ_k a(p^k) T^k` is multiplicative for the Dirichlet convolution
  (`serieLocale_mul`, `serieLocale_prod`).
* Combinatorics. `card_esponenti_eq_coeff`. The number of exponent vectors `e` with
  `Σ e_i·f_i = k` is the coefficient of `T^k` in `Π_i (1 − T^{f_i})⁻¹`.
* Finite-group lemma. `prod_uno_meno_carattere`. For a finite commutative monoid `M` and a unit
  `a` of order `f`, `Π_χ (1 − χ(a)·T) = (1 − T^f)^{|Mˣ|/f}`.
* Primitive characters at a prime. `prod_primitivi_al_primo`. If `q = p^a·m` with `p ∤ m`, then
  `Π_{χ mod q} (1 − χ_prim(p)·T) = (1 − T^f)^{φ(m)/f}`, `f` the order of `p` modulo `m`. The
  characters whose conductor is divisible by `p` contribute the factor `1`.
* Bridge from the primes over `p`. `serieLocale_contaIdeali_primesOver`. For every number field,
  the local series of the ideal count is the inverse of `Π_{P ∣ p} (1 − T^{f(P)})`.
* Cyclotomic fields. `serieLocale_contaIdeali_ciclotomico`. For `q = p^a·m`, `p ∤ m`, the local
  series of the ideal count is the inverse of `(1 − T^f)^{φ(m)/f}`. Ramified primes are included,
  and the inertia degree and the number of primes over `p` are read off the general ramification
  theorems for cyclotomic fields.
* `conteggio_ciclotomico` (general `q`), `conteggio_ciclotomico_primo`,
  `conteggio_ciclotomico_potenza_di_primo` give the identity of coefficients.
* `conteggio_non_ramificato`, `conteggio_ramificato_potenza_di_primo`,
  `convoluzionePrimitivi_ramificato` make the two sides explicit at a single prime.
* `dedekindZeta_ciclotomico`, the identity `ζ_K(s) = Π_χ L(s, χ_prim)` for `Re s > 1`.
* `ERH_ciclotomica_dai_tetti`, the implication from the premise `TettiPrimitivi`.

The combinatorial ingredient goes through formal power series. Both the ideal side and the
character side are shown to be inverses of the same polynomial `(1 − T^f)^g`.

`NumberField.dedekindZeta` is the Dirichlet series itself, defined for `Re s > 1`, so the zeros in
the critical strip are read on the product, which continues it.
-/

open NumberField Ideal

namespace ArcsBound

instance conduttore_neZero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

/-! ## 1. The local series of an arithmetic function at a prime -/

/-- Definition. The local series at `p` of an arithmetic function `a`, the formal power series
`Σ_k a(p^k)·T^k`. -/
noncomputable def serieLocale (p : ℕ) (a : ArithmeticFunction ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => a (p ^ k)

/-- Ours (unfolding). The `k`-th coefficient of the local series at `p` is `a(p^k)`. -/
theorem coeff_serieLocale (p : ℕ) (a : ArithmeticFunction ℂ) (k : ℕ) :
    PowerSeries.coeff k (serieLocale p a) = a (p ^ k) := by
  simp [serieLocale]

/-- Classical. The local series of the unit of the Dirichlet convolution is `1`. -/
theorem serieLocale_one {p : ℕ} (hp : p.Prime) : serieLocale p 1 = 1 := by
  ext k
  rw [coeff_serieLocale, PowerSeries.coeff_one, ArithmeticFunction.one_apply]
  simp [hp.ne_one]

/-- Classical. At a prime `p` the local series turns the Dirichlet convolution into the product of
power series, since the divisors of `p^k` are the powers `p^j`, `j ≤ k`. -/
theorem serieLocale_mul {p : ℕ} (hp : p.Prime) (a b : ArithmeticFunction ℂ) :
    serieLocale p (a * b) = serieLocale p a * serieLocale p b := by
  ext k
  rw [coeff_serieLocale, PowerSeries.coeff_mul, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => a x * b y), Nat.sum_divisors_prime_pow hp,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (serieLocale p a) * PowerSeries.coeff j (serieLocale p b))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [coeff_serieLocale, coeff_serieLocale, Nat.pow_div hjk hp.pos]

/-- Classical. The local series of a finite Dirichlet convolution is the product of the local
series. -/
theorem serieLocale_prod {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι)
    (a : ι → ArithmeticFunction ℂ) :
    serieLocale p (∏ i ∈ s, a i) = ∏ i ∈ s, serieLocale p (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [serieLocale_one hp]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, serieLocale_mul hp, ih]

/-- Ours. Two power series with a common inverse are equal. -/
theorem eq_di_inverso_comune {A B u : PowerSeries ℂ} (hA : A * u = 1) (hB : B * u = 1) :
    A = B := by
  calc A = A * (B * u) := by rw [hB, mul_one]
    _ = B * (A * u) := by ring
    _ = B := by rw [hA, mul_one]

/-! ## 2. Exponent vectors and the geometric series -/

/-- Definition. The geometric series `Σ_j T^{d·j}`, whose coefficient of `T^k` is `1` when `d ∣ k`
and `0` otherwise. For `d ≠ 0` it is the inverse of `1 − T^d`. -/
noncomputable def serieGeometrica (d : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun j => if d ∣ j then 1 else 0

/-- Classical. For `d ≠ 0`, `(Σ_j T^{d·j})·(1 − T^d) = 1`. -/
theorem serieGeometrica_mul {d : ℕ} (hd : d ≠ 0) :
    serieGeometrica d * (1 - PowerSeries.X ^ d) = 1 := by
  ext k
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one]
  simp only [serieGeometrica, PowerSeries.coeff_mk]
  by_cases hk : d ≤ k
  · have h1 : (d ∣ k - d) ↔ d ∣ k := by
      constructor
      · intro h; have := Nat.dvd_add h (dvd_refl d); rwa [Nat.sub_add_cancel hk] at this
      · intro h; exact Nat.dvd_sub h (dvd_refl d)
    have hk0 : k ≠ 0 := by omega
    simp [hk, h1, hk0]
  · have hk' : k < d := not_le.mp hk
    by_cases hk0 : k = 0
    · subst hk0; simp [hk]
    · have : ¬ d ∣ k := fun h => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h) hk
      simp [hk, this, hk0]

/-- Classical. For `d ≠ 0`, `(Σ_j T^{d·j})^g·(1 − T^d)^g = 1`. -/
theorem serieGeometrica_pow_mul {d : ℕ} (hd : d ≠ 0) (g : ℕ) :
    serieGeometrica d ^ g * (1 - PowerSeries.X ^ d) ^ g = 1 := by
  rw [← mul_pow, serieGeometrica_mul hd, one_pow]

/-- Classical. The number of exponent vectors `e : ι → ℕ` with `Σ e_i·f_i = k`, all `f_i ≠ 0`, is
the coefficient of `T^k` in the product of the geometric series `Π_i Σ_j T^{f_i·j}`, that is in
`Π_i (1 − T^{f_i})⁻¹`. Proof by the coefficient formula of a finite product of power series. -/
theorem card_esponenti_eq_coeff {ι : Type*} [Fintype ι] (f : ι → ℕ) (hf : ∀ i, f i ≠ 0) (k : ℕ) :
    (Nat.card {e : ι → ℕ // ∑ i, e i * f i = k} : ℂ) =
      PowerSeries.coeff k (∏ i, serieGeometrica (f i)) := by
  classical
  rw [PowerSeries.coeff_prod]
  have h1 : ∀ l : ι →₀ ℕ, ∏ i, PowerSeries.coeff (l i) (serieGeometrica (f i)) =
      if ∀ i, f i ∣ l i then (1 : ℂ) else 0 := by
    intro l
    simp only [serieGeometrica, PowerSeries.coeff_mk]
    rw [Finset.prod_ite_zero]
    simp
  simp only [h1]
  rw [Finset.sum_boole]
  congr 1
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr
    { toFun := fun e => ⟨Finsupp.equivFunOnFinite.symm (fun i => e.1 i * f i), ?_⟩
      invFun := fun l => ⟨fun i => l.1 i / f i, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
    exact ⟨⟨by simpa using e.2, Finset.subset_univ _⟩, fun i => by simp⟩
  · have hl := l.2
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl
    exact (Finset.sum_congr rfl fun i _ => Nat.div_mul_cancel (hl.2 i)).trans hl.1.1
  · rintro ⟨e, he⟩
    ext i
    simp [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (hf i))]
  · rintro ⟨l, hl⟩
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl
    ext i
    simp [Nat.div_mul_cancel (hl.2 i)]

/-! ## 3. The finite-group lemma -/

open Polynomial in
/-- Classical. For `f ≠ 0`, `Π_{z^f = 1} (1 − z·T) = 1 − T^f` over `ℂ`. -/
theorem prod_radici_unita {f : ℕ} (hf : f ≠ 0) :
    ∏ z ∈ nthRootsFinset f (1 : ℂ), (1 - C z * X) = 1 - X ^ f := by
  apply Polynomial.funext
  intro t
  rw [eval_prod]
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_pow]
  by_cases ht : t = 0
  · subst ht; simp [hf]
  · have hζ := Complex.isPrimitiveRoot_exp f hf
    have h := congrArg (eval t⁻¹) (X_pow_sub_one_eq_prod (Nat.pos_of_ne_zero hf) hζ)
    rw [eval_prod] at h
    simp only [eval_sub, eval_pow, eval_X, eval_one, eval_C] at h
    calc ∏ z ∈ nthRootsFinset f (1 : ℂ), (1 - z * t)
        = ∏ z ∈ nthRootsFinset f (1 : ℂ), (t * (t⁻¹ - z)) :=
          Finset.prod_congr rfl fun z _ => by field_simp
      _ = t ^ f * (t⁻¹ ^ f - 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, hζ.card_nthRootsFinset, h]
      _ = 1 - t ^ f := by
          rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ ht, one_pow]

open Polynomial in
/-- Classical. Finite-group lemma. For a finite commutative monoid `M` and a unit `a` of order
`f`, the product over all the multiplicative characters `χ : M → ℂ` is
`Π_χ (1 − χ(a)·T) = (1 − T^f)^{|Mˣ|/f}`. The evaluation `χ ↦ χ(a)` is a group homomorphism, its
fibres have the same size, its image consists of `f`-th roots of unity, and it contains all of
them because the characters separate the powers of `a`. -/
theorem prod_uno_meno_carattere {M : Type*} [CommMonoid M] [Finite M] [Fintype (MulChar M ℂ)]
    (a : Mˣ) :
    ∏ χ : MulChar M ℂ, (1 - C (χ a) * X : ℂ[X]) =
      (1 - X ^ orderOf a) ^ (Nat.card Mˣ / orderOf a) := by
  classical
  set f := orderOf a with hf
  have hf0 : f ≠ 0 := (orderOf_pos a).ne'
  let ev : MulChar M ℂ →* ℂˣ :=
    (MonoidHom.eval a).comp (MulChar.mulEquivToUnitHom : MulChar M ℂ ≃* (Mˣ →* ℂˣ)).toMonoidHom
  have hev : ∀ χ : MulChar M ℂ, ((ev χ : ℂˣ) : ℂ) = χ a := fun χ => by
    simp [ev, MonoidHom.eval, MulChar.mulEquivToUnitHom]
  set T : Finset ℂˣ := Finset.univ.image ev with hT
  set c := (Finset.univ.filter fun χ : MulChar M ℂ => ev χ = 1).card with hc
  have hfib : ∀ u ∈ T, (Finset.univ.filter fun χ : MulChar M ℂ => ev χ = u).card = c := by
    intro u hu
    obtain ⟨χ, -, rfl⟩ := Finset.mem_image.mp hu
    exact MonoidHom.card_fiber_eq_of_mem_range ev ⟨χ, rfl⟩ ⟨1, map_one ev⟩
  have hprod : ∏ χ : MulChar M ℂ, (1 - C (χ a) * X : ℂ[X]) =
      (∏ u ∈ T, (1 - C (u : ℂ) * X)) ^ c := by
    rw [← Finset.prod_pow]
    have h := Finset.prod_comp (s := (Finset.univ : Finset (MulChar M ℂ)))
      (fun u : ℂˣ => (1 - C (u : ℂ) * X : ℂ[X])) ev
    simp only [hev] at h
    rw [h]
    exact Finset.prod_congr rfl fun u hu => by rw [hfib u hu]
  have hcard : T.card * c = Nat.card Mˣ := by
    rw [← MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity M ℂ, Nat.card_eq_fintype_card,
      ← Finset.card_univ, Finset.card_eq_sum_card_image ev Finset.univ,
      Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hsub : T.image Units.val ⊆ nthRootsFinset f (1 : ℂ) := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨χ, -, rfl⟩ := Finset.mem_image.mp hu
    rw [mem_nthRootsFinset (Nat.pos_of_ne_zero hf0), hev, ← map_pow, ← Units.val_pow_eq_pow_val,
      pow_orderOf_eq_one, Units.val_one, map_one]
  have himg : (T.image Units.val).card = T.card :=
    Finset.card_image_of_injective _ Units.val_injective
  have hTcard : T.card = f := by
    apply le_antisymm
    · calc T.card = (T.image Units.val).card := himg.symm
        _ ≤ (nthRootsFinset f (1 : ℂ)).card := Finset.card_le_card hsub
        _ = f := (Complex.isPrimitiveRoot_exp f hf0).card_nthRootsFinset
    · have hTpos : 0 < T.card :=
        Finset.card_pos.mpr ⟨ev 1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      apply Nat.le_of_dvd hTpos
      rw [hf]
      apply orderOf_dvd_of_pow_eq_one
      by_contra hne
      have hne' : ((a ^ T.card : Mˣ) : M) ≠ 1 := by
        intro h
        exact hne (Units.ext h)
      obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity M ℂ hne'
      apply hχ
      have hr : Nat.card ev.range = T.card := by
        rw [← Set.ncard_coe_finset T, hT, Finset.coe_image, Finset.coe_univ, Set.image_univ,
          ← MonoidHom.coe_range]
        exact Nat.card_coe_set_eq _
      have h1 : (ev χ) ^ T.card = 1 := by
        have h2 : (⟨ev χ, χ, rfl⟩ : ev.range) ^ Nat.card ev.range = 1 := pow_card_eq_one'
        rw [hr] at h2
        exact congrArg Subtype.val h2
      rw [Units.val_pow_eq_pow_val, map_pow, ← hev, ← Units.val_pow_eq_pow_val, h1, Units.val_one]
  have hT2 : T.image Units.val = nthRootsFinset f (1 : ℂ) :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [(Complex.isPrimitiveRoot_exp f hf0).card_nthRootsFinset, himg, hTcard])
  rw [hprod, ← Finset.prod_image (s := T) (g := Units.val)
      (f := fun z => (1 - C z * X : ℂ[X])) (fun _ _ _ _ h => Units.val_injective h),
    hT2, prod_radici_unita hf0]
  congr 1
  rw [← hcard, hTcard, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hf0)]

/-- Ours. For `p` coprime to `m ≠ 0`, the class of `p` modulo `m` has positive order. -/
theorem ordine_positivo {m : ℕ} [NeZero m] {p : ℕ} (hcop : p.Coprime m) :
    0 < orderOf (p : ZMod m) := by
  rw [← ZMod.coe_unitOfCoprime p hcop, orderOf_units]
  exact orderOf_pos _

open Polynomial in
/-- Classical. The character side at an unramified prime. For `m ≠ 0` and `p` coprime to `m`,
`Π_{ψ mod m} (1 − ψ(p)·T) = (1 − T^f)^{φ(m)/f}`, with `f` the order of `p` modulo `m`. It is the
finite-group lemma for the unit group of `ℤ/m`. -/
theorem prod_caratteri_al_primo {m : ℕ} [NeZero m] {p : ℕ} (hcop : p.Coprime m) :
    ∏ ψ : DirichletCharacter ℂ m, (1 - C (ψ (p : ZMod m)) * X : ℂ[X]) =
      (1 - X ^ orderOf (p : ZMod m)) ^ (m.totient / orderOf (p : ZMod m)) := by
  have h := prod_uno_meno_carattere (M := ZMod m) (ZMod.unitOfCoprime p hcop)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at h
  have ho : orderOf (ZMod.unitOfCoprime p hcop) = orderOf (p : ZMod m) := by
    rw [← orderOf_units, ZMod.coe_unitOfCoprime]
  rw [ho] at h
  simpa using h

/-! ## 4. Primitive characters at a prime -/

section Caratteri

/-- Classical. If `χ` modulo `n` is induced by `χ₀` modulo `d`, then on the integers coprime to
`d` the primitive character of `χ` takes the values of `χ₀`, since both induce `χ` and the conductor of
`χ` divides `d`. -/
theorem primitivo_di_fattorizzato {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) {d : ℕ}
    (hd : d ∣ n) (χ₀ : DirichletCharacter ℂ d) (h : χ = DirichletCharacter.changeLevel hd χ₀)
    {x : ℕ} (hx : x.Coprime d) :
    χ.primitiveCharacter (x : ZMod χ.conductor) = χ₀ (x : ZMod d) := by
  have hc : χ.conductor ∣ d := χ.conductor_dvd_of_mem_conductorSet ⟨hd, χ₀, h⟩
  have h0 : DirichletCharacter.changeLevel hc χ.primitiveCharacter = χ₀ := by
    apply DirichletCharacter.changeLevel_injective hd
    rw [← DirichletCharacter.changeLevel_trans,
      DirichletCharacter.changeLevel_primitiveCharacter, h]
  have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ.primitiveCharacter hc (a := (x : ℤ))
    (Nat.isCoprime_iff_coprime.mpr hx)
  rw [h0] at h1
  simpa using h1.symm

/-- Classical. If `χ` modulo `n` is induced by a primitive character `χ₀` modulo `d`, then the
primitive character of `χ` takes the values of `χ₀` on every natural number, since the conductor of `χ`
is `d` and both vanish on the integers not coprime to `d`. -/
theorem primitivo_di_primitivo {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) {d : ℕ}
    (hd : d ∣ n) (χ₀ : DirichletCharacter ℂ d) (hprim : χ₀.IsPrimitive)
    (h : χ = DirichletCharacter.changeLevel hd χ₀) (x : ℕ) :
    χ.primitiveCharacter (x : ZMod χ.conductor) = χ₀ (x : ZMod d) := by
  by_cases hx : x.Coprime d
  · exact primitivo_di_fattorizzato χ hd χ₀ h hx
  · have hcond : χ.conductor = d := by
      rw [h, DirichletCharacter.conductor_changeLevel]
      exact hprim
    rw [MulChar.map_nonunit _ fun hu => hx ((ZMod.isUnit_iff_coprime x d).mp hu),
      MulChar.map_nonunit _ fun hu => hx (hcond ▸ (ZMod.isUnit_iff_coprime x χ.conductor).mp hu)]

/-- Classical. The primitive character of `χ` vanishes at a prime that divides the conductor of
`χ`. This is what makes the Euler factor at a ramified prime correct. -/
theorem primitivo_zero_di_divide {n : ℕ} (χ : DirichletCharacter ℂ n) {p : ℕ} (hp : p.Prime)
    (h : p ∣ χ.conductor) : χ.primitiveCharacter (p : ZMod χ.conductor) = 0 :=
  MulChar.map_nonunit _ fun hu => (ZMod.isUnit_prime_iff_not_dvd hp).mp hu h

/-- Classical. The local series at `p` of a Dirichlet character is the inverse of `1 − χ(p)·T`,
since the character is completely multiplicative. -/
theorem serieLocale_carattere {N : ℕ} (χ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime) :
    serieLocale p (toArithmeticFunction fun n => χ (n : ZMod N)) *
      (1 - PowerSeries.C (χ (p : ZMod N)) * PowerSeries.X) = 1 := by
  ext k
  rw [mul_sub, mul_one, map_sub, ← mul_assoc]
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_mul_X, sub_zero, coeff_serieLocale, PowerSeries.coeff_one]
    simp [toArithmeticFunction]
  | succ k =>
    rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C, coeff_serieLocale,
      coeff_serieLocale, PowerSeries.coeff_one]
    simp [toArithmeticFunction, hp.ne_zero, pow_succ]

/-- Definition. The Dirichlet convolution of all the Dirichlet characters modulo `q`, each replaced
by its primitive character, as an arithmetic function. Its Dirichlet series is
`Π_{χ mod q} L(s, χ_prim)`. -/
noncomputable def convoluzionePrimitivi (q : ℕ) : ArithmeticFunction ℂ :=
  ∏ χ : DirichletCharacter ℂ q,
    toArithmeticFunction fun n => χ.primitiveCharacter (n : ZMod χ.conductor)

/-- Classical. The convolution of the primitive characters is a multiplicative arithmetic
function. -/
theorem convoluzionePrimitivi_moltiplicativa (q : ℕ) :
    (convoluzionePrimitivi q).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_finsetProd _ _ fun χ _ =>
    DirichletCharacter.isMultiplicative_toArithmeticFunction χ.primitiveCharacter

open Polynomial in
/-- Classical. The character side at any prime, ramified or not. Write `q = p^a·m` with `p ∤ m`.
Then `Π_{χ mod q} (1 − χ_prim(p)·T) = (1 − T^f)^{φ(m)/f}`, with `f` the order of `p` modulo `m`.
The characters whose conductor is divisible by `p` contribute the factor `1`; the others are
exactly the characters induced from modulus `m`, and on them `χ_prim(p)` is the value at `p` of
the character modulo `m`. -/
theorem prod_primitivi_al_primo {q : ℕ} [NeZero q] {p a m : ℕ} (hp : p.Prime)
    (hq : q = p ^ a * m) (hm : ¬ p ∣ m) :
    ∏ χ : DirichletCharacter ℂ q,
        (1 - C (χ.primitiveCharacter (p : ZMod χ.conductor)) * X : ℂ[X]) =
      (1 - X ^ orderOf (p : ZMod m)) ^ (m.totient / orderOf (p : ZMod m)) := by
  classical
  have hm0 : NeZero m := ⟨by rintro rfl; exact NeZero.ne q (by rw [hq, mul_zero])⟩
  have hmq : m ∣ q := hq ▸ dvd_mul_left m _
  have hcop : p.Coprime m := (Nat.Prime.coprime_iff_not_dvd hp).mpr hm
  have hinj := DirichletCharacter.changeLevel_injective (R := ℂ) hmq
  have himg : ∏ χ ∈ Finset.univ.image (DirichletCharacter.changeLevel (R := ℂ) hmq),
      (1 - C (χ.primitiveCharacter (p : ZMod χ.conductor)) * X : ℂ[X]) =
      ∏ ψ : DirichletCharacter ℂ m, (1 - C (ψ (p : ZMod m)) * X : ℂ[X]) := by
    rw [Finset.prod_image fun _ _ _ _ h => hinj h]
    refine Finset.prod_congr rfl fun ψ _ => ?_
    rw [primitivo_di_fattorizzato _ hmq ψ rfl hcop]
  rw [← prod_caratteri_al_primo hcop, ← himg]
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun χ _ hχ => ?_
  have hdiv : p ∣ χ.conductor := by
    by_contra hnd
    have hc1 : χ.conductor ∣ p ^ a * m := hq ▸ χ.conductor_dvd_level
    have hc2 : (χ.conductor).Coprime (p ^ a) :=
      Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd).symm
    have hc3 : χ.conductor ∣ m := hc2.dvd_of_dvd_mul_left hc1
    obtain ⟨_, χ₀, hχ₀⟩ :=
      DirichletCharacter.FactorsThrough.mono χ (DirichletCharacter.factorsThrough_conductor χ)
        hc3 hmq
    exact hχ (Finset.mem_image.mpr ⟨χ₀, Finset.mem_univ _, hχ₀.symm⟩)
  rw [primitivo_zero_di_divide χ hp hdiv]
  simp

/-- Classical. The local series at `p` of the convolution of the primitive characters modulo
`q = p^a·m`, `p ∤ m`, is the inverse of `(1 − T^f)^{φ(m)/f}`, with `f` the order of `p` modulo
`m`. -/
theorem serieLocale_convoluzionePrimitivi {q : ℕ} [NeZero q] {p a m : ℕ} (hp : p.Prime)
    (hq : q = p ^ a * m) (hm : ¬ p ∣ m) :
    serieLocale p (convoluzionePrimitivi q) *
      (1 - PowerSeries.X ^ orderOf (p : ZMod m)) ^ (m.totient / orderOf (p : ZMod m)) = 1 := by
  have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ))
    (prod_primitivi_al_primo hp hq hm)
  simp only [map_prod, map_sub, map_mul, map_one, map_pow,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] at h
  rw [← h, convoluzionePrimitivi, serieLocale_prod hp, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun χ _ => serieLocale_carattere _ hp

end Caratteri

/-! ## 5. The ideal side, from the primes over `p` to the local series -/

section Ideali

/-- Classical. In a Dedekind domain, let `P : ι → Ideal S` be the list without repetition of the
prime ideals that contain the prime `p`, with `absNorm (P i) = p ^ f i`. Then the local series at
`p` of the ideal count is the inverse of `Π_i (1 − T^{f i})`. -/
theorem serieLocale_contaIdeali {S : Type*} [CommRing S] [IsDedekindDomain S] {ι : Type*}
    [Fintype ι] {p : ℕ} (hp : p.Prime) (P : ι → Ideal S) (f : ι → ℕ)
    (hinj : Function.Injective P) (hprime : ∀ i, (P i).IsPrime)
    (hnorm : ∀ i, absNorm (P i) = p ^ f i)
    (hall : ∀ Q : Ideal S, Q.IsPrime → (p : S) ∈ Q → ∃ i, P i = Q) :
    serieLocale p (contaIdeali S) * ∏ i, (1 - PowerSeries.X ^ f i) = 1 := by
  have hf : ∀ i, f i ≠ 0 := by
    intro i h0
    have h1 := hnorm i
    rw [h0, pow_zero, absNorm_eq_one_iff] at h1
    exact (hprime i).ne_top h1
  have h1 : serieLocale p (contaIdeali S) = ∏ i, serieGeometrica (f i) := by
    ext k
    rw [coeff_serieLocale, contaIdeali_apply S (pow_ne_zero k hp.ne_zero),
      card_absNorm_potenza_di_primo hp P f hinj hprime hnorm hall k,
      card_esponenti_eq_coeff f hf k]
  rw [h1, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => serieGeometrica_mul (hf i)

/-- Classical. In the ring of integers of a number field, a prime ideal that contains the rational
prime `p` lies over the ideal `(p)` of `ℤ`. -/
theorem liesOver_di_contiene (K : Type*) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime)
    {Q : Ideal (𝓞 K)} (hQ : Q.IsPrime) (hpQ : (p : 𝓞 K) ∈ Q) :
    Q.LiesOver (span {(p : ℤ)}) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [liesOver_iff]
  refine IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime p) IsPrime.ne_top' ?_
  rw [span_singleton_le_iff_mem, mem_comap, algebraMap_int_eq, map_natCast]
  exact hpQ

/-- Classical. Bridge from the primes over `p` to the family-of-primes form, for every number
field. The local series at `p` of the ideal count of `𝓞 K` is the inverse of
`Π_{P ∣ p} (1 − T^{f(P)})`, the product over the primes of `𝓞 K` over `p`, with `f(P)` the inertia
degree. -/
theorem serieLocale_contaIdeali_primesOver (K : Type*) [Field K] [NumberField K] {p : ℕ}
    (hp : p.Prime) :
    serieLocale p (contaIdeali (𝓞 K)) *
      ∏ Q ∈ IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K),
        (1 - PowerSeries.X ^ Q.inertiaDeg ℤ) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : span {(p : ℤ)} ≠ ⊥ := by simpa using hp.ne_zero
  set F := IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K) with hF
  have hmem : ∀ Q : Ideal (𝓞 K), Q ∈ F ↔ Q ∈ primesOver (span {(p : ℤ)}) (𝓞 K) := fun Q =>
    IsDedekindDomain.mem_primesOverFinset_iff hp0 _
  have h := serieLocale_contaIdeali (S := 𝓞 K) (ι := F) hp (fun Q => Q.1)
    (fun Q => Q.1.inertiaDeg ℤ) Subtype.val_injective (fun Q => ((hmem Q.1).mp Q.2).1)
    (fun Q => by
      have := ((hmem Q.1).mp Q.2).1
      have := ((hmem Q.1).mp Q.2).2
      exact (Ideal.pow_inertiaDeg p Q.1).symm)
    (fun Q hQ hpQ => ⟨⟨Q, (hmem Q).mpr ⟨hQ, liesOver_di_contiene K hp hQ hpQ⟩⟩, rfl⟩)
  rwa [Finset.prod_coe_sort F (fun Q : Ideal (𝓞 K) => (1 - PowerSeries.X ^ Q.inertiaDeg ℤ :
    PowerSeries ℂ))] at h

/-- Classical. The ideal side at any prime, ramified or not, for a cyclotomic field. Let `K` be
the `q`-th cyclotomic field and `q = p^a·m` with `p ∤ m`. Every prime of `𝓞 K` over `p` has
inertia degree `f`, the order of `p` modulo `m`, and there are `φ(m)/f` of them; so the local
series at `p` of the ideal count is the inverse of `(1 − T^f)^{φ(m)/f}`. For `a = 0` the prime is
unramified; for `a ≥ 1` its ramification index is `φ(p^a)`. -/
theorem serieLocale_contaIdeali_ciclotomico {q : ℕ} [NeZero q] (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {q} ℚ K] {p a m : ℕ} (hp : p.Prime)
    (hq : q = p ^ a * m) (hm : ¬ p ∣ m) :
    serieLocale p (contaIdeali (𝓞 K)) *
      (1 - PowerSeries.X ^ orderOf (p : ZMod m)) ^ (m.totient / orderOf (p : ZMod m)) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {q} ℚ K
  have hm0 : NeZero m := ⟨by rintro rfl; exact NeZero.ne q (by rw [hq, mul_zero])⟩
  have hp0 : span {(p : ℤ)} ≠ ⊥ := by simpa using hp.ne_zero
  set F := IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K) with hF
  have hmem : ∀ Q : Ideal (𝓞 K), Q ∈ F ↔ Q ∈ primesOver (span {(p : ℤ)}) (𝓞 K) := fun Q =>
    IsDedekindDomain.mem_primesOverFinset_iff hp0 _
  set f := orderOf (p : ZMod m) with hf
  have hcop : p.Coprime m := (Nat.Prime.coprime_iff_not_dvd hp).mpr hm
  have hf0 : 0 < f := ordine_positivo hcop
  have hdeg : ∀ Q ∈ F, Q.inertiaDeg ℤ = f := by
    intro Q hQ
    have := ((hmem Q).mp hQ).1
    have := ((hmem Q).mp hQ).2
    cases a with
    | zero =>
      obtain rfl : q = m := by simpa using hq
      exact IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p K Q hm
    | succ k => exact IsCyclotomicExtension.Rat.inertiaDeg_eq q K Q hq hm
  have hcard : F.card * f = m.totient := by
    have hmain := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
      (span {(p : ℤ)}) (𝓞 K) Gal(K/ℚ)
    rw [IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K, IsCyclotomicExtension.Rat.finrank q K,
      ← IsDedekindDomain.coe_primesOverFinset hp0, Set.ncard_coe_finset] at hmain
    cases a with
    | zero =>
      obtain rfl : q = m := by simpa using hq
      rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p K hm,
        IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K hm, one_mul] at hmain
      exact hmain
    | succ k =>
      rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq q K hq hm,
        IsCyclotomicExtension.Rat.inertiaDegIn_eq q K hq hm, hq,
        Nat.totient_mul (Nat.Coprime.pow_left (k + 1) hcop), Nat.totient_prime_pow_succ hp,
        ← mul_assoc, mul_comm F.card, mul_assoc] at hmain
      exact Nat.eq_of_mul_eq_mul_left
        (Nat.mul_pos (pow_pos hp.pos k) (Nat.sub_pos_of_lt hp.one_lt)) hmain
  have h := serieLocale_contaIdeali_primesOver K hp
  rw [Finset.prod_congr rfl (fun Q hQ => by rw [hdeg Q hQ]), Finset.prod_const] at h
  rwa [← hcard, Nat.mul_div_cancel _ hf0]

end Ideali

/-! ## 6. The identity of coefficients -/

section Teoremi

/-- Classical. For the `q`-th cyclotomic field and every prime `p`, ramified or not, the number of
ideals of norm `p^k` is the coefficient at `p^k` of the convolution of the primitive characters
modulo `q`, because the two local series are inverses of the same polynomial. -/
theorem contaIdeali_ciclotomico_potenza_di_primo {q : ℕ} [NeZero q] (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {q} ℚ K] {p : ℕ} (hp : p.Prime) (k : ℕ) :
    contaIdeali (𝓞 K) (p ^ k) = convoluzionePrimitivi q (p ^ k) := by
  have hq : q = p ^ q.factorization p * (q / p ^ q.factorization p) :=
    (Nat.ordProj_mul_ordCompl_eq_self q p).symm
  have hm : ¬ p ∣ q / p ^ q.factorization p := Nat.not_dvd_ordCompl hp (NeZero.ne q)
  have h := congrArg (PowerSeries.coeff k) (eq_di_inverso_comune
    (serieLocale_contaIdeali_ciclotomico K hp hq hm) (serieLocale_convoluzionePrimitivi hp hq hm))
  rwa [coeff_serieLocale, coeff_serieLocale] at h

/-- Classical. For the `q`-th cyclotomic field the arithmetic function that counts the ideals of
`𝓞 K` by norm is the convolution of the primitive characters modulo `q`, as two multiplicative
functions equal on the prime powers. -/
theorem contaIdeali_ciclotomico {q : ℕ} [NeZero q] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {q} ℚ K] : contaIdeali (𝓞 K) = convoluzionePrimitivi q :=
  (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (contaIdeali_moltiplicativa (𝓞 K)) _ (convoluzionePrimitivi_moltiplicativa q)).mpr
    fun _ k hp => contaIdeali_ciclotomico_potenza_di_primo K hp k

/-- Classical. Stage (c), general modulus. For the `q`-th cyclotomic field `K`, `q ≠ 0`
arbitrary, and every `n ≠ 0`, the number of integral ideals of `𝓞 K` of norm `n` is the `n`-th
coefficient of the Dirichlet convolution of all the Dirichlet characters modulo `q`, each replaced
by its primitive character. The primes that divide `q` are included. -/
theorem conteggio_ciclotomico {q : ℕ} [NeZero q] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {q} ℚ K] (n : ℕ) (hn : n ≠ 0) :
    (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ) = convoluzionePrimitivi q n := by
  rw [← contaIdeali_apply (𝓞 K) hn, contaIdeali_ciclotomico (q := q) K]

/-- Classical. Stage (a), prime modulus. The identity of coefficients for the `q`-th cyclotomic
field with `q` prime. It is the case `q` prime of `conteggio_ciclotomico`. -/
theorem conteggio_ciclotomico_primo {q : ℕ} (hq : q.Prime) (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {q} ℚ K] (n : ℕ) (hn : n ≠ 0) :
    (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ) = convoluzionePrimitivi q n :=
  have : NeZero q := ⟨hq.ne_zero⟩
  conteggio_ciclotomico K n hn

/-- Classical. Stage (b), prime-power modulus. The identity of coefficients for the `ℓ^r`-th
cyclotomic field with `ℓ` prime. It is the case `q = ℓ^r` of `conteggio_ciclotomico`. -/
theorem conteggio_ciclotomico_potenza_di_primo {ℓ : ℕ} (hℓ : ℓ.Prime) (r : ℕ) (K : Type*)
    [Field K] [NumberField K] [IsCyclotomicExtension {ℓ ^ r} ℚ K] (n : ℕ) (hn : n ≠ 0) :
    (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ) = convoluzionePrimitivi (ℓ ^ r) n :=
  have : NeZero (ℓ ^ r) := ⟨pow_ne_zero r hℓ.ne_zero⟩
  conteggio_ciclotomico K n hn

/-- Classical. The unramified primes, made explicit. For the `q`-th cyclotomic field and a prime
`p ∤ q`, the number of ideals of norm `p^k` is the coefficient of `T^k` in `(1 − T^f)^{−φ(q)/f}`,
written as the power `(Σ_j T^{f·j})^{φ(q)/f}` of the geometric series, with `f` the order of `p`
modulo `q`. -/
theorem conteggio_non_ramificato {q : ℕ} [NeZero q] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {q} ℚ K] {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q) (k : ℕ) :
    (Nat.card {I : Ideal (𝓞 K) // absNorm I = p ^ k} : ℂ) =
      PowerSeries.coeff k
        (serieGeometrica (orderOf (p : ZMod q)) ^ (q.totient / orderOf (p : ZMod q))) := by
  have h := serieLocale_contaIdeali_ciclotomico (q := q) K (a := 0) (m := q) hp (by simp) hpq
  have hf := (ordine_positivo ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpq)).ne'
  rw [← contaIdeali_apply (𝓞 K) (pow_ne_zero k hp.ne_zero), ← coeff_serieLocale,
    eq_di_inverso_comune h (serieGeometrica_pow_mul hf _)]

/-- Ours. If a power series is the inverse of the factor attached to modulus `1`, all its
coefficients are `1`, since modulo `1` the order of every class is `1` and `φ(1) = 1`. -/
theorem coeff_di_modulo_uno {A : PowerSeries ℂ} {ℓ : ℕ}
    (h : A * (1 - PowerSeries.X ^ orderOf (ℓ : ZMod 1)) ^
      (Nat.totient 1 / orderOf (ℓ : ZMod 1)) = 1) (k : ℕ) : PowerSeries.coeff k A = 1 := by
  have ho : orderOf (ℓ : ZMod 1) = 1 := orderOf_eq_one_iff.mpr (Subsingleton.elim _ _)
  rw [ho, Nat.totient_one] at h
  rw [eq_di_inverso_comune h (serieGeometrica_pow_mul one_ne_zero (1 / 1))]
  simp [serieGeometrica]

/-- Classical. The ramified prime of a prime-power cyclotomic field, ideal side. In the
`ℓ^(r+1)`-th cyclotomic field the prime `ℓ` is totally ramified, so there is exactly one ideal of
norm `ℓ^k` for every `k`, the `k`-th power of the prime over `ℓ`. -/
theorem conteggio_ramificato_potenza_di_primo {ℓ : ℕ} (hℓ : ℓ.Prime) (r : ℕ) (K : Type*)
    [Field K] [NumberField K] [IsCyclotomicExtension {ℓ ^ (r + 1)} ℚ K] (k : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // absNorm I = ℓ ^ k} = 1 := by
  have : NeZero (ℓ ^ (r + 1)) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  have h := coeff_di_modulo_uno (serieLocale_contaIdeali_ciclotomico (q := ℓ ^ (r + 1)) K
    (a := r + 1) (m := 1) hℓ
    (by simp) (by simpa using hℓ.ne_one)) k
  rw [coeff_serieLocale, contaIdeali_apply (𝓞 K) (pow_ne_zero k hℓ.ne_zero)] at h
  exact_mod_cast h

/-- Classical. The ramified prime of a prime-power modulus, character side. For the modulus
`ℓ^(r+1)` the coefficient at `ℓ^k` of the convolution of the primitive characters is `1`, because at `ℓ`
only the trivial primitive character contributes. -/
theorem convoluzionePrimitivi_ramificato {ℓ : ℕ} (hℓ : ℓ.Prime) (r k : ℕ) :
    convoluzionePrimitivi (ℓ ^ (r + 1)) (ℓ ^ k) = 1 := by
  have : NeZero (ℓ ^ (r + 1)) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  have h := coeff_di_modulo_uno (serieLocale_convoluzionePrimitivi (q := ℓ ^ (r + 1))
    (a := r + 1) (m := 1) hℓ (by simp) (by simpa using hℓ.ne_one)) k
  rwa [coeff_serieLocale] at h

end Teoremi

/-! ## 7. The Dedekind zeta function -/

section SerieL

/-- Classical. The Dirichlet series of a finite Dirichlet convolution is the product of the
Dirichlet series, where all of them converge absolutely; the convolution converges absolutely
there too. -/
theorem LSeries_prodotto_finito {ι : Type*} (s : Finset ι) (a : ι → ArithmeticFunction ℂ) {z : ℂ}
    (h : ∀ i ∈ s, LSeriesSummable (fun n => a i n) z) :
    LSeriesSummable (fun n => (∏ i ∈ s, a i) n) z ∧
      LSeries (fun n => (∏ i ∈ s, a i) n) z = ∏ i ∈ s, LSeries (fun n => a i n) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    rw [ArithmeticFunction.one_eq_delta]
    refine ⟨?_, congrFun LSeries_delta z⟩
    have hterm : LSeries.term LSeries.delta z = fun n => if n = 1 then (1 : ℂ) else 0 :=
      funext fun n => LSeries.term_delta z n
    rw [LSeriesSummable, hterm]
    exact (hasSum_ite_eq 1 (1 : ℂ)).summable
  | insert i s hi ih =>
    obtain ⟨ih1, ih2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hi' := h i (Finset.mem_insert_self i s)
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact ⟨ArithmeticFunction.LSeriesSummable_mul hi' ih1,
      by rw [ArithmeticFunction.LSeries_mul' hi' ih1, ih2]⟩

/-- Classical. For `Re s > 1` the Dirichlet series of the convolution of the primitive characters
modulo `q` is `Π_{χ mod q} L(s, χ_prim)`. -/
theorem LSeries_convoluzionePrimitivi (q : ℕ) [NeZero q] {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => convoluzionePrimitivi q n) s =
      ∏ χ : DirichletCharacter ℂ q, DirichletCharacter.LFunction χ.primitiveCharacter s := by
  have hcongr : ∀ χ : DirichletCharacter ℂ q, ∀ {n : ℕ}, n ≠ 0 →
      (toArithmeticFunction fun n => χ.primitiveCharacter (n : ZMod χ.conductor)) n =
        χ.primitiveCharacter (n : ZMod χ.conductor) := fun χ n hn => by
    simp [toArithmeticFunction, hn]
  have hsum : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)), LSeriesSummable
      (fun n => (toArithmeticFunction fun n => χ.primitiveCharacter (n : ZMod χ.conductor)) n)
      s := fun χ _ =>
    (LSeriesSummable_congr s (hcongr χ)).mpr (χ.primitiveCharacter.LSeriesSummable_of_one_lt_re hs)
  rw [convoluzionePrimitivi, (LSeries_prodotto_finito _ _ hsum).2]
  refine Finset.prod_congr rfl fun χ _ => ?_
  rw [DirichletCharacter.LFunction_eq_LSeries _ hs]
  exact LSeries_congr (hcongr χ) s

/-- Classical. The Dedekind zeta function of the `q`-th cyclotomic field, `q ≠ 0` arbitrary, is
the product of the `L`-functions of the primitive characters of all the Dirichlet characters
modulo `q`, for `Re s > 1`, that is `ζ_K(s) = Π_{χ mod q} L(s, χ_prim)`. `NumberField.dedekindZeta`
is the Dirichlet series itself, and the equality is stated where it converges. -/
theorem dedekindZeta_ciclotomico (q : ℕ) [NeZero q] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {q} ℚ K] {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      ∏ χ : DirichletCharacter ℂ q, DirichletCharacter.LFunction χ.primitiveCharacter s := by
  rw [← LSeries_convoluzionePrimitivi q hs]
  exact LSeries_congr (fun {n} hn => conteggio_ciclotomico (q := q) K n hn) s

end SerieL

end ArcsBound
