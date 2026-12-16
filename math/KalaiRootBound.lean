module

public import KalaiPrimePowerRoots
public import KalaiClassLaw

@[expose] public section

/-! Astra 6.2. Compare actual CRT root counts with the exact indexed
decomposition population used by the proposal. -/

noncomputable section
namespace KalaiRootBound
open KalaiDyadicProposal KalaiRootCRT KalaiPrimePowerRoots
open scoped Classical BigOperators

local notation "W" => KalaiDyadicProposal.multiplicity

local instance (n : ℕ) : Fintype (Decomposition n) :=
  Fintype.ofEquiv (indexed n) (decomposition_indices n).symm

private theorem decomposition_card (n : ℕ) : Fintype.card (Decomposition n) = W n :=
  (Fintype.card_congr (decomposition_indices n)).trans (multiplicity_eq_card n)

private def mixed (radix high low : ℕ) : ℕ := radix * (high - 1) + low

private theorem mixed_pos {p b i : ℕ} (hi : 0 < i) : 0 < mixed p b i := by
  exact hi.trans_le (Nat.le_add_left _ _)

private theorem mixed_bound {p d b i : ℕ} (hb : 0 < b) (hd : b ≤ d) (hi : i ≤ p) :
    mixed p b i ≤ d * p := calc
  _ ≤ p * (b - 1) + p := Nat.add_le_add_left hi _
  _ = p * ((b - 1) + 1) := by ring
  _ = p * b := by rw [Nat.sub_add_cancel hb]
  _ ≤ d * p := by rw [mul_comm d p]; exact Nat.mul_le_mul_left p hd

private theorem mixed_inj {p b c i j : ℕ} (hp : 0 < p) (hb : 0 < b) (hc : 0 < c)
    (hi : 0 < i) (hj : 0 < j) (hip : i ≤ p) (hjp : j ≤ p)
    (h : mixed p b i = mixed p c j) : b = c ∧ i = j := by
  have he : p * (b - 1) + (i - 1) = p * (c - 1) + (j - 1) := by
    unfold mixed at h
    omega
  have hil : i - 1 < p := by omega
  have hjl : j - 1 < p := by omega
  have hd := congrArg (fun x : ℕ => x / p) he
  have hm := congrArg (fun x : ℕ => x % p) he
  simp only [Nat.mul_add_div hp, Nat.div_eq_of_lt hil, Nat.div_eq_of_lt hjl, add_zero] at hd
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hil, Nat.mod_eq_of_lt hjl] at hm
  omega

private theorem recoverIndex {p d m : ℕ} (hp : 0 < p) (hm : 0 < m) (hbound : m ≤ d * p) :
    ∃ b i, 0 < b ∧ b ≤ d ∧ 0 < i ∧ i ≤ p ∧ mixed p b i = m := by
  have hlt : m - 1 < d * p := (Nat.sub_lt hm (by decide)).trans_le hbound
  have hb : (m - 1) / p < d := (Nat.div_lt_iff_lt_mul hp).mpr hlt
  have hi := Nat.mod_lt (m - 1) hp
  refine ⟨(m - 1) / p + 1, (m - 1) % p + 1, Nat.succ_pos _, hb,
    Nat.succ_pos _, hi, ?_⟩
  have he := Nat.mod_add_div (m - 1) p
  simp only [mixed, Nat.add_sub_cancel]
  omega

private theorem coord_dvd {n : ℕ} (x : Decomposition n) :
    x.d ∣ n ∧ x.u ∣ n ∧ x.v ∣ n := by
  have h1 : x.d ∣ x.d ^ 2 * x.u * x.v :=
    (dvd_pow_self _ (by decide : 2 ≠ 0)).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  have h2 : x.u ∣ x.d ^ 2 * x.u * x.v := (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have h3 : x.v ∣ x.d ^ 2 * x.u * x.v := dvd_mul_left _ _
  exact ⟨(congrArg (fun n => x.d ∣ n) x.product).mp h1,
    (congrArg (fun n => x.u ∣ n) x.product).mp h2,
    (congrArg (fun n => x.v ∣ n) x.product).mp h3⟩

private theorem unique_coprime_factors {a b d v d' v' : ℕ} (h : a.Coprime b)
    (hd : d ∣ a) (hv : v ∣ b) (hd' : d' ∣ a) (hv' : v' ∣ b) (hp : 0 < d)
    (he : d * v = d' * v') : d = d' ∧ v = v' := by
  have h1 : d ∣ d' := (h.coprime_dvd_left hd |>.coprime_dvd_right hv').dvd_of_dvd_mul_right
    (he ▸ dvd_mul_right d v)
  have h2 : d' ∣ d := (h.coprime_dvd_left hd' |>.coprime_dvd_right hv).dvd_of_dvd_mul_right
    (he.symm ▸ dvd_mul_right d' v')
  have hEq := Nat.dvd_antisymm h1 h2
  exact ⟨hEq, Nat.mul_left_cancel hp (by simpa only [← hEq] using he)⟩

private def merge {a b : ℕ} (x : Decomposition a) (y : Decomposition b) :
    Decomposition (a * b) :=
  ⟨x.d * y.d, x.u * y.u, x.v * y.v, mixed y.d x.b y.b,
    Nat.mul_pos x.hd y.hd, Nat.mul_pos x.hu y.hu, Nat.mul_pos x.hv y.hv,
    mixed_pos y.hb, mixed_bound x.hb x.bd y.bd, by
      calc
        _ = (x.d ^ 2 * x.u * x.v) * (y.d ^ 2 * y.u * y.v) := by ring
        _ = a * b := congrArg₂ (· * ·) x.product y.product⟩

theorem coprime_weight_lower {a b : ℕ} (h : a.Coprime b) : W a * W b ≤ W (a * b) := by
  let f (x : Decomposition a × Decomposition b) : Decomposition (a * b) := merge x.1 x.2
  have hi : Function.Injective f := by
    intro x y he
    have hxd := coord_dvd x.1
    have hxv := coord_dvd x.2
    have hyd := coord_dvd y.1
    have hyv := coord_dvd y.2
    obtain ⟨hd, hd'⟩ := unique_coprime_factors h hxd.1 hxv.1 hyd.1 hyv.1 x.1.hd
      (congrArg Decomposition.d he)
    obtain ⟨hu, hu'⟩ := unique_coprime_factors h hxd.2.1 hxv.2.1 hyd.2.1 hyv.2.1 x.1.hu
      (congrArg Decomposition.u he)
    obtain ⟨hv, hv'⟩ := unique_coprime_factors h hxd.2.2 hxv.2.2 hyd.2.2 hyv.2.2 x.1.hv
      (congrArg Decomposition.v he)
    have hb := congrArg Decomposition.b he
    change mixed x.2.d x.1.b x.2.b = mixed y.2.d y.1.b y.2.b at hb
    rw [← hd'] at hb
    have hyb : y.2.b ≤ x.2.d := hd' ▸ y.2.bd
    obtain ⟨hb, hb'⟩ := mixed_inj x.2.hd x.1.hb y.1.hb x.2.hb y.2.hb x.2.bd hyb hb
    exact Prod.ext (Decomposition.ext hd hu hv hb)
      (Decomposition.ext hd' hu' hv' hb')
  simpa only [Fintype.card_prod, decomposition_card] using Fintype.card_le_of_injective f hi

private theorem merge_surj {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (cop : a.Coprime b) :
    Function.Surjective (fun x : Decomposition a × Decomposition b => merge x.1 x.2) := by
  intro x
  obtain ⟨hd, hu, hv⟩ := coord_dvd x
  obtain ⟨d₁, d₂, hd₁, hd₂, hd⟩ := Nat.dvd_mul.mp hd
  obtain ⟨u₁, u₂, hu₁, hu₂, hu⟩ := Nat.dvd_mul.mp hu
  obtain ⟨v₁, v₂, hv₁, hv₂, hv⟩ := Nat.dvd_mul.mp hv
  have positive_of_dvd {p n : ℕ} (hn : 0 < n) (h : p ∣ n) : 0 < p := by
    by_contra! hp
    have h0 : p = 0 := by omega
    exact hn.ne' (by simpa [h0] using h)
  have pd₁ := positive_of_dvd ha hd₁
  have pd₂ := positive_of_dvd hb hd₂
  have pu₁ := positive_of_dvd ha hu₁
  have pu₂ := positive_of_dvd hb hu₂
  have pv₁ := positive_of_dvd ha hv₁
  have pv₂ := positive_of_dvd hb hv₂
  let A := d₁ ^ 2 * u₁ * v₁
  let B := d₂ ^ 2 * u₂ * v₂
  have hAB : A * B = a * b := calc
    _ = (d₁ * d₂) ^ 2 * (u₁ * u₂) * (v₁ * v₂) := by dsimp [A, B]; ring
    _ = _ := by rw [hd, hu, hv, x.product]
  have hA : A.Coprime b :=
    (((cop.symm.coprime_dvd_right hd₁).pow_right 2 |>.mul_right (cop.symm.coprime_dvd_right hu₁)).mul_right
      (cop.symm.coprime_dvd_right hv₁)).symm
  have hB : B.Coprime a :=
    (((cop.coprime_dvd_right hd₂).pow_right 2 |>.mul_right (cop.coprime_dvd_right hu₂)).mul_right
      (cop.coprime_dvd_right hv₂)).symm
  have hdA := hA.dvd_of_dvd_mul_right (show A ∣ a * b from ⟨B, hAB.symm⟩)
  have hdB := hB.dvd_of_dvd_mul_left (show B ∣ a * b from ⟨A, hAB.symm.trans (mul_comm _ _)⟩)
  have hApos : 0 < A := Nat.mul_pos (Nat.mul_pos (pow_pos pd₁ _) pu₁) pv₁
  obtain ⟨hAA, hBB⟩ := unique_coprime_factors cop hdA hdB dvd_rfl dvd_rfl hApos hAB
  have hbd : x.b ≤ d₁ * d₂ := hd ▸ x.bd
  obtain ⟨i, j, hi, hid, hj, hjd, e⟩ := recoverIndex pd₂ x.hb hbd
  let y : Decomposition a := ⟨d₁, u₁, v₁, i, pd₁, pu₁, pv₁, hi, hid, hAA⟩
  let z : Decomposition b := ⟨d₂, u₂, v₂, j, pd₂, pu₂, pv₂, hj, hjd, hBB⟩
  exact ⟨(y, z), Decomposition.ext hd hu hv e⟩

theorem coprime_weight_exact {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (cop : a.Coprime b) :
    W (a * b) = W a * W b := by
  apply le_antisymm _ (coprime_weight_lower cop)
  simpa only [Fintype.card_prod, decomposition_card] using
    Fintype.card_le_of_surjective _ (merge_surj ha hb cop)

private def first_family {p : ℕ} (hp : p.Prime) (e : ℕ) (k : Fin (e + 1)) :
    Decomposition (p ^ e) :=
  ⟨1, p ^ k.val, p ^ (e - k.val), 1, by decide,
    pow_pos hp.pos _, pow_pos hp.pos _, by decide, by decide, by
      simp only [one_pow, one_mul, ← pow_add]
      rw [Nat.add_sub_of_le (by have := k.isLt; omega)]⟩

private theorem first_family_inj {p : ℕ} (hp : p.Prime) (e : ℕ) :
    Function.Injective (first_family hp e) := by
  intro i j he
  apply Fin.ext
  exact Nat.pow_right_injective hp.two_le (congrArg Decomposition.u he)

private def stretch_family {p e : ℕ} (hp : p.Prime)
    (x : Decomposition (p ^ e) × Fin p) : Decomposition (p ^ (e + 2)) :=
  ⟨x.1.d * p, x.1.u, x.1.v, mixed p x.1.b (x.2.val + 1),
    Nat.mul_pos x.1.hd hp.pos, x.1.hu, x.1.hv, mixed_pos (Nat.succ_pos _),
    mixed_bound x.1.hb x.1.bd x.2.isLt, by
      calc
        _ = (x.1.d ^ 2 * x.1.u * x.1.v) * p ^ 2 := by ring
        _ = p ^ e * p ^ 2 := congrArg (fun k => k * p ^ 2) x.1.product
        _ = p ^ (e + 2) := (pow_add p e 2).symm⟩

private theorem stretch_family_inj {p e : ℕ} (hp : p.Prime) :
    Function.Injective (stretch_family (e := e) hp) := by
  intro x y he
  have hd := congrArg Decomposition.d he
  change x.1.d * p = y.1.d * p at hd
  have hD := Nat.mul_right_cancel hp.pos hd
  have hb := congrArg Decomposition.b he
  change mixed p x.1.b (x.2.val + 1) = mixed p y.1.b (y.2.val + 1) at hb
  obtain ⟨hb, hindex⟩ := mixed_inj hp.pos x.1.hb y.1.hb (Nat.succ_pos _)
    (Nat.succ_pos _) x.2.isLt y.2.isLt hb
  have hu := congrArg Decomposition.u he
  have hv := congrArg Decomposition.v he
  change x.1.u = y.1.u at hu
  change x.1.v = y.1.v at hv
  exact Prod.ext (Decomposition.ext hD hu hv hb) (Fin.ext (Nat.succ.inj hindex))

private theorem weight_growth {p : ℕ} (hp : p.Prime) (e : ℕ) :
    e + 3 + p * W (p ^ e) ≤ W (p ^ (e + 2)) := by
  let f : Fin (e + 3) ⊕ (Decomposition (p ^ e) × Fin p) → Decomposition (p ^ (e + 2)) :=
    Sum.elim (first_family hp (e + 2)) (stretch_family hp)
  have hinj : Function.Injective f := by
    intro x y he
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (first_family_inj hp _ he)
      | inr y =>
        have hd := congrArg Decomposition.d he
        change 1 = y.1.d * p at hd
        have h := Nat.le_mul_of_pos_left p y.1.hd
        have := hp.two_le
        omega
    | inr x =>
      cases y with
      | inl y =>
        have hd := congrArg Decomposition.d he
        change x.1.d * p = 1 at hd
        have h := Nat.le_mul_of_pos_left p x.1.hd
        have := hp.two_le
        omega
      | inr y => exact congrArg Sum.inr (stretch_family_inj hp he)
  have h := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_sum, Fintype.card_prod, decomposition_card, decomposition_card,
    Fintype.card_fin, Fintype.card_fin, mul_comm (W (p ^ e)) p] at h
  exact h

private theorem weight_base {p : ℕ} (hp : p.Prime) (e : ℕ) : e + 1 ≤ W (p ^ e) := by
  simpa only [Fintype.card_fin, decomposition_card] using
    Fintype.card_le_of_injective (first_family hp e) (first_family_inj hp e)

theorem prime_power_weight {p : ℕ} (hp : p.Prime) (e : ℕ) : weight p e ≤ W (p ^ e) := by
  induction e using Nat.twoStepInduction with
  | zero => simpa only [weight] using weight_base hp 0
  | one => simpa only [weight] using weight_base hp 1
  | more e ih _ =>
    rw [weight]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left p ih) _).trans (weight_growth hp e)

private theorem first_family_onto {p e : ℕ} (hp : p.Prime) (x : Decomposition (p ^ e))
    (hd : ¬p ∣ x.d) : ∃ j, first_family hp e j = x := by
  obtain ⟨j, _, hDj⟩ := (Nat.dvd_prime_pow hp).mp (coord_dvd x).1
  have hj : j = 0 := by
    by_contra h
    exact hd (hDj ▸ dvd_pow_self p h)
  have hD : x.d = 1 := by simpa [hj] using hDj
  obtain ⟨k, hk, hU⟩ := (Nat.dvd_prime_pow hp).mp (coord_dvd x).2.1
  refine ⟨⟨k, Nat.lt_succ_of_le hk⟩, ?_⟩
  have hV : p ^ (e - k) = x.v := by
    apply Nat.mul_left_cancel (pow_pos hp.pos k)
    rw [← pow_add, Nat.add_sub_of_le hk, ← hU]
    simpa only [hD, one_pow, one_mul] using x.product.symm
  have hb : 1 = x.b := by have := x.hb; have := x.bd; omega
  exact Decomposition.ext hD.symm hU.symm hV hb

private theorem stretch_family_onto {p e : ℕ} (hp : p.Prime) (x : Decomposition (p ^ (e + 2)))
    (hd : p ∣ x.d) : ∃ y, stretch_family hp y = x := by
  obtain ⟨d, hd⟩ := hd
  have hd' : x.d = d * p := hd.trans (mul_comm _ _)
  have hdp : 0 < d := by
    have h := x.hd
    rw [hd'] at h
    exact Nat.pos_of_ne_zero (fun he => by simp [he] at h)
  have hprod : d ^ 2 * x.u * x.v = p ^ e := by
    apply Nat.mul_right_cancel (pow_pos hp.pos 2)
    calc
      _ = (d * p) ^ 2 * x.u * x.v := by ring
      _ = p ^ (e + 2) := by rw [← hd', x.product]
      _ = _ := pow_add p e 2
  have hbd : x.b ≤ d * p := hd' ▸ x.bd
  obtain ⟨i, j, hi, hid, hj, hjd, he⟩ := recoverIndex hp.pos x.hb hbd
  let y : Decomposition (p ^ e) := ⟨d, x.u, x.v, i, hdp, x.hu, x.hv, hi, hid, hprod⟩
  let j₀ : Fin p := ⟨j - 1, by omega⟩
  refine ⟨(y, j₀), Decomposition.ext hd'.symm rfl rfl ?_⟩
  change mixed p i (j - 1 + 1) = x.b
  simpa only [Nat.sub_add_cancel hj] using he

private theorem weight_growth_exact {p : ℕ} (hp : p.Prime) (e : ℕ) :
    W (p ^ (e + 2)) = e + 3 + p * W (p ^ e) := by
  let f : Fin (e + 3) ⊕ (Decomposition (p ^ e) × Fin p) → Decomposition (p ^ (e + 2)) :=
    Sum.elim (first_family hp (e + 2)) (stretch_family hp)
  have hs : Function.Surjective f := by
    intro x
    by_cases h : p ∣ x.d
    · obtain ⟨y, hy⟩ := stretch_family_onto hp x h
      exact ⟨Sum.inr y, hy⟩
    · obtain ⟨j, hj⟩ := first_family_onto hp x h
      exact ⟨Sum.inl j, hj⟩
  have h := Fintype.card_le_of_surjective f hs
  rw [Fintype.card_sum, Fintype.card_prod, decomposition_card, decomposition_card,
    Fintype.card_fin, Fintype.card_fin, mul_comm (W (p ^ e)) p] at h
  exact le_antisymm h (weight_growth hp e)

private theorem weight_base_exact {p e : ℕ} (hp : p.Prime) (he : e ≤ 1) :
    W (p ^ e) = e + 1 := by
  have hs : Function.Surjective (first_family hp e) := by
    intro x
    apply first_family_onto hp x
    intro h
    have hd : x.d ^ 2 ∣ p ^ e := ⟨x.u * x.v, by rw [← mul_assoc, x.product]⟩
    have hD := (pow_dvd_pow_of_dvd h 2).trans hd
    have hle := Nat.le_of_dvd (pow_pos hp.pos e) hD
    have hl := (Nat.pow_le_pow_iff_right (lt_of_lt_of_le (by decide) hp.two_le)).mp hle
    omega
  have h := Fintype.card_le_of_surjective _ hs
  exact le_antisymm (by simpa only [Fintype.card_fin, decomposition_card] using h) (weight_base hp e)

theorem prime_power_weight_exact {p : ℕ} (hp : p.Prime) (e : ℕ) : W (p ^ e) = weight p e := by
  induction e using Nat.twoStepInduction with
  | zero => simpa only [weight] using weight_base_exact (e := 0) hp (by decide)
  | one => simpa only [weight] using weight_base_exact (e := 1) hp (by decide)
  | more e ih _ => rw [weight_growth_exact hp e, ih, weight]

private theorem multiplicity_one : W 1 = 1 := by
  simpa only [pow_zero, weight] using prime_power_weight_exact Nat.prime_two 0

private theorem weight_finset_prod (s : Finset ℕ) (f : ℕ → ℕ)
    (pos : ∀ p ∈ s, 0 < f p) (cop : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → (f p).Coprime (f q)) :
    W (∏ p ∈ s, f p) = ∏ p ∈ s, W (f p) := by
  induction s using Finset.induction_on with
  | empty => simp [multiplicity_one]
  | @insert p s hp ih =>
    have hpos : ∀ q ∈ s, 0 < f q := fun q hq => pos q (Finset.mem_insert_of_mem hq)
    have hcop : (f p).Coprime (∏ q ∈ s, f q) :=
      Nat.Coprime.prod_right fun q hq =>
        cop p (Finset.mem_insert_self _ _) q (Finset.mem_insert_of_mem hq)
          (fun he => hp (he.symm ▸ hq))
    rw [Finset.prod_insert hp, coprime_weight_exact (pos p (Finset.mem_insert_self _ _))
      (Finset.prod_pos hpos) hcop, Finset.prod_insert hp, ih hpos]
    exact fun q hq r hr => cop q (Finset.mem_insert_of_mem hq) r (Finset.mem_insert_of_mem hr)

/-- The exact proposal weight can be computed directly from its carried
prime exponents by the local numerical recurrence. -/
theorem weight_factored (a : ℕ) (ha : 0 < a) :
    W a = ∏ p ∈ a.primeFactors, weight p (a.factorization p) := by
  have h := Nat.prod_factorization_pow_eq_self ha.ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors] at h
  calc
    W a = W (∏ p ∈ a.primeFactors, p ^ a.factorization p) := congrArg _ h.symm
    _ = ∏ p ∈ a.primeFactors, W (p ^ a.factorization p) :=
      weight_finset_prod a.primeFactors _
        (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
        (fun p hp q hq hn => Nat.coprime_pow_primes _ _
          (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) hn)
    _ = _ := Finset.prod_congr rfl
      (fun p hp => prime_power_weight_exact (Nat.prime_of_mem_primeFactors hp) _)

private def twoFactor (a : ℕ) : ℕ := if 2 ∣ a then 4 else 1

private theorem factor_prime_power {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    twoFactor (p ^ e) = localFactor p := by
  by_cases h : p = 2
  · subst p
    simp [twoFactor, localFactor, dvd_pow_self _ he.ne']
  · have hn : ¬2 ∣ p ^ e := by
      intro hd
      exact h (((Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow hd)).resolve_left
        (by decide : (2 : ℕ) ≠ 1)).symm
    simp [twoFactor, localFactor, h, hn]

private theorem factor_coprime {a b : ℕ} (h : a.Coprime b) :
    twoFactor (a * b) = twoFactor a * twoFactor b := by
  have hnot : ¬(2 ∣ a ∧ 2 ∣ b) := by
    intro hn
    have hd := Nat.dvd_gcd hn.1 hn.2
    rw [h.gcd_eq_one] at hd
    exact (by decide : ¬(2 : ℕ) ∣ 1) hd
  simp only [twoFactor, Nat.prime_two.dvd_mul]
  by_cases hA : 2 ∣ a <;> by_cases hB : 2 ∣ b
  · exact (hnot ⟨hA, hB⟩).elim
  · simp [hA, hB]
  · simp [hA, hB]
  · simp [hA, hB]

private theorem count_with_factor (D : ℤ) (a : ℕ) :
    0 < a → count D a ≤ twoFactor a * W a := by
  induction a using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    intro _
    have h := weight_base Nat.prime_two 0
    simpa [count_one, twoFactor] using h
  | prime_pow p e hp he =>
    intro _
    rw [factor_prime_power hp he]
    exact (prime_power_bound hp e D).trans
      (Nat.mul_le_mul_left _ (prime_power_weight hp e))
  | coprime a b ha hb hcop ha' hb' =>
    intro _
    rw [count_coprime D hcop, factor_coprime hcop]
    have ht := Nat.mul_le_mul (ha' (by omega)) (hb' (by omega))
    refine ht.trans ?_
    rw [show twoFactor a * W a * (twoFactor b * W b) =
      (twoFactor a * twoFactor b) * (W a * W b) by ac_rfl]
    exact Nat.mul_le_mul_left _ (coprime_weight_lower hcop)

/-- The exact CRT count satisfies the manuscript's coin bound for every
positive coefficient and every right-hand side, including ramified cases. -/
theorem all_coefficient_root_count (D : ℤ) (a : ℕ) (ha : 0 < a) :
    count D a ≤ 4 * W a := by
  apply (count_with_factor D a ha).trans
  apply Nat.mul_le_mul_right
  unfold twoFactor
  split <;> decide

theorem class_root_bound (N : ℕ) : KalaiClassLaw.RootBound N :=
  fun a ha _ => all_coefficient_root_count (KalaiClassLaw.disc N) a ha

theorem weight_pos {a : ℕ} (ha : 0 < a) : 0 < W a := by
  let x : Decomposition a := ⟨1, 1, a, 1, by decide, by decide, ha,
    by decide, by decide, by simp⟩
  rw [← decomposition_card]
  exact Fintype.card_pos_iff.mpr ⟨x⟩

theorem coin_legal (D : ℤ) (a : ℕ) (ha : 0 < a) :
    0 ≤ (count D a : ℝ) / (4 * (W a : ℝ)) ∧
      (count D a : ℝ) / (4 * (W a : ℝ)) ≤ 1 := by
  have hpos : 0 < 4 * (W a : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr (weight_pos ha))
  exact ⟨div_nonneg (Nat.cast_nonneg _) hpos.le,
    (div_le_one hpos).mpr (by exact_mod_cast all_coefficient_root_count D a ha)⟩

end KalaiRootBound

#print axioms KalaiRootBound.coprime_weight_lower
#print axioms KalaiRootBound.coprime_weight_exact
#print axioms KalaiRootBound.prime_power_weight
#print axioms KalaiRootBound.prime_power_weight_exact
#print axioms KalaiRootBound.weight_factored
#print axioms KalaiRootBound.all_coefficient_root_count
#print axioms KalaiRootBound.class_root_bound
#print axioms KalaiRootBound.coin_legal
