module

public import KalaiRootCRT

@[expose] public section

/-! Astra 6.2. Counting the actual square roots modulo prime powers by
separating the unit case from the two-exponent descent. -/

noncomputable section
namespace KalaiPrimePowerRoots
open KalaiRootCRT
open scoped Classical

theorem root_dvd {D : ℤ} {m : ℕ} [NeZero m] (w : ModularRoot D m) :
    (m : ℤ) ∣ (w.val.val : ℤ) ^ 2 - D := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  rw [ZMod.natCast_zmod_val, w.property, sub_self]

private theorem roots_of_unit_rhs {D : ℤ} {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hD : ¬(p : ℤ) ∣ D) :
    letI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
    ∀ w : ModularRoot D (p ^ e), ¬p ∣ w.val.val := by
  letI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  intro w h
  have hp' : (p : ℤ) ∣ ((p ^ e : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_pow_self p he.ne')
  apply hD
  convert dvd_sub ((Int.natCast_dvd_natCast.mpr h).pow (by decide : 2 ≠ 0))
    (hp'.trans (root_dvd w)) using 1
  ring

private theorem roots_of_divisible_rhs {D : ℤ} {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hD : (p : ℤ) ∣ D) :
    letI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
    ∀ w : ModularRoot D (p ^ e), p ∣ w.val.val := by
  letI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  intro w
  have hp' : (p : ℤ) ∣ ((p ^ e : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_pow_self p he.ne')
  have hd : (p : ℤ) ∣ (w.val.val : ℤ) ^ 2 := by
    convert dvd_add (hp'.trans (root_dvd w)) hD using 1
    ring
  rw [← Int.natCast_pow, Int.natCast_dvd_natCast] at hd
  exact hp.dvd_of_dvd_pow hd

private theorem square_divides_rhs {D : ℤ} {p e : ℕ} (hp : p.Prime)
    (w : ModularRoot D (p ^ (e + 2))) (h : p ∣ w.val.val) :
    ((p : ℤ) ^ 2) ∣ D := by
  letI : NeZero (p ^ (e + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpow : (p : ℤ) ^ 2 ∣ ((p ^ (e + 2) : ℕ) : ℤ) := by
    rw [Nat.cast_pow, pow_add, mul_comm]
    exact dvd_mul_right _ _
  have hr : (p : ℤ) ^ 2 ∣ (w.val.val : ℤ) ^ 2 :=
    pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr h) 2
  convert dvd_sub hr (hpow.trans (root_dvd w)) using 1
  ring

theorem descend_count {D D' : ℤ} {p e : ℕ} (hp : p.Prime) (heq : D = (p : ℤ) ^ 2 * D')
    (h : ∀ w : ModularRoot D (p ^ (e + 2)), p ∣ w.val.val) :
    count D (p ^ (e + 2)) ≤ p * count D' (p ^ e) := by
  letI : NeZero (p ^ (e + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  letI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let u (w : ModularRoot D (p ^ (e + 2))) : ℕ := w.val.val / p
  have hu (w : ModularRoot D (p ^ (e + 2))) : u w * p = w.val.val :=
    Nat.div_mul_cancel (h w)
  have hcut (w : ModularRoot D (p ^ (e + 2))) : u w < p ^ e * p := by
    have hz := w.val.val_lt
    rw [← hu w, pow_succ] at hz
    exact Nat.lt_of_mul_lt_mul_right hz
  have hen (w : ModularRoot D (p ^ (e + 2))) : ((u w : ZMod (p ^ e)) ^ 2) = D' := by
    have hd := root_dvd w
    rw [← hu w, heq, Nat.cast_mul, Nat.cast_pow, pow_add, mul_comm ((p : ℤ) ^ e),
      mul_pow, mul_comm ((u w : ℤ) ^ 2), ← mul_sub] at hd
    have hdp := (mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero))).mp hd
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((u w : ℤ) ^ 2 - D') (p ^ e)).mpr
      (by rw [Nat.cast_pow]; exact hdp)
    push_cast at hz
    exact sub_eq_zero.mp hz
  let f (w : ModularRoot D (p ^ (e + 2))) : Fin p × ModularRoot D' (p ^ e) :=
    ⟨⟨u w / (p ^ e), (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr
      (by rw [mul_comm]; exact hcut w)⟩, ⟨u w, hen w⟩⟩
  have inj : Function.Injective f := by
    intro v w eq
    have hhi := congrArg (fun x : Fin p × ModularRoot D' (p ^ e) => x.1.val) eq
    have hlo := congrArg (fun x : Fin p × ModularRoot D' (p ^ e) => x.2.val.val) eq
    change u v / (p ^ e) = u w / (p ^ e) at hhi
    change ((u v : ZMod (p ^ e))).val = ((u w : ZMod (p ^ e))).val at hlo
    rw [ZMod.val_natCast, ZMod.val_natCast] at hlo
    have he : u v = u w := by
      rw [← Nat.mod_add_div (u v) (p ^ e), ← Nat.mod_add_div (u w) (p ^ e), hhi, hlo]
    apply Subtype.ext
    apply ZMod.val_injective
    rw [← hu v, ← hu w, he]
  simpa only [count, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
    using Fintype.card_le_of_injective f inj

/-- Recover a concrete lift using one base root and one digit, without
constructing a list of the potentially large family of lifts. -/
def liftDivisible {D D' : ℤ} {p e : ℕ} (hp : p.Prime) (heq : D = (p : ℤ) ^ 2 * D')
    (digit : Fin p) (base : ModularRoot D' (p ^ e)) : ModularRoot D (p ^ (e + 2)) := by
  letI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let u := base.val.val + p ^ e * digit.val
  refine ⟨(p * u : ℕ), ?_⟩
  have hb : ((p ^ e : ℕ) : ℤ) ∣ (u : ℤ) ^ 2 - D' := by
    obtain ⟨j, hj⟩ := root_dvd base
    refine ⟨j + 2 * (base.val.val : ℤ) * (digit.val : ℤ) +
      ((p ^ e : ℕ) : ℤ) * (digit.val : ℤ) ^ 2, ?_⟩
    dsimp only [u]
    push_cast at hj ⊢
    linear_combination hj
  have hd : ((p ^ (e + 2) : ℕ) : ℤ) ∣ ((p * u : ℕ) : ℤ) ^ 2 - D := by
    rw [heq, Nat.cast_mul, mul_pow, Nat.cast_pow, pow_add, mul_comm ((p : ℤ) ^ e), ← mul_sub]
    exact mul_dvd_mul_left _ (by simpa only [Nat.cast_pow] using hb)
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  push_cast at h ⊢
  exact sub_eq_zero.mp h

theorem liftDivisible_injective {D D' : ℤ} {p e : ℕ} (hp : p.Prime)
    (heq : D = (p : ℤ) ^ 2 * D') :
    Function.Injective
      (fun x : Fin p × ModularRoot D' (p ^ e) => liftDivisible hp heq x.1 x.2) := by
  letI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hR (x : Fin p × ModularRoot D' (p ^ e)) :
      (liftDivisible hp heq x.1 x.2).val.val = p * (x.2.val.val + p ^ e * x.1.val) := by
    change ((p * (x.2.val.val + p ^ e * x.1.val) : ℕ) : ZMod (p ^ (e + 2))).val = _
    apply ZMod.val_natCast_of_lt
    have hbase : x.2.val.val < p ^ e := x.2.val.val_lt
    have hval : x.2.val.val + p ^ e * x.1.val < p ^ e * (x.1.val + 1) := by
      rw [mul_add, mul_one]
      simpa only [add_comm (p ^ e) (p ^ e * x.1.val)] using
        (Nat.add_lt_add_right hbase (p ^ e * x.1.val))
    have hp' : p ^ e * (x.1.val + 1) ≤ p ^ e * p := Nat.mul_le_mul_left _ x.1.isLt
    rw [pow_add]
    have hh := Nat.mul_lt_mul_of_pos_left (hval.trans_le hp') hp.pos
    exact hh.trans_eq (by ring)
  intro x y h
  have hh := congrArg (fun z : ModularRoot D (p ^ (e + 2)) => z.val.val) h
  change (liftDivisible hp heq x.1 x.2).val.val = (liftDivisible hp heq y.1 y.2).val.val at hh
  rw [hR x, hR y] at hh
  have hu := Nat.mul_left_cancel hp.pos hh
  have hlo := congrArg (fun n : ℕ => n % (p ^ e)) hu
  have hhi := congrArg (fun n : ℕ => n / (p ^ e)) hu
  have hxl : x.2.val.val < p ^ e := x.2.val.val_lt
  have hyl : y.2.val.val < p ^ e := y.2.val.val_lt
  rw [add_comm x.2.val.val, add_comm y.2.val.val] at hlo hhi
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hxl, Nat.mod_eq_of_lt hyl] at hlo
  simp only [Nat.mul_add_div (pow_pos hp.pos e), Nat.div_eq_of_lt hxl, Nat.div_eq_of_lt hyl, add_zero] at hhi
  exact Prod.ext (Fin.ext hhi) (Subtype.ext (ZMod.val_injective (p ^ e) hlo))

theorem descend_count_exact {D D' : ℤ} {p e : ℕ} (hp : p.Prime)
    (heq : D = (p : ℤ) ^ 2 * D') (h : ∀ w : ModularRoot D (p ^ (e + 2)), p ∣ w.val.val) :
    count D (p ^ (e + 2)) = p * count D' (p ^ e) := by
  letI : NeZero (p ^ (e + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  letI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  apply le_antisymm (descend_count hp heq h)
  have hcard := Fintype.card_le_of_injective
    (fun x : Fin p × ModularRoot D' (p ^ e) => liftDivisible hp heq x.1 x.2)
    (liftDivisible_injective hp heq)
  simpa only [count, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin] using hcard

private theorem dvd_right_of_prime_pow {p e : ℕ} (hp : p.Prime) {x y : ℤ}
    (hx : ¬(p : ℤ) ∣ x) (h : (p : ℤ) ^ e ∣ x * y) :
    (p : ℤ) ^ e ∣ y := by
  have hx' : ¬p ∣ x.natAbs := fun hx' => hx (Int.dvd_natAbs.mp
    (Int.natCast_dvd_natCast.mpr hx'))
  have hc := (hp.coprime_iff_not_dvd.mpr hx').pow_left e
  have hn := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_mul, Int.natAbs_pow] at hn
  have hny : p ^ e ∣ y.natAbs := hc.dvd_of_dvd_mul_left
    (by simpa only [Int.natAbs_natCast] using hn)
  exact Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_pow, Int.natAbs_natCast] using hny)

private theorem subtract_squares {D : ℤ} {a : ℕ} [NeZero a]
    (v w : ModularRoot D a) :
    (a : ℤ) ∣ ((v.val.val : ℤ) - (w.val.val : ℤ)) *
      ((v.val.val : ℤ) + (w.val.val : ℤ)) := by
  convert dvd_sub (root_dvd v) (root_dvd w) using 1
  ring

private theorem cast_equal_of_dvd_sub {a : ℕ} {x y : ℤ} (h : (a : ℤ) ∣ x - y) :
    (x : ZMod a) = (y : ZMod a) := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  rw [Int.cast_sub] at hz
  exact sub_eq_zero.mp hz

private theorem card_le_two_of_values {α β : Type*} [Fintype α] {f : α → β}
    (inj : Function.Injective f) (b c : β) (h : ∀ x, f x = b ∨ f x = c) :
    Fintype.card α ≤ 2 := by
  let S : Finset β := {b, c}
  let g (x : α) : S := ⟨f x, by simpa [S] using h x⟩
  have hi := Fintype.card_le_of_injective g
    (fun x y he => inj (congrArg (fun t : S => t.val) he))
  rw [Fintype.card_coe] at hi
  exact hi.trans ((Finset.card_insert_le _ _).trans_eq (by simp))

theorem odd_unit_count {D : ℤ} {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e)
    (hD : ¬(p : ℤ) ∣ D) : count D (p ^ e) ≤ 2 := by
  letI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_cases h : Nonempty (ModularRoot D (p ^ e))
  · obtain ⟨w⟩ := h
    have hs := roots_of_unit_rhs hp he hD w
    have hpair (v : ModularRoot D (p ^ e)) : v.val = w.val ∨ v.val = -w.val := by
      let x : ℤ := (v.val.val : ℤ) - (w.val.val : ℤ)
      let y : ℤ := (v.val.val : ℤ) + (w.val.val : ℤ)
      have hprod : (p : ℤ) ^ e ∣ x * y := by
        rw [← Nat.cast_pow]
        exact subtract_squares v w
      by_cases hpx : (p : ℤ) ∣ x
      · have hny : ¬(p : ℤ) ∣ y := by
          intro hpy
          have hds : p ∣ 2 * w.val.val := by
            apply Int.natCast_dvd_natCast.mp
            push_cast
            convert dvd_sub hpy hpx using 1
            dsimp only [x, y]
            ring
          have h2 : ¬p ∣ 2 := fun h2 => hp2 (le_antisymm
            (Nat.le_of_dvd (by decide) h2) hp.two_le)
          exact hs ((hp.dvd_mul.mp hds).resolve_left h2)
        have hswap : (p : ℤ) ^ e ∣ y * x := by rw [mul_comm]; exact hprod
        have hd := dvd_right_of_prime_pow hp hny hswap
        rw [← Nat.cast_pow] at hd
        apply Or.inl
        simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using cast_equal_of_dvd_sub hd
      · have hd := dvd_right_of_prime_pow hp hpx hprod
        rw [← Nat.cast_pow] at hd
        have hdy : ((p ^ e : ℕ) : ℤ) ∣ (v.val.val : ℤ) - (-(w.val.val : ℤ)) := by
          simpa only [sub_neg_eq_add] using hd
        apply Or.inr
        simpa only [Int.cast_natCast, Int.cast_neg, ZMod.natCast_zmod_val] using
          cast_equal_of_dvd_sub hdy
    rw [count, Nat.card_eq_fintype_card]
    exact card_le_two_of_values Subtype.val_injective w.val (-w.val) hpair
  · haveI : IsEmpty (ModularRoot D (p ^ e)) := not_nonempty_iff.mp h
    rw [count, Nat.card_eq_fintype_card, Fintype.card_of_isEmpty]
    decide

private theorem two_residues_card {D : ℤ} {m a : ℕ} [NeZero m] [NeZero a]
    (ha : a = m * 2) (b c : ZMod m)
    (h : ∀ w : ModularRoot D a, (w.val.val : ZMod m) = b ∨ (w.val.val : ZMod m) = c) :
    count D a ≤ 4 := by
  let S : Finset (ZMod m) := {b, c}
  let f (w : ModularRoot D a) : S × Fin 2 :=
    ⟨⟨w.val.val, by simpa [S] using h w⟩,
      ⟨w.val.val / m, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne m))).mpr
        (by rw [mul_comm, ← ha]; exact w.val.val_lt)⟩⟩
  have inj : Function.Injective f := by
    intro v w he
    have hhi := congrArg (fun z : S × Fin 2 => z.2.val) he
    have hlo := congrArg (fun z : S × Fin 2 => z.1.val.val) he
    change v.val.val / m = w.val.val / m at hhi
    change ((v.val.val : ZMod m)).val = ((w.val.val : ZMod m)).val at hlo
    rw [ZMod.val_natCast, ZMod.val_natCast] at hlo
    apply Subtype.ext
    apply ZMod.val_injective
    rw [← Nat.mod_add_div v.val.val m, ← Nat.mod_add_div w.val.val m, hhi, hlo]
  have hc : S.card ≤ 2 := (Finset.card_insert_le _ _).trans_eq (by simp)
  have hle := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hle
  rw [count, Nat.card_eq_fintype_card]
  exact hle.trans (Nat.mul_le_mul_right 2 hc)

theorem binary_unit_count {D : ℤ} {e : ℕ} (hD : ¬(2 : ℤ) ∣ D) :
    count D (2 ^ e) ≤ 4 := by
  letI : NeZero ((2 : ℕ) ^ e) := ⟨by positivity⟩
  by_cases he : e ≤ 1
  · have h := Fintype.card_le_of_injective (Subtype.val : ModularRoot D (2 ^ e) → ZMod (2 ^ e))
      Subtype.val_injective
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_zmod] at h
    exact h.trans ((Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mpr
      (he.trans (by decide : 1 ≤ 2)))
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  letI : NeZero ((2 : ℕ) ^ e) := ⟨by positivity⟩
  letI : NeZero ((2 : ℕ) ^ (e + 1)) := ⟨by positivity⟩
  by_cases hw : Nonempty (ModularRoot D (2 ^ (e + 1)))
  · obtain ⟨w⟩ := hw
    apply two_residues_card (pow_succ (2 : ℕ) e)
      (w.val.val : ZMod (2 ^ e)) (-(w.val.val : ZMod (2 ^ e)))
    intro v
    have hvr : ¬(2 : ℤ) ∣ (v.val.val : ℤ) := fun h =>
      roots_of_unit_rhs Nat.prime_two (Nat.succ_pos e) hD v (Int.natCast_dvd_natCast.mp h)
    have hwr : ¬(2 : ℤ) ∣ (w.val.val : ℤ) := fun h =>
      roots_of_unit_rhs Nat.prime_two (Nat.succ_pos e) hD w (Int.natCast_dvd_natCast.mp h)
    have hdm : (2 : ℤ) ∣ (v.val.val : ℤ) - (w.val.val : ℤ) := by omega
    have hdp : (2 : ℤ) ∣ (v.val.val : ℤ) + (w.val.val : ℤ) := by omega
    obtain ⟨x, hx⟩ := hdm
    obtain ⟨y, hy⟩ := hdp
    have hprod : (2 : ℤ) ^ (e + 1) ∣ (2 * x) * (2 * y) := by
      rw [← hx, ← hy]
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using subtract_squares v w
    by_cases hpx : (2 : ℤ) ∣ x
    · have hpy : ¬(2 : ℤ) ∣ y := by omega
      have hswap : 2 * (2 : ℤ) ^ e ∣ 2 * (y * (2 * x)) := by
        rw [← pow_succ', ← mul_assoc, mul_comm (2 * y)]
        exact hprod
      have hret := dvd_right_of_prime_pow Nat.prime_two hpy
        ((mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp hswap)
      rw [← hx] at hret
      have hd : ((2 ^ e : ℕ) : ℤ) ∣ (v.val.val : ℤ) - (w.val.val : ℤ) := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hret
      apply Or.inl
      simpa only [Int.cast_natCast] using cast_equal_of_dvd_sub hd
    · have hswap : 2 * (2 : ℤ) ^ e ∣ 2 * (x * (2 * y)) := by
        rw [← pow_succ', ← mul_assoc]
        exact hprod
      have hret := dvd_right_of_prime_pow Nat.prime_two hpx
        ((mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp hswap)
      rw [← hy] at hret
      have hsub : ((2 ^ e : ℕ) : ℤ) ∣ (v.val.val : ℤ) - (-(w.val.val : ℤ)) := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat, sub_neg_eq_add] using hret
      apply Or.inr
      simpa only [Int.cast_natCast, Int.cast_neg] using cast_equal_of_dvd_sub hsub
  · haveI : IsEmpty (ModularRoot D (2 ^ (e + 1))) := not_nonempty_iff.mp hw
    rw [count, Nat.card_eq_fintype_card, Fintype.card_of_isEmpty]
    decide

def weight (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | e + 2 => e + 3 + p * weight p e

def localFactor (p : ℕ) : ℕ := if p = 2 then 4 else 1

theorem weight_height (p e : ℕ) : e + 1 ≤ weight p e := by
  cases e with
  | zero => norm_num [weight]
  | succ e =>
    cases e with
    | zero => norm_num [weight]
    | succ e => simp only [weight]; exact Nat.le_add_right _ _

private theorem count_of_empty {D : ℤ} {a : ℕ} [NeZero a]
    (h : ¬Nonempty (ModularRoot D a)) : count D a = 0 := by
  haveI : IsEmpty (ModularRoot D a) := not_nonempty_iff.mp h
  rw [count, Nat.card_eq_fintype_card, Fintype.card_of_isEmpty]

private theorem ramified_prime_count {D : ℤ} {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ D) :
    count D (p ^ 1) ≤ 1 := by
  letI : NeZero (p ^ 1) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hw (w : ModularRoot D (p ^ 1)) : w.val.val = 0 := by
    have hdv := roots_of_divisible_rhs (e := 1) hp (by decide) hd w
    have hlt : w.val.val < p := by simpa only [pow_one] using w.val.val_lt
    exact Nat.eq_zero_of_dvd_of_lt hdv hlt
  let f (_ : ModularRoot D (p ^ 1)) : Unit := ()
  have hi : Function.Injective f := by
    intro v w _
    apply Subtype.ext
    apply ZMod.val_injective
    rw [hw v, hw w]
  simpa only [count, Nat.card_eq_fintype_card, Fintype.card_unit]
    using Fintype.card_le_of_injective f hi

private theorem unit_bound {D : ℤ} {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hd : ¬(p : ℤ) ∣ D) : count D (p ^ e) ≤ localFactor p * weight p e := by
  by_cases h2 : p = 2
  · subst p
    rw [localFactor, if_pos rfl]
    exact (binary_unit_count hd).trans (by have := weight_height 2 e; omega)
  · rw [localFactor, if_neg h2, one_mul]
    exact (odd_unit_count hp h2 he hd).trans ((by omega : 2 ≤ e + 1).trans (weight_height p e))

/-- For odd prime powers the exact root count is bounded by the local
divisor weight. The single 2-primary block is allowed the factor four. -/
theorem prime_power_bound {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∀ D : ℤ, count D (p ^ e) ≤ localFactor p * weight p e := by
  induction e using Nat.twoStepInduction with
  | zero =>
    intro D
    rw [pow_zero, count_one, weight, mul_one]
    simp only [localFactor]
    split <;> decide
  | one =>
    intro D
    by_cases hd : (p : ℤ) ∣ D
    · rw [weight]
      apply (ramified_prime_count hp hd).trans
      simp only [localFactor]
      split <;> decide
    · exact unit_bound hp (by decide) hd
  | more e ih _ =>
    intro D
    by_cases hd : (p : ℤ) ∣ D
    · letI : NeZero (p ^ (e + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      by_cases hw : Nonempty (ModularRoot D (p ^ (e + 2)))
      · obtain ⟨w⟩ := hw
        have hr := roots_of_divisible_rhs hp (e := e + 2) (by omega) hd
        obtain ⟨D', hD'⟩ := square_divides_rhs hp w (hr w)
        have hc := (descend_count hp hD' hr).trans (Nat.mul_le_mul_left p (ih D'))
        apply hc.trans
        rw [weight, mul_add]
        have hmul : p * (localFactor p * weight p e) =
            localFactor p * (p * weight p e) := by ac_rfl
        rw [hmul]
        exact Nat.le_add_left _ _
      · rw [count_of_empty hw]
        exact Nat.zero_le _
    · exact unit_bound hp (by omega) hd

end KalaiPrimePowerRoots

#print axioms KalaiPrimePowerRoots.descend_count
#print axioms KalaiPrimePowerRoots.descend_count_exact
#print axioms KalaiPrimePowerRoots.odd_unit_count
#print axioms KalaiPrimePowerRoots.binary_unit_count
#print axioms KalaiPrimePowerRoots.prime_power_bound
