module

public import KalaiTonelli

@[expose] public section

/-! Astra 6.2. Compressed physical indices when a prime power divides
the right side, and after removing an even valuation. -/

namespace KalaiRamifiedRoots
open KalaiRootCRT KalaiHenselRoot

theorem representative_dvd {D : ℤ} {a : ℕ} [NeZero a] (w : ModularRoot D a) :
    (a : ℤ) ∣ (w.val.val : ℤ) ^ 2 - D := by
  apply (root_dvd_iff D _ a).mpr
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  exact w.property

private theorem power_dvd_square_iff {p e r : ℕ} (hp : p.Prime) :
    p ^ e ∣ r ^ 2 ↔ p ^ ((e+1)/2) ∣ r := by
  by_cases hr : r = 0
  · simp [hr]
  rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero _ hr), hp.pow_dvd_iff_le_factorization hr,
    Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
  omega

/-- For zero right side, a single index in [0,p^floor(e/2)) gives
the actual root p^ceil(e/2) times that index. -/
def zeroRoot {p e : ℕ} {D : ℤ} (hD : (p : ℤ) ^ e ∣ D) (i : Fin (p ^ (e/2))) :
    ModularRoot D (p ^ e) := by
  refine ⟨(p ^ ((e+1)/2) * i.val : ℕ), ?_⟩
  have hpow : p ^ e ∣ (p ^ ((e+1)/2) * i.val) ^ 2 := by
    rw [mul_pow, ← pow_mul]
    exact (pow_dvd_pow p (by omega)).trans (dvd_mul_right _ _)
  have hd : ((p ^ e : ℕ) : ℤ) ∣ ((p ^ ((e+1)/2) * i.val : ℕ) : ℤ) ^ 2 - D := by
    rw [Nat.cast_pow]
    exact dvd_sub (by simpa only [Nat.cast_pow] using Int.natCast_dvd_natCast.mpr hpow) hD
  simpa only [Int.cast_natCast] using (root_dvd_iff D _ _).mp hd

theorem zero_root_bijective {p e : ℕ} (hp : p.Prime) {D : ℤ}
    (hD : (p : ℤ) ^ e ∣ D) : Function.Bijective (zeroRoot hD) := by
  letI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hm : p ^ ((e + 1) / 2) * p ^ (e/2) = p ^ e := by rw [← pow_add, show (e+1)/2+e/2=e by omega]
  have hpos : 0 < p ^ ((e+1)/2) := pow_pos hp.pos _
  have hval (i : Fin (p ^ (e/2))) : (zeroRoot hD i).val.val = p ^ ((e+1)/2) * i.val := by
    apply ZMod.val_natCast_of_lt
    exact (Nat.mul_lt_mul_of_pos_left i.isLt hpos).trans_eq hm
  refine ⟨?_, ?_⟩
  · intro u v he
    have h := congrArg (fun w : ModularRoot D (p^e) => w.val.val) he
    change (zeroRoot hD u).val.val = (zeroRoot hD v).val.val at h
    rw [hval u, hval v] at h
    exact Fin.ext (Nat.mul_left_cancel hpos h)
  · intro w
    let r := w.val.val
    have hd := representative_dvd w
    have hd' : ((p ^ e : ℕ) : ℤ) ∣ D := by simpa only [Nat.cast_pow] using hD
    have hs : p ^ e ∣ r ^ 2 := Int.natCast_dvd_natCast.mp (by
      rw [Nat.cast_pow r 2]
      convert dvd_add hd hd' using 1
      dsimp only [r]
      ring)
    have hr := (power_dvd_square_iff hp).mp hs
    have hcut : r / p ^ ((e+1)/2) < p ^ (e/2) := by
      apply (Nat.div_lt_iff_lt_mul hpos).mpr
      rw [mul_comm, hm]
      exact w.val.val_lt
    let i : Fin (p ^ (e/2)) := ⟨r / p ^ ((e+1)/2), hcut⟩
    refine ⟨i, Subtype.ext (ZMod.val_injective _ ?_)⟩
    rw [hval, mul_comm]
    exact Nat.div_mul_cancel hr

/-- A lifted local unit root plus one compact free index. Assumes the
right side was divided by p^(2t) exactly. The exponent m is the modulus
exponent of the divided unit equation. -/
def evenLift {p m t : ℕ} (hp : p.Prime) {D D' : ℤ}
    (heq : D = (p : ℤ) ^ (2*t) * D') (i : Fin (p ^ t)) (base : ModularRoot D' (p ^ m)) :
    ModularRoot D (p ^ (m+2*t)) := by
  letI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let u := base.val.val + p ^ m * i.val
  have hu : (p : ℤ) ^ m ∣ (u : ℤ) ^ 2 - D' := by
    obtain ⟨a, ha⟩ := representative_dvd base
    refine ⟨a + 2 * (base.val.val : ℤ) * (i.val : ℤ) + (p : ℤ)^m * (i.val : ℤ)^2, ?_⟩
    push_cast [u] at ha ⊢
    linear_combination ha
  refine ⟨(p ^ t * u : ℕ), ?_⟩
  have hd : ((p ^ (m+2*t) : ℕ) : ℤ) ∣ ((p ^ t * u : ℕ) : ℤ)^2 - D := by
    rw [Nat.cast_pow, pow_add, Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul, mul_comm t,
      heq, mul_comm ((p : ℤ)^m), ← mul_sub]
    exact mul_dvd_mul_left _ hu
  simpa only [Int.cast_natCast] using (root_dvd_iff D _ _).mp hd

theorem even_lift_bijective {p m t : ℕ} (hp : p.Prime) {D D' : ℤ}
    (heq : D = (p : ℤ) ^ (2*t) * D') :
    Function.Bijective (fun z : Fin (p ^ t) × ModularRoot D' (p ^ m) => evenLift hp heq z.1 z.2) := by
  letI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  letI : NeZero (p ^ (m+2*t)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hm : 0 < p ^ m := pow_pos hp.pos _
  have ht : 0 < p ^ t := pow_pos hp.pos _
  have hprod : p ^ t * (p ^ m * p ^ t) = p ^ (m+2*t) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hvalue (i : Fin (p ^ t)) (b : ModularRoot D' (p ^ m)) :
      (evenLift hp heq i b).val.val = p ^ t * (b.val.val + p ^ m * i.val) := by
    apply ZMod.val_natCast_of_lt
    rw [← hprod]
    apply Nat.mul_lt_mul_of_pos_left _ ht
    have hbase : b.val.val < p ^ m := b.val.val_lt
    calc
      _ < p ^ m * (i.val + 1) := by rw [mul_add, mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ i.isLt
  refine ⟨?_, ?_⟩
  · rintro ⟨i, b⟩ ⟨j, c⟩ h
    have h' := congrArg (fun w : ModularRoot D (p ^ (m+2*t)) => w.val.val) h
    change (evenLift hp heq i b).val.val = (evenLift hp heq j c).val.val at h'
    rw [hvalue, hvalue] at h'
    have hu := Nat.mul_left_cancel ht h'
    have hlo := congrArg (fun z : ℕ => z % (p^m)) hu
    have hhi := congrArg (fun z : ℕ => z / (p^m)) hu
    rw [add_comm b.val.val, add_comm c.val.val] at hlo hhi
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt b.val.val_lt, Nat.mod_eq_of_lt c.val.val_lt] at hlo
    simp only [Nat.mul_add_div hm, Nat.div_eq_of_lt b.val.val_lt, Nat.div_eq_of_lt c.val.val_lt,
      add_zero] at hhi
    exact Prod.ext (Fin.ext hhi) (Subtype.ext (ZMod.val_injective _ hlo))
  · intro w
    let r := w.val.val
    have hd := representative_dvd w
    have hpow : (p : ℤ) ^ (2*t) ∣ ((p ^ (m+2*t) : ℕ) : ℤ) := by
      rw [Nat.cast_pow, pow_add]
      exact dvd_mul_left _ _
    have hD : (p : ℤ) ^ (2*t) ∣ D := by rw [heq]; exact dvd_mul_right _ _
    have hr2 : p ^ (2*t) ∣ r ^ 2 := by
      apply Int.natCast_dvd_natCast.mp
      simp only [Nat.cast_pow]
      convert dvd_add (hpow.trans hd) hD using 1
      dsimp only [r]
      ring
    have hr : p ^ t ∣ r := by
      have hrec := (power_dvd_square_iff hp).mp hr2
      rwa [show (2*t+1)/2 = t by omega] at hrec
    let u := r / p ^ t
    have hu : u * p ^ t = r := Nat.div_mul_cancel hr
    have hcut : u < p ^ m * p ^ t := by
      have hv := w.val.val_lt
      rw [show w.val.val = r from rfl, ← hu, ← hprod, mul_comm (p^t)] at hv
      exact Nat.lt_of_mul_lt_mul_right hv
    have hbase : (u : ZMod (p ^ m)) ^ 2 = (D' : ZMod (p ^ m)) := by
      rw [show w.val.val = r from rfl, ← hu, heq, Nat.cast_pow, Nat.cast_mul,
        Nat.cast_pow, pow_add, mul_pow, ← pow_mul, mul_comm t,
        mul_comm ((p : ℤ)^m), mul_comm ((u : ℤ)^2), ← mul_sub] at hd
      have hb : ((p ^ m : ℕ) : ℤ) ∣ (u : ℤ)^2 - D' := by
        rw [Nat.cast_pow]
        exact (mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero))).mp hd
      simpa only [Int.cast_natCast] using (root_dvd_iff D' _ _).mp hb
    let b : ModularRoot D' (p ^ m) := ⟨u, hbase⟩
    let i : Fin (p ^ t) := ⟨u / p ^ m, (Nat.div_lt_iff_lt_mul hm).mpr (by
      rw [mul_comm]; exact hcut)⟩
    refine ⟨(i, b), Subtype.ext (ZMod.val_injective _ ?_)⟩
    change (evenLift hp heq i b).val.val = r
    rw [hvalue]
    change p ^ t * (((u : ZMod (p ^ m))).val + p ^ m * (u / p ^ m)) = r
    rw [ZMod.val_natCast, Nat.mod_add_div, mul_comm]
    exact hu

theorem zero_count {p e : ℕ} (hp : p.Prime) {D : ℤ} (hD : (p : ℤ) ^ e ∣ D) :
    count D (p ^ e) = p ^ (e/2) := by
  rw [count, ← Nat.card_congr (Equiv.ofBijective _ (zero_root_bijective hp hD)),
    Nat.card_eq_fintype_card, Fintype.card_fin]

theorem even_count {p m t : ℕ} (hp : p.Prime) {D D' : ℤ}
    (heq : D = (p : ℤ) ^ (2*t) * D') :
    count D (p ^ (m+2*t)) = p ^ t * count D' (p ^ m) := by
  have hfin (n : ℕ) : Nat.card (Fin n) = n := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [count, ← Nat.card_congr (Equiv.ofBijective _ (even_lift_bijective hp heq)),
    Nat.card_prod, hfin]
  rfl

/-- The first nonzero valuation after peeling pairs of powers is odd
precisely when the remaining right side is divisible by p but not p².
No square root exists modulo p^m when m≥2 in that case. -/
theorem valuation_one_empty {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) {D : ℤ}
    (h1 : (p : ℤ) ∣ D) (h2 : ¬(p : ℤ) ^ 2 ∣ D) :
    IsEmpty (ModularRoot D (p ^ m)) := by
  letI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨fun w => h2 ?_⟩
  have hd := representative_dvd w
  rw [Nat.cast_pow] at hd
  have hr : (p : ℤ) ∣ (w.val.val : ℤ)^2 := by
    have h0 : (p : ℤ) ∣ (p : ℤ)^m := dvd_pow_self _ (by omega)
    convert dvd_add (h0.trans hd) h1 using 1
    ring
  have hrn : p ∣ w.val.val :=
    hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by simpa only [Nat.cast_pow] using hr))
  have hv : (p : ℤ)^2 ∣ (w.val.val : ℤ)^2 :=
    pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hrn) 2
  convert dvd_sub hv ((pow_dvd_pow (p:ℤ) hm).trans hd) using 1
  ring

theorem odd_valuation_empty {p m t : ℕ} (hp : p.Prime) (hm : 2 ≤ m) {D D' : ℤ}
    (heq : D = (p : ℤ) ^ (2*t+1) * D') (hD' : ¬(p : ℤ) ∣ D') :
    IsEmpty (ModularRoot D (p ^ (m+2*t))) := by
  have he : D = (p : ℤ)^(2*t) * ((p : ℤ) * D') := by rw [heq, pow_succ, mul_assoc]
  have ho : IsEmpty (ModularRoot ((p : ℤ) * D') (p ^ m)) := by
    apply valuation_one_empty hp hm (dvd_mul_right _ _)
    intro h
    apply hD'
    exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hp.ne_zero)).mp
      (by simpa only [pow_two] using h)
  refine ⟨fun w => ?_⟩
  obtain ⟨⟨_, r⟩, _⟩ := (even_lift_bijective hp he).2 w
  exact ho.false r

/-- Compute the capped valuation using at most e exact divisions.
The zero right side stops at the cap. -/
def strip (p : ℕ) : ℕ → ℤ → ℕ × ℤ
  | 0, D => (0, D)
  | e + 1, D =>
    if (p : ℤ) ∣ D then
      let next := strip p e (D / p)
      (next.1 + 1, next.2)
    else (0, D)

theorem strip_spec (p e : ℕ) (D : ℤ) :
    (strip p e D).1 ≤ e ∧
      D = (p : ℤ) ^ (strip p e D).1 * (strip p e D).2 ∧
      ((strip p e D).1 < e → ¬(p : ℤ) ∣ (strip p e D).2) := by
  induction e generalizing D with
  | zero => simp [strip]
  | succ e ih =>
    by_cases h : (p : ℤ) ∣ D
    · obtain ⟨hb, he, hu⟩ := ih (D / p)
      simp only [strip, if_pos h]
      refine ⟨by omega, ?_, fun hlt => hu (by omega)⟩
      calc
        D = (p : ℤ) * (D / p) := by rw [mul_comm, Int.ediv_mul_cancel h]
        _ = (p : ℤ) * ((p : ℤ) ^ (strip p e (D/p)).1 * (strip p e (D/p)).2) :=
          congrArg (fun v : ℤ => (p : ℤ) * v) he
        _ = _ := by rw [pow_succ', mul_assoc]
    · simp [strip, h]

/-- The even-valuation unit branch with a physical high index and sign
bit, joined directly to the same CRT root type as the unramified branch. -/
def sampleEven (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (D D' : ℤ) (t k : ℕ)
    (he : D = (p : ℤ) ^ (2*t) * D') (hD' : ¬(p : ℤ) ∣ D')
    (z : ZMod p) (index : Fin (p ^ t)) (sign : Bool) :
    Option (ModularRoot D (p ^ (k+1+2*t))) :=
  (KalaiTonelli.sampleUnit p hp2 D' hD' z k sign).map fun w => evenLift Fact.out he index w

theorem sample_even_bijective (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (D D' : ℤ) (t k : ℕ)
    (he : D = (p : ℤ) ^ (2*t) * D') (hD' : ¬(p : ℤ) ∣ D')
    (z : ZMod p) (ha : IsSquare (D' : ZMod p)) (hn : z ≠ 0) (hz : ¬IsSquare z) :
    ∃ f : Fin (p ^ t) × Bool → ModularRoot D (p ^ (k+1+2*t)),
      Function.Bijective f ∧ ∀ i, sampleEven p hp2 D D' t k he hD' z i.1 i.2 = some (f i) := by
  obtain ⟨f, hf, hs⟩ := KalaiTonelli.sample_unit_bijective p hp2 D' hD' z k ha hn hz
  let e := (Equiv.refl (Fin (p ^ t))).prodCongr (Equiv.ofBijective f hf)
  refine ⟨fun i => evenLift Fact.out he i.1 (f i.2),
    (even_lift_bijective Fact.out he).comp e.bijective, ?_⟩
  intro i
  simp [sampleEven, hs]

example : (zeroRoot (p := 5) (e := 5) (D := 0) (by decide) ⟨24, by decide⟩).val.val = 3000 :=
  by decide


end KalaiRamifiedRoots

#print axioms KalaiRamifiedRoots.zero_root_bijective
#print axioms KalaiRamifiedRoots.even_lift_bijective

#print axioms KalaiRamifiedRoots.odd_valuation_empty
#print axioms KalaiRamifiedRoots.strip_spec
#print axioms KalaiRamifiedRoots.sample_even_bijective
