module

public import KalaiPhysicalFilter
public import Mathlib.NumberTheory.LegendreSymbol.Basic

@[expose] public section

/-! Astra 6.2. The odd-prime unit-derivative Hensel digit and executable
local root selection for the printed factored class sampler. -/

namespace KalaiHenselRoot
open KalaiRootCRT

/-- The exact single Hensel digit from the unit derivative 2r. -/
def digit (p e : ℕ) (D r : ℤ) : ZMod p :=
  ((D - r ^ 2) / (p : ℤ) ^ e : ℤ) * ((2 * r : ℤ) : ZMod p)⁻¹

/-- Append one p-adic digit, retaining an integer representative. -/
def step (p e : ℕ) (D r : ℤ) : ℤ :=
  r + (p : ℤ) ^ e * (digit p e D r).val

/-- k steps after the initial root modulo p produce a root modulo p^(k+1). -/
def lift (p : ℕ) : ℕ → ℤ → ℤ → ℤ
  | 0, _, r => r
  | k + 1, D, r => step p (k + 1) D (lift p k D r)

theorem root_dvd_iff (D r : ℤ) (m : ℕ) :
    (m : ℤ) ∣ r ^ 2 - D ↔ ((r : ZMod m) ^ 2 = (D : ZMod m)) := by
  rw [← sub_eq_zero, ← Int.cast_pow, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem two_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hp : p.Prime := Fact.out
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp
    (show ((2 : ℕ) : ZMod p) = 0 from h)
  exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)

private theorem root_unit {p : ℕ} [Fact p.Prime] {D r : ℤ}
    (hD : ¬(p : ℤ) ∣ D) (hr : (p : ℤ) ∣ r ^ 2 - D) : (r : ZMod p) ≠ 0 := by
  intro hz
  have h := (root_dvd_iff D r p).mp hr
  rw [hz, zero_pow (by decide)] at h
  exact hD ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp h.symm)

theorem step_sound {p e : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (he : 0 < e)
    {D r : ℤ} (hD : ¬(p : ℤ) ∣ D) (hr : (p : ℤ) ^ e ∣ r ^ 2 - D) :
    (p : ℤ) ^ (e + 1) ∣ (step p e D r) ^ 2 - D := by
  let m : ℤ := (p : ℤ) ^ e
  let q : ℤ := (D - r ^ 2) / m
  let k : ℤ := (digit p e D r).val
  have hpm : (p : ℤ) ∣ m := dvd_pow_self _ he.ne'
  have hq : q * m = D - r ^ 2 := by
    apply Int.ediv_mul_cancel
    convert dvd_neg.mpr hr using 1
    ring
  have hrp := root_unit hD (hpm.trans hr)
  have hder : ((2 * r : ℤ) : ZMod p) ≠ 0 := by
    push_cast
    exact mul_ne_zero (two_ne_zero hp2) hrp
  have hdigit : (k : ZMod p) = (q : ZMod p) * ((2 * r : ℤ) : ZMod p)⁻¹ := by
    dsimp only [k]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rfl
  have hd : (p : ℤ) ∣ 2 * r * k - q := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, Int.cast_mul, hdigit]
    rw [mul_comm (q : ZMod p), ← mul_assoc, mul_inv_cancel₀ hder, one_mul, sub_self]
  have hmul : (p : ℤ) ∣ (2 * r * k - q) + m * k ^ 2 :=
    dvd_add hd (dvd_mul_of_dvd_left hpm _)
  rw [pow_succ, mul_comm]
  change (p : ℤ) * m ∣ (r + m * k) ^ 2 - D
  have hidentity : (r + m * k) ^ 2 - D = m * ((2 * r * k - q) + m * k ^ 2) := by
    linear_combination hq
  rw [hidentity, mul_comm m]
  exact mul_dvd_mul_right hmul m

theorem lift_sound {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {D r : ℤ} (hD : ¬(p : ℤ) ∣ D) (hr : (p : ℤ) ∣ r ^ 2 - D) (k : ℕ) :
    (p : ℤ) ^ (k + 1) ∣ (lift p k D r) ^ 2 - D := by
  induction k with
  | zero => simpa only [lift, Nat.zero_add, pow_one] using hr
  | succ k ih =>
    exact step_sound hp2 (Nat.succ_pos k) hD ih

/-- An actual root modulo p goes through the printed Hensel routine to
become a physical modular root usable by the CRT stage. -/
def liftedRoot {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {D : ℤ}
    (hD : ¬(p : ℤ) ∣ D) (w : ModularRoot D p) (k : ℕ) :
    ModularRoot D (p ^ (k + 1)) := by
  let r : ℤ := w.val.val
  have hr : (p : ℤ) ∣ r ^ 2 - D := (root_dvd_iff D r p).mpr (by
    dsimp only [r]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    exact w.property)
  refine ⟨lift p k D r, (root_dvd_iff D _ _).mp ?_⟩
  rw [Nat.cast_pow]
  exact lift_sound hp2 hD hr k

/-- Choose the first lifted root or its negative with a fair bit. -/
def signRoot {D : ℤ} {a : ℕ} (w : ModularRoot D a) : Bool → ModularRoot D a
  | false => w
  | true => ⟨-w.val, by rw [neg_sq, w.property]⟩

private theorem root_ne_neg {p e : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (he : 0 < e) {D : ℤ} (hD : ¬(p : ℤ) ∣ D) (w : ModularRoot D (p ^ e)) :
    w.val ≠ -w.val := by
  let red := ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)
  let z := red w.val
  have hsq : z ^ 2 = (D : ZMod p) := by
    dsimp only [z]
    rw [← map_pow, w.property, map_intCast]
  have hz : z ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hsq
    exact hD ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp hsq.symm)
  intro heq
  have heq' : z = -z := by
    dsimp only [z]
    rw [← map_neg, ← heq]
  apply (mul_ne_zero (two_ne_zero hp2) hz)
  rw [two_mul]
  exact (congrArg (fun x => z + x) heq').trans (by simp)

theorem sign_bijective {p e : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (he : 0 < e) {D : ℤ} (hD : ¬(p : ℤ) ∣ D) (w : ModularRoot D (p ^ e)) :
    Function.Bijective (signRoot w) := by
  letI : NeZero (p ^ e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hne := root_ne_neg hp2 he hD w
  have hi : Function.Injective (signRoot w) := by
    intro x y h
    cases x <;> cases y
    · rfl
    · exact (hne (congrArg Subtype.val h)).elim
    · exact (hne (congrArg Subtype.val h).symm).elim
    · rfl
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨hi, le_antisymm (Fintype.card_le_of_injective _ hi) ?_⟩
  rw [Fintype.card_bool, ← Nat.card_eq_fintype_card]
  exact KalaiPrimePowerRoots.odd_unit_count Fact.out hp2 he hD

/-- The two uniform sign choices on the actual modular root calculated
by Hensel lifting cover exactly the physical local roots used by CRT. -/
def localRoot {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {D : ℤ}
    (hD : ¬(p : ℤ) ∣ D) (w : ModularRoot D p) (k : ℕ) :
    Bool → ModularRoot D (p ^ (k + 1)) :=
  signRoot (liftedRoot hp2 hD w k)

theorem local_root_bijective {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {D : ℤ}
    (hD : ¬(p : ℤ) ∣ D) (w : ModularRoot D p) (k : ℕ) :
    Function.Bijective (localRoot hp2 hD w k) :=
  sign_bijective hp2 (Nat.succ_pos k) hD _

theorem local_count {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {D : ℤ}
    (hD : ¬(p : ℤ) ∣ D) (w : ModularRoot D p) (k : ℕ) :
    count D (p ^ (k + 1)) = 2 := by
  rw [count, ← Nat.card_congr (Equiv.ofBijective _ (local_root_bijective hp2 hD w k)),
    Nat.card_eq_fintype_card, Fintype.card_bool]


/-- Reduce any prime-power root to its actual base-prime root. -/
def reduceRoot {p e : ℕ} (he : 0 < e) {D : ℤ}
    (w : ModularRoot D (p ^ e)) : ModularRoot D p := by
  let red := ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)
  refine ⟨red w.val, ?_⟩
  rw [← map_pow, w.property, map_intCast]

theorem local_empty_of_base_empty {p e : ℕ} [Fact p.Prime] (he : 0 < e) {D : ℤ}
    (h : ¬Nonempty (ModularRoot D p)) : count D (p ^ e) = 0 := by
  letI : IsEmpty (ModularRoot D (p ^ e)) := ⟨fun w => h ⟨reduceRoot he w⟩⟩
  letI : NeZero (p ^ e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [count, Nat.card_eq_fintype_card, Fintype.card_of_isEmpty]

section Example
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def testedLocal := @localRoot 7 _ (by decide) 2 (by decide)
  (⟨3, by decide⟩ : ModularRoot 2 7) 1

example : (testedLocal false).val.val = 10 := by decide +kernel
example : (testedLocal true).val.val = 39 := by decide +kernel
end Example


end KalaiHenselRoot

#print axioms KalaiHenselRoot.step_sound
#print axioms KalaiHenselRoot.lift_sound

#print axioms KalaiHenselRoot.local_root_bijective
#print axioms KalaiHenselRoot.local_count
