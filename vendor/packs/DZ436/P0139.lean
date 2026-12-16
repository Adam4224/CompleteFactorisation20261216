-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0080
public import DZ436.P0112
public import DZ436.P0053
public import DZ436.P0062
public import DZ436.P0111
public import DZ436.P0116
public import DZ436.P0086
public import DZ436.P0071
public import DZ436.P0088
public import DZ436.P0094
public import DZ436.P0134

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.RationalPrimeFactorization
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# Prime factorization of a nonzero rational number

This file records the elementary rational factorization needed for the
principal-idele calculation over `ℚ`.  At a fixed rational prime `p`, removing
the `p`-power from `x : ℚˣ` leaves the sign of `x` times the finite product of
the powers of all primes different from `p`.

The last declarations package rational `p`-adic units as units of `ℤ_[p]` and
identify the reduction of a natural unit modulo `p ^ k`.
-/

open scoped BigOperators Classical

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

local instance (p : Nat.Primes) : Fact p.1.Prime :=
  ⟨p.2⟩

/-- A finite set containing every prime occurring in the numerator or
denominator of `x`, as well as the distinguished prime `p`. -/
def rationalPrimeFactorizationSupport
    (x : ℚˣ) (p : Nat.Primes) : Finset ℕ :=
  (Finset.range
    (max (max (x : ℚ).num.natAbs (x : ℚ).den) p.1 + 1)).filter
      Nat.Prime

theorem mem_rationalPrimeFactorizationSupport
    (x : ℚˣ) (p : Nat.Primes) :
    p.1 ∈ rationalPrimeFactorizationSupport x p := by
  rw [rationalPrimeFactorizationSupport, Finset.mem_filter,
    Finset.mem_range]
  exact
    ⟨Nat.lt_succ_of_le
        (le_max_right
          (max (x : ℚ).num.natAbs (x : ℚ).den) p.1),
      p.2⟩

/-- The rational `p`-adic unit part of `x`: multiply `x` by the inverse of
its `p`-power. -/
def rationalPrimeUnit (x : ℚˣ) (p : Nat.Primes) : ℚˣ :=
  (Units.mk0 (p.1 : ℚ) (by exact_mod_cast p.2.ne_zero)) ^
      (-padicValRat p.1 (x : ℚ)) * x

@[simp]
theorem rationalPrimeUnit_val (x : ℚˣ) (p : Nat.Primes) :
    (rationalPrimeUnit x p : ℚ) =
      (p.1 : ℚ) ^ (-padicValRat p.1 (x : ℚ)) * (x : ℚ) := by
  simp [rationalPrimeUnit]

/-- Removing the `p`-power from a nonzero rational number leaves
`p`-adic valuation zero. -/
@[simp]
theorem padicValRat_rationalPrimeUnit
    (x : ℚˣ) (p : Nat.Primes) :
    padicValRat p.1 (rationalPrimeUnit x p : ℚ) = 0 := by
  have hp0 : (p.1 : ℚ) ≠ 0 := by
    exact_mod_cast p.2.ne_zero
  have hpow0 :
      (p.1 : ℚ) ^ (-padicValRat p.1 (x : ℚ)) ≠ 0 :=
    zpow_ne_zero _ hp0
  rw [rationalPrimeUnit_val,
    padicValRat.mul hpow0 x.ne_zero,
    padicValRat.zpow,
    padicValRat.self p.2.one_lt]
  ring

/-- The ordinary prime factorization of a nonzero rational number, over the
finite support chosen by `rationalPrimeFactorizationSupport`. -/
theorem rational_factorization_over_support
    (x : ℚˣ) (p : Nat.Primes) :
    (x : ℚ) =
      (((x : ℚ).num.sign : ℤ) : ℚ) *
        ∏ q ∈ rationalPrimeFactorizationSupport x p,
          (q : ℚ) ^ padicValRat q (x : ℚ) := by
  let r : ℚ := x
  let B : ℕ := max (max r.num.natAbs r.den) p.1 + 1
  let s : Finset ℕ := (Finset.range B).filter Nat.Prime
  have hsupport :
      rationalPrimeFactorizationSupport x p = s := by
    rfl
  have hnum0 : r.num.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr
      (Rat.num_ne_zero.mpr x.ne_zero)
  have hden0 : r.den ≠ 0 :=
    r.den_ne_zero
  have hnum_lt : r.num.natAbs < B := by
    exact
      Nat.lt_succ_of_le
        (le_trans
          (le_max_left r.num.natAbs r.den)
          (le_max_left (max r.num.natAbs r.den) p.1))
  have hden_lt : r.den < B := by
    exact
      Nat.lt_succ_of_le
        (le_trans
          (le_max_right r.num.natAbs r.den)
          (le_max_left (max r.num.natAbs r.den) p.1))
  have hnumNat :=
    Nat.prod_pow_prime_padicValNat
      r.num.natAbs hnum0 B hnum_lt
  have hdenNat :=
    Nat.prod_pow_prime_padicValNat
      r.den hden0 B hden_lt
  have hnum :
      (∏ q ∈ s,
        (q : ℚ) ^ padicValNat q r.num.natAbs) =
          (r.num.natAbs : ℚ) := by
    simp only [Nat.padicValNat_def]
    norm_cast
  have hden :
      (∏ q ∈ s,
        (q : ℚ) ^ padicValNat q r.den) =
          (r.den : ℚ) := by
    simp only [Nat.padicValNat_def]
    norm_cast
  have hsign :
      (r.num : ℚ) =
        (((r.num.sign : ℤ) : ℚ)) * (r.num.natAbs : ℚ) := by
    have hsignInt :
        r.num.sign * (r.num.natAbs : ℤ) = r.num :=
      Int.sign_mul_natAbs r.num
    calc
      (r.num : ℚ) =
          ((r.num.sign * (r.num.natAbs : ℤ) : ℤ) : ℚ) :=
        congrArg (fun z : ℤ => (z : ℚ)) hsignInt.symm
      _ =
          (((r.num.sign : ℤ) : ℚ)) * (r.num.natAbs : ℚ) := by
        norm_num
  have hprod :
      (∏ q ∈ s, (q : ℚ) ^ padicValRat q r) =
        (r.num.natAbs : ℚ) / (r.den : ℚ) := by
    calc
      (∏ q ∈ s, (q : ℚ) ^ padicValRat q r) =
          ∏ q ∈ s,
            (q : ℚ) ^ padicValNat q r.num.natAbs /
              (q : ℚ) ^ padicValNat q r.den := by
        apply Finset.prod_congr rfl
        intro q hq
        have hqprime : q.Prime :=
          (Finset.mem_filter.mp hq).2
        rw [padicValRat_def, padicValInt,
          zpow_sub₀ (by exact_mod_cast hqprime.ne_zero),
          zpow_natCast, zpow_natCast]
        simp only [Nat.padicValNat_def]
      _ =
          (∏ q ∈ s,
              (q : ℚ) ^ padicValNat q r.num.natAbs) /
            ∏ q ∈ s,
              (q : ℚ) ^ padicValNat q r.den := by
        rw [Finset.prod_div_distrib]
      _ = (r.num.natAbs : ℚ) / (r.den : ℚ) := by
        rw [hnum, hden]
  rw [hsupport]
  calc
    (x : ℚ) = (r.num : ℚ) / (r.den : ℚ) := by
      simpa only [r] using r.num_div_den.symm
    _ =
        (((r.num.sign : ℤ) : ℚ)) *
          ((r.num.natAbs : ℚ) / (r.den : ℚ)) := by
      rw [hsign, mul_div_assoc]
    _ =
        (((r.num.sign : ℤ) : ℚ)) *
          ∏ q ∈ s, (q : ℚ) ^ padicValRat q r := by
      rw [hprod]
    _ =
        ((((x : ℚ).num.sign : ℤ) : ℚ)) *
          ∏ q ∈ s, (q : ℚ) ^ padicValRat q (x : ℚ) := by
      rfl

/-- The `p`-adic unit part of `x` is its sign times the finite product of
`q ^ padicValRat q x` over the primes `q ≠ p`. -/
theorem rationalPrimeUnit_factorization
    (x : ℚˣ) (p : Nat.Primes) :
    (rationalPrimeUnit x p : ℚ) =
      (((x : ℚ).num.sign : ℤ) : ℚ) *
        ∏ q ∈ (rationalPrimeFactorizationSupport x p).erase p.1,
          (q : ℚ) ^ padicValRat q (x : ℚ) := by
  let s := rationalPrimeFactorizationSupport x p
  let f : ℕ → ℚ :=
    fun q => (q : ℚ) ^ padicValRat q (x : ℚ)
  have hp_mem : p.1 ∈ s :=
    mem_rationalPrimeFactorizationSupport x p
  have hsplit :
      f p.1 * ∏ q ∈ s.erase p.1, f q =
        ∏ q ∈ s, f q :=
    Finset.mul_prod_erase s f hp_mem
  have hfactor :
      (x : ℚ) =
        (((x : ℚ).num.sign : ℤ) : ℚ) *
          ∏ q ∈ s, f q := by
    simpa only [s, f] using
      rational_factorization_over_support x p
  have hp0 : (p.1 : ℚ) ≠ 0 := by
    exact_mod_cast p.2.ne_zero
  rw [rationalPrimeUnit_val]
  calc
    (p.1 : ℚ) ^ (-padicValRat p.1 (x : ℚ)) * (x : ℚ) =
        (p.1 : ℚ) ^ (-padicValRat p.1 (x : ℚ)) *
          ((((x : ℚ).num.sign : ℤ) : ℚ) *
            ∏ q ∈ s, f q) :=
      congrArg
        (fun y : ℚ =>
          (p.1 : ℚ) ^ (-padicValRat p.1 (x : ℚ)) * y)
        hfactor
    _ =
        (p.1 : ℚ) ^ (-padicValRat p.1 (x : ℚ)) *
          ((((x : ℚ).num.sign : ℤ) : ℚ) *
            (f p.1 * ∏ q ∈ s.erase p.1, f q)) := by
      rw [hsplit]
    _ =
        (((x : ℚ).num.sign : ℤ) : ℚ) *
          (((p.1 : ℚ) ^ (-padicValRat p.1 (x : ℚ)) *
              (p.1 : ℚ) ^ padicValRat p.1 (x : ℚ)) *
            ∏ q ∈ s.erase p.1, f q) := by
      dsimp only [f]
      ring
    _ =
        (((x : ℚ).num.sign : ℤ) : ℚ) *
          ∏ q ∈ s.erase p.1, f q := by
      rw [← zpow_add₀ hp0, neg_add_cancel, zpow_zero, one_mul]
    _ =
        (((x : ℚ).num.sign : ℤ) : ℚ) *
          ∏ q ∈
              (rationalPrimeFactorizationSupport x p).erase p.1,
            (q : ℚ) ^ padicValRat q (x : ℚ) := by
      rfl

/-- A nonzero rational number of `p`-adic valuation zero, regarded as a
unit of the `p`-adic integers. -/
def padicIntUnitOfRat
    (p : Nat.Primes) (y : ℚ)
    (hy : y ≠ 0) (hval : padicValRat p.1 y = 0) :
    ℤ_[p.1]ˣ :=
  PadicInt.mkUnits (u := (y : ℚ_[p.1])) (by
    rw [Padic.eq_padicNorm,
      padicNorm.eq_zpow_of_nonzero hy, hval]
    simp)

/-- The underlying `p`-adic number of `padicIntUnitOfRat` is the original
rational number. -/
@[simp]
theorem padicIntUnitOfRat_coe
    (p : Nat.Primes) (y : ℚ)
    (hy : y ≠ 0) (hval : padicValRat p.1 y = 0) :
    (((padicIntUnitOfRat p y hy hval : ℤ_[p.1]) : ℚ_[p.1])) =
      (y : ℚ_[p.1]) := by
  exact PadicInt.mkUnits_eq _

/-- The sign of a nonzero rational numerator is a unit at every finite
prime. -/
theorem padicValRat_rational_num_sign
    (x : ℚˣ) (p : Nat.Primes) :
    padicValRat p.1 ((((x : ℚ).num.sign : ℤ) : ℚ)) = 0 := by
  have hnum : (x : ℚ).num ≠ 0 :=
    Rat.num_ne_zero.mpr x.ne_zero
  rcases lt_or_gt_of_ne hnum with hneg | hpos
  · have hsign : (x : ℚ).num.sign = -1 := by
      rw [Int.sign_eq_sign, sign_neg hneg]
      rfl
    rw [hsign]
    simp
  · have hsign : (x : ℚ).num.sign = 1 := by
      rw [Int.sign_eq_sign, sign_pos hpos]
      rfl
    rw [hsign]
    simp

/-- The actual sign of `x`, regarded as a unit of the `p`-adic integers. -/
def rationalSignPadicUnit
    (x : ℚˣ) (p : Nat.Primes) : ℤ_[p.1]ˣ :=
  padicIntUnitOfRat p ((((x : ℚ).num.sign : ℤ) : ℚ))
    (by
      exact_mod_cast
        (Int.sign_eq_zero_iff_zero.not.mpr
          (Rat.num_ne_zero.mpr x.ne_zero)))
    (padicValRat_rational_num_sign x p)

/-- The underlying `p`-adic number of `rationalSignPadicUnit` is the sign of
the rational numerator. -/
@[simp]
theorem rationalSignPadicUnit_coe
    (x : ℚˣ) (p : Nat.Primes) :
    (((rationalSignPadicUnit x p : ℤ_[p.1]) : ℚ_[p.1])) =
      (((((x : ℚ).num.sign : ℤ) : ℚ) : ℚ_[p.1])) := by
  exact padicIntUnitOfRat_coe _ _ _ _

/-- The value in `ℤ_[p]` of `rationalSignPadicUnit` is the integer sign. -/
@[simp]
theorem rationalSignPadicUnit_val
    (x : ℚˣ) (p : Nat.Primes) :
    (rationalSignPadicUnit x p : ℤ_[p.1]) =
      ((x : ℚ).num.sign : ℤ) := by
  apply Subtype.ext
  simp only [rationalSignPadicUnit_coe, PadicInt.coe_intCast,
    Rat.cast_intCast]

/-- The rational sign unit has square one. -/
@[simp]
theorem rationalSignPadicUnit_sq
    (x : ℚˣ) (p : Nat.Primes) :
    rationalSignPadicUnit x p ^ 2 = 1 := by
  apply Units.ext
  change (rationalSignPadicUnit x p : ℤ_[p.1]) ^ 2 = 1
  rw [rationalSignPadicUnit_val]
  have hnum : (x : ℚ).num ≠ 0 :=
    Rat.num_ne_zero.mpr x.ne_zero
  rcases lt_or_gt_of_ne hnum with hneg | hpos
  · have hsign : (x : ℚ).num.sign = -1 := by
      rw [Int.sign_eq_sign, sign_neg hneg]
      rfl
    rw [hsign]
    simp
  · have hsign : (x : ℚ).num.sign = 1 := by
      rw [Int.sign_eq_sign, sign_pos hpos]
      rfl
    rw [hsign]
    simp

/-- Reduction of the rational sign unit modulo `p ^ k` has the expected
integer value. -/
@[simp]
theorem rationalSignPadicUnit_toZModPow_val
    (x : ℚˣ) (p : Nat.Primes) (k : ℕ) :
    ((Units.map (PadicInt.toZModPow k).toMonoidHom
        (rationalSignPadicUnit x p) :
          (ZMod (p.1 ^ k))ˣ) : ZMod (p.1 ^ k)) =
      ((x : ℚ).num.sign : ℤ) := by
  change
    PadicInt.toZModPow k
        (rationalSignPadicUnit x p : ℤ_[p.1]) =
      ((x : ℚ).num.sign : ℤ)
  rw [rationalSignPadicUnit_val]
  simp

/-- Reduction of the rational sign unit still has square one. -/
@[simp]
theorem rationalSignPadicUnit_toZModPow_sq
    (x : ℚˣ) (p : Nat.Primes) (k : ℕ) :
    Units.map (PadicInt.toZModPow k).toMonoidHom
          (rationalSignPadicUnit x p) ^ 2 =
      1 := by
  rw [← map_pow, rationalSignPadicUnit_sq, map_one]

/-- A natural number prime to `p`, regarded as a unit of `ℤ_[p]`. -/
def padicNatUnit
    (p : Nat.Primes) (q : ℕ) (h : p.1.Coprime q) :
    ℤ_[p.1]ˣ :=
  PadicInt.mkUnits
    (u := (((q : ℤ_[p.1]) : ℚ_[p.1])))
    (by
      simpa using
        (PadicInt.norm_natCast_eq_one_iff (p := p.1)).2 h)

@[simp]
theorem padicNatUnit_val
    (p : Nat.Primes) (q : ℕ) (h : p.1.Coprime q) :
    (padicNatUnit p q h : ℤ_[p.1]) = q := by
  apply Subtype.ext
  rfl

/-- Reducing the canonical `p`-adic unit attached to `q` modulo `p ^ k`
gives the canonical unit represented by `q` in `ZMod (p ^ k)`. -/
@[simp]
theorem padicNatUnit_toZModPow
    (p : Nat.Primes) (q k : ℕ) (h : p.1.Coprime q) :
    Units.map (PadicInt.toZModPow k).toMonoidHom
        (padicNatUnit p q h) =
      ZMod.unitOfCoprime q (h.symm.pow_right k) := by
  apply Units.ext
  simp

/-- The successor of `p` is a `p`-adic unit. -/
theorem padicValRat_rationalPrime_succ
    (p : Nat.Primes) :
    padicValRat p.1 (((p.1 + 1 : ℕ) : ℚ)) = 0 := by
  have hnot :
      ¬ p.1 ∣ p.1 + 1 :=
    p.2.coprime_iff_not_dvd.mp
      (Nat.coprime_self_add_right.mpr
        (Nat.coprime_one_right p.1))
  rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hnot]
  norm_num

/-- A positive natural number greater than one, prime to `p`, gives a
genuine non-torsion unit of `ℤ_[p]`. -/
theorem padicNatUnit_not_isOfFinOrder_of_one_lt
    (p : Nat.Primes) (n : ℕ)
    (hcoprime : p.1.Coprime n)
    (hn : 1 < n) :
    ¬ IsOfFinOrder (padicNatUnit p n hcoprime) := by
  intro hfinite
  obtain ⟨k, hk, hpow⟩ :=
    isOfFinOrder_iff_pow_eq_one.mp hfinite
  have hval :=
    congrArg
      (fun z : ℤ_[p.1]ˣ => (z : ℤ_[p.1]))
      hpow
  have hnat : n ^ k = 1 := by
    rw [Units.val_pow_eq_pow_val,
      padicNatUnit_val] at hval
    simp at hval
    apply Nat.cast_injective (R := ℤ_[p.1])
    simpa only [Nat.cast_pow, Nat.cast_one] using hval
  exact
    (Nat.ne_of_gt
      (Nat.one_lt_pow hk.ne' hn)) hnat

/-- Every member of the rational factorization support is prime. -/
theorem prime_of_mem_rationalPrimeFactorizationSupport
    (x : ℚˣ) (p : Nat.Primes) {q : ℕ}
    (hq : q ∈ rationalPrimeFactorizationSupport x p) :
    q.Prime :=
  (Finset.mem_filter.mp hq).2

/-- The canonical embedding of the natural-number factorization support
into the type of natural primes. -/
def rationalPrimeFactorizationSupportEmbedding
    (x : ℚˣ) (p : Nat.Primes) :
    ↥(rationalPrimeFactorizationSupport x p) ↪ Nat.Primes where
  toFun q :=
    ⟨q.1,
      prime_of_mem_rationalPrimeFactorizationSupport
        x p q.2⟩
  inj' q r h := by
    apply Subtype.ext
    exact
      congrArg (fun z : Nat.Primes => (z : ℕ)) h

/-- The factorization support as an actual finite set of `Nat.Primes`. -/
def rationalPrimeFactorizationPrimeSupport
    (x : ℚˣ) (p : Nat.Primes) : Finset Nat.Primes :=
  Finset.univ.map
    (rationalPrimeFactorizationSupportEmbedding x p)

/-- Membership in the prime-valued support is exactly membership of the
underlying natural number in the original support. -/
@[simp]
theorem mem_rationalPrimeFactorizationPrimeSupport_iff
    (x : ℚˣ) (p : Nat.Primes) (q : Nat.Primes) :
    q ∈ rationalPrimeFactorizationPrimeSupport x p ↔
      q.1 ∈ rationalPrimeFactorizationSupport x p := by
  constructor
  · intro hq
    obtain ⟨r, -, hr⟩ :=
      Finset.mem_map.mp hq
    rw [← hr]
    exact r.2
  · intro hq
    apply Finset.mem_map.mpr
    refine
      ⟨⟨q.1, hq⟩,
        Finset.mem_univ _,
        ?_⟩
    apply Subtype.ext
    rfl

/-- The distinguished prime belongs to the prime-valued support. -/
@[simp]
theorem mem_rationalPrimeFactorizationPrimeSupport
    (x : ℚˣ) (p : Nat.Primes) :
    p ∈ rationalPrimeFactorizationPrimeSupport x p :=
  (mem_rationalPrimeFactorizationPrimeSupport_iff x p p).2
    (mem_rationalPrimeFactorizationSupport x p)

/-- Erasing `p` commutes with passing from natural-number support to
prime-valued support. -/
@[simp]
theorem mem_rationalPrimeFactorizationPrimeSupport_erase_iff
    (x : ℚˣ) (p q : Nat.Primes) :
    q ∈ (rationalPrimeFactorizationPrimeSupport x p).erase p ↔
      q.1 ∈ (rationalPrimeFactorizationSupport x p).erase p.1 := by
  rw [Finset.mem_erase, Finset.mem_erase]
  constructor
  · rintro ⟨hqp, hq⟩
    exact
      ⟨fun hval => hqp (Subtype.ext hval),
        (mem_rationalPrimeFactorizationPrimeSupport_iff
          x p q).1 hq⟩
  · rintro ⟨hval, hq⟩
    exact
      ⟨fun hqp => hval (congrArg Subtype.val hqp),
        (mem_rationalPrimeFactorizationPrimeSupport_iff
          x p q).2 hq⟩

/-- The canonical prime associated with an element of the erased natural
support. -/
def rationalPrimeOfMemFactorizationSupportErase
    (x : ℚˣ) (p : Nat.Primes)
    (q : ↥((rationalPrimeFactorizationSupport x p).erase p.1)) :
    Nat.Primes :=
  ⟨q.1,
    prime_of_mem_rationalPrimeFactorizationSupport
      x p (Finset.mem_of_mem_erase q.2)⟩

/-- The erased natural support and the erased prime-valued support have
canonically equivalent element types. -/
def rationalPrimeFactorizationSupportEraseEquiv
    (x : ℚˣ) (p : Nat.Primes) :
    ↥((rationalPrimeFactorizationSupport x p).erase p.1) ≃
      ↥((rationalPrimeFactorizationPrimeSupport x p).erase p) where
  toFun q :=
    ⟨rationalPrimeOfMemFactorizationSupportErase x p q,
      (mem_rationalPrimeFactorizationPrimeSupport_erase_iff
        x p _).2 q.2⟩
  invFun q :=
    ⟨q.1.1,
      (mem_rationalPrimeFactorizationPrimeSupport_erase_iff
        x p q.1).1 q.2⟩
  left_inv q := by
    apply Subtype.ext
    rfl
  right_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- A prime in the support with `p` erased is coprime to `p`. -/
theorem coprime_of_mem_rationalPrimeFactorizationSupport_erase
    (x : ℚˣ) (p : Nat.Primes) {q : ℕ}
    (hq :
      q ∈ (rationalPrimeFactorizationSupport x p).erase p.1) :
    p.1.Coprime q := by
  have hqprime :
      q.Prime :=
    prime_of_mem_rationalPrimeFactorizationSupport x p
      (Finset.mem_of_mem_erase hq)
  exact
    (Nat.coprime_primes p.2 hqprime).2
      (Finset.ne_of_mem_erase hq).symm

/-- The rational prime-unit factorization, lifted from `ℚ` to an exact
identity of units of `ℤ_[p]`. -/
theorem padicIntUnitOfRat_rationalPrimeUnit_factorization
    (x : ℚˣ) (p : Nat.Primes) :
    padicIntUnitOfRat p (rationalPrimeUnit x p : ℚ)
        (rationalPrimeUnit x p).ne_zero
        (padicValRat_rationalPrimeUnit x p) =
      rationalSignPadicUnit x p *
        ∏ q :
            ↥((rationalPrimeFactorizationSupport x p).erase p.1),
          (padicNatUnit p q.1
              (coprime_of_mem_rationalPrimeFactorizationSupport_erase
                x p q.2)) ^
            padicValRat q.1 (x : ℚ) := by
  let : Fact p.1.Prime := ⟨p.2⟩
  have hQ :=
    congrArg (algebraMap ℚ ℚ_[p.1])
      (rationalPrimeUnit_factorization x p)
  let ι := PadicInt.Coe.ringHom (p := p.1)
  have hι_apply (z : ℤ_[p.1]) :
      ι z = (z : ℚ_[p.1]) := rfl
  have hι : Function.Injective ι :=
    fun _ _ h => PadicInt.ext h
  have hprod :
      (∏ q :
          ↥((rationalPrimeFactorizationSupport x p).erase p.1),
        ι
          (((padicNatUnit p q.1
                (coprime_of_mem_rationalPrimeFactorizationSupport_erase
                  x p q.2)) ^
              padicValRat q.1 (x : ℚ) : ℤ_[p.1]ˣ) : ℤ_[p.1])) =
        ∏ q ∈ (rationalPrimeFactorizationSupport x p).erase p.1,
          (q : ℚ_[p.1]) ^ padicValRat q (x : ℚ) := by
    calc
      _ =
          ∏ q :
              ↥((rationalPrimeFactorizationSupport x p).erase p.1),
            (q.1 : ℚ_[p.1]) ^ padicValRat q.1 (x : ℚ) := by
        apply Finset.prod_congr rfl
        intro q _
        let u : ℤ_[p.1]ˣ :=
          padicNatUnit p q.1
            (coprime_of_mem_rationalPrimeFactorizationSupport_erase
              x p q.2)
        let n : ℤ := padicValRat q.1 (x : ℚ)
        have hu : (u : ℤ_[p.1]) = q.1 := by
          dsimp only [u]
          exact
            padicNatUnit_val p q.1
              (coprime_of_mem_rationalPrimeFactorizationSupport_erase
                x p q.2)
        have huQ : ((u : ℤ_[p.1]) : ℚ_[p.1]) = (q.1 : ℚ_[p.1]) := by
          simpa only [PadicInt.coe_natCast] using
            congrArg (fun z : ℤ_[p.1] => (z : ℚ_[p.1])) hu
        let U : ℤ_[p.1]ˣ →* ℚ_[p.1]ˣ :=
          Units.map ι.toMonoidHom
        have hUQ : ((U u : ℚ_[p.1]ˣ) : ℚ_[p.1]) =
            (q.1 : ℚ_[p.1]) := by
          change ι (u : ℤ_[p.1]) = (q.1 : ℚ_[p.1])
          simpa only [hι_apply] using huQ
        change
          ((((u ^ n : ℤ_[p.1]ˣ) : ℤ_[p.1]) : ℚ_[p.1])) =
            (q.1 : ℚ_[p.1]) ^ n
        calc
          _ = ((U (u ^ n) : ℚ_[p.1]ˣ) : ℚ_[p.1]) := rfl
          _ = (((U u) ^ n : ℚ_[p.1]ˣ) : ℚ_[p.1]) :=
            congrArg (fun v : ℚ_[p.1]ˣ => (v : ℚ_[p.1]))
              (map_zpow U u n)
          _ = ((U u : ℚ_[p.1]ˣ) : ℚ_[p.1]) ^ n :=
            Units.val_zpow_eq_zpow_val (U u) n
          _ = _ := congrArg (fun z : ℚ_[p.1] => z ^ n) hUQ
      _ = _ :=
        Finset.prod_coe_sort
          ((rationalPrimeFactorizationSupport x p).erase p.1)
          (fun q : ℕ =>
            (q : ℚ_[p.1]) ^ padicValRat q (x : ℚ))
  apply Units.ext
  apply hι
  rw [Units.val_mul, Units.coe_prod]
  change
    ι
        (padicIntUnitOfRat p (rationalPrimeUnit x p : ℚ)
          (rationalPrimeUnit x p).ne_zero
          (padicValRat_rationalPrimeUnit x p) : ℤ_[p.1]) =
      ι
        ((rationalSignPadicUnit x p : ℤ_[p.1]) *
          ∏ q :
              ↥((rationalPrimeFactorizationSupport x p).erase p.1),
            (((padicNatUnit p q.1
                (coprime_of_mem_rationalPrimeFactorizationSupport_erase
                  x p q.2)) ^
              padicValRat q.1 (x : ℚ) : ℤ_[p.1]ˣ) : ℤ_[p.1]))
  rw [map_mul, map_prod]
  rw [hprod]
  simp only [hι_apply, padicIntUnitOfRat_coe,
    rationalSignPadicUnit_coe]
  change
    (algebraMap ℚ ℚ_[p.1]) (rationalPrimeUnit x p : ℚ) =
      (algebraMap ℚ ℚ_[p.1])
          (((x : ℚ).num.sign : ℤ) : ℚ) *
        ∏ q ∈ (rationalPrimeFactorizationSupport x p).erase p.1,
          (q : ℚ_[p.1]) ^ padicValRat q (x : ℚ)
  simpa only [map_mul, map_prod, map_zpow₀,
    map_natCast] using hQ

/-- The rational prime-unit factorization after reduction modulo `p ^ k`. -/
theorem padicIntUnitOfRat_rationalPrimeUnit_toZModPow
    (x : ℚˣ) (p : Nat.Primes) (k : ℕ) :
    Units.map (PadicInt.toZModPow k).toMonoidHom
        (padicIntUnitOfRat p (rationalPrimeUnit x p : ℚ)
          (rationalPrimeUnit x p).ne_zero
          (padicValRat_rationalPrimeUnit x p)) =
      Units.map (PadicInt.toZModPow k).toMonoidHom
          (rationalSignPadicUnit x p) *
        ∏ q :
            ↥((rationalPrimeFactorizationSupport x p).erase p.1),
          (ZMod.unitOfCoprime q.1
              ((coprime_of_mem_rationalPrimeFactorizationSupport_erase
                x p q.2).symm.pow_right k)) ^
            padicValRat q.1 (x : ℚ) := by
  have h :=
    congrArg
      (Units.map (PadicInt.toZModPow k).toMonoidHom)
      (padicIntUnitOfRat_rationalPrimeUnit_factorization x p)
  simpa only [map_mul, map_prod, map_zpow,
    padicNatUnit_toZModPow] using h

/-- Multiplying the reduced rational prime-unit by the inverse powers of all
prime factors away from `p` recovers the reduced sign. -/
theorem padicIntUnitOfRat_rationalPrimeUnit_mul_inverseFactors_toZModPow
    (x : ℚˣ) (p : Nat.Primes) (k : ℕ) :
    Units.map (PadicInt.toZModPow k).toMonoidHom
          (padicIntUnitOfRat p (rationalPrimeUnit x p : ℚ)
            (rationalPrimeUnit x p).ne_zero
            (padicValRat_rationalPrimeUnit x p)) *
        ∏ q :
            ↥((rationalPrimeFactorizationSupport x p).erase p.1),
          (ZMod.unitOfCoprime q.1
              ((coprime_of_mem_rationalPrimeFactorizationSupport_erase
                x p q.2).symm.pow_right k)) ^
            (-padicValRat q.1 (x : ℚ)) =
      Units.map (PadicInt.toZModPow k).toMonoidHom
        (rationalSignPadicUnit x p) := by
  rw [padicIntUnitOfRat_rationalPrimeUnit_toZModPow]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  simp

/-- Prime-valued support form of the reduced rational product formula.
The direct `p`-adic unit factor times all inverse away-from-`p` factors
is the reduced rational sign. -/
theorem
    padicIntUnitOfRat_rationalPrimeUnit_mul_primeSupportInverseFactors_toZModPow
    (x : ℚˣ) (p : Nat.Primes) (k : ℕ) :
    Units.map (PadicInt.toZModPow k).toMonoidHom
          (padicIntUnitOfRat p (rationalPrimeUnit x p : ℚ)
            (rationalPrimeUnit x p).ne_zero
            (padicValRat_rationalPrimeUnit x p)) *
        ∏ q :
            ↥((rationalPrimeFactorizationPrimeSupport x p).erase p),
          (ZMod.unitOfCoprime q.1.1
              ((coprime_of_mem_rationalPrimeFactorizationSupport_erase
                x p
                ((mem_rationalPrimeFactorizationPrimeSupport_erase_iff
                  x p q.1).1 q.2)).symm.pow_right k)) ^
            (-padicValRat q.1.1 (x : ℚ)) =
      Units.map (PadicInt.toZModPow k).toMonoidHom
        (rationalSignPadicUnit x p) := by
  have hprod :
      (∏ q :
          ↥((rationalPrimeFactorizationPrimeSupport x p).erase p),
        (ZMod.unitOfCoprime q.1.1
            ((coprime_of_mem_rationalPrimeFactorizationSupport_erase
              x p
              ((mem_rationalPrimeFactorizationPrimeSupport_erase_iff
                x p q.1).1 q.2)).symm.pow_right k)) ^
          (-padicValRat q.1.1 (x : ℚ))) =
        ∏ q :
            ↥((rationalPrimeFactorizationSupport x p).erase p.1),
          (ZMod.unitOfCoprime q.1
              ((coprime_of_mem_rationalPrimeFactorizationSupport_erase
                x p q.2).symm.pow_right k)) ^
            (-padicValRat q.1 (x : ℚ)) := by
    refine
      Fintype.prod_equiv
        (rationalPrimeFactorizationSupportEraseEquiv x p).symm
        _ _ ?_
    intro q
    rfl
  rw [hprod]
  exact
    padicIntUnitOfRat_rationalPrimeUnit_mul_inverseFactors_toZModPow
      x p k

/-- Multiplication by the reduced sign cancels the sign in the reduced
prime-unit factorization. -/
theorem rationalSignPadicUnit_mul_primeUnit_toZModPow
    (x : ℚˣ) (p : Nat.Primes) (k : ℕ) :
    Units.map (PadicInt.toZModPow k).toMonoidHom
          (rationalSignPadicUnit x p) *
        Units.map (PadicInt.toZModPow k).toMonoidHom
          (padicIntUnitOfRat p (rationalPrimeUnit x p : ℚ)
            (rationalPrimeUnit x p).ne_zero
            (padicValRat_rationalPrimeUnit x p)) =
      ∏ q :
          ↥((rationalPrimeFactorizationSupport x p).erase p.1),
        (ZMod.unitOfCoprime q.1
            ((coprime_of_mem_rationalPrimeFactorizationSupport_erase
              x p q.2).symm.pow_right k)) ^
          padicValRat q.1 (x : ℚ) := by
  rw [padicIntUnitOfRat_rationalPrimeUnit_toZModPow]
  rw [← mul_assoc, ← pow_two,
    rationalSignPadicUnit_toZModPow_sq, one_mul]

/-- Inverse/cancellation form of the reduced prime-unit factorization. -/
theorem padicIntUnitOfRat_rationalPrimeUnit_toZModPow_inv_mul
    (x : ℚˣ) (p : Nat.Primes) (k : ℕ) :
    (Units.map (PadicInt.toZModPow k).toMonoidHom
        (padicIntUnitOfRat p (rationalPrimeUnit x p : ℚ)
          (rationalPrimeUnit x p).ne_zero
          (padicValRat_rationalPrimeUnit x p)))⁻¹ *
      (Units.map (PadicInt.toZModPow k).toMonoidHom
          (rationalSignPadicUnit x p) *
        ∏ q :
            ↥((rationalPrimeFactorizationSupport x p).erase p.1),
          (ZMod.unitOfCoprime q.1
              ((coprime_of_mem_rationalPrimeFactorizationSupport_erase
                x p q.2).symm.pow_right k)) ^
            padicValRat q.1 (x : ℚ)) =
      1 := by
  rw [← padicIntUnitOfRat_rationalPrimeUnit_toZModPow]
  simp

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.RationalPrincipalLocalUnit
section


















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/















set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# The ramified local unit of a rational principal idele

For a nonzero rational number `x` and a rational prime `p`, removing the
`p`-power from `x` produces an actual `p`-adic unit.  This file identifies
that unit simultaneously in the height-one completion used by global
reciprocity, in the standard field `ℚ_[p]`, and in the valuation subring
used by the multiplicative Lubin--Tate construction.
-/

open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open LocalFieldTheory.DiscreteValuationField.Examples.Qp

local instance (p : Nat.Primes) : Fact p.1.Prime :=
  ⟨p.2⟩

/-- The rational `p`-unit has value one for the height-one valuation
corresponding to `p`. -/
theorem rationalPrimeUnit_heightOneValuation_eq_one
    (x : ℚˣ) (p : Nat.Primes) :
    (RayClass.rationalPrime p).valuation ℚ
        (rationalPrimeUnit x p : ℚ) =
      1 := by
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    RayClass.rationalPrime p
  have hequiv :=
    Rat.HeightOneSpectrum.valuation_equiv_padicValuation v
  apply hequiv.eq_one_iff_eq_one.mpr
  have hv :
      Rat.HeightOneSpectrum.primesEquiv v = p := by
    simp only [v, RayClass.rationalPrime, Equiv.apply_symm_apply]
  rw [hv]
  change
    (if (rationalPrimeUnit x p : ℚ) = 0 then 0
      else WithZero.exp
        (-padicValRat p.1 (rationalPrimeUnit x p : ℚ))) =
      1
  rw [ite_eq_right (Units.ne_zero _), padicValRat_rationalPrimeUnit]
  rfl

/-- The rational `p`-unit, expressed as a unit of the valuation subring of
the standard local field `ℚ_[p]`. -/
def rationalPrimeUnitValuationSubringUnit
    (x : ℚˣ) (p : Nat.Primes) :
    (padicLocalField p.1).valuationSubringˣ :=
  Units.map
      (padicIntEquivValuationSubring
        p.1).toMonoidHom
    (padicIntUnitOfRat p
      (rationalPrimeUnit x p : ℚ)
      (Units.ne_zero _)
      (padicValRat_rationalPrimeUnit x p))

/-- Forgetting the integrality proof from the standard valuation-subring
unit recovers the rational `p`-unit in `ℚ_[p]`. -/
@[simp]
theorem rationalPrimeUnitValuationSubringUnit_coe
    (x : ℚˣ) (p : Nat.Primes) :
    ((rationalPrimeUnitValuationSubringUnit x p :
        (padicLocalField p.1).valuationSubring) :
      ℚ_[p.1]) =
        ((rationalPrimeUnit x p : ℚ) : ℚ_[p.1]) := by
  change
    ((padicIntEquivValuationSubring p.1
        (padicIntUnitOfRat p
          (rationalPrimeUnit x p : ℚ)
          (Units.ne_zero _)
          (padicValRat_rationalPrimeUnit x p)) :
        (padicLocalField p.1).valuationSubring) :
      ℚ_[p.1]) =
        ((rationalPrimeUnit x p : ℚ) : ℚ_[p.1])
  rw [
    padicIntEquivValuationSubring_coe,
    padicIntUnitOfRat_coe]

/-- The Lubin--Tate field-unit inclusion of the rational `p`-unit is the
ordinary embedding of that rational unit into `ℚ_[p]`. -/
theorem standardLubinTateUnitFactorFieldUnit_rationalPrimeUnit
    (x : ℚˣ) (p : Nat.Primes) :
    LubinTate.standardLubinTateUnitFactorFieldUnit
        (padicLocalField p.1)
        (rationalPrimeUnitValuationSubringUnit x p) =
      Units.map (algebraMap ℚ ℚ_[p.1]).toMonoidHom
        (rationalPrimeUnit x p) := by
  apply Units.ext
  change
    ((rationalPrimeUnitValuationSubringUnit x p :
        (padicLocalField p.1).valuationSubring) :
      ℚ_[p.1]) =
        algebraMap ℚ ℚ_[p.1] (rationalPrimeUnit x p : ℚ)
  exact rationalPrimeUnitValuationSubringUnit_coe x p

/-- The standard multiplicative Lubin--Tate base uniformizer is exactly the
image of the positive rational prime generator in `ℚ_[p]ˣ`. -/
theorem standardLubinTateBaseUniformizerUnit_eq_rationalPrimeGenerator
    (p : Nat.Primes) :
    LubinTate.standardLubinTateBaseUniformizerUnit
        (LubinTate.padicMultiplicativeLubinTateSeries_isUniformizer
          p.1) =
      Units.map (algebraMap ℚ ℚ_[p.1]).toMonoidHom
        (Units.mk0 (p.1 : ℚ) (by
          exact_mod_cast p.2.ne_zero)) := by
  apply Units.ext
  change
    ((padicIntEquivValuationSubring
        p.1 (p.1 : ℤ_[p.1]) :
      (padicLocalField p.1).valuationSubring) :
        ℚ_[p.1]) =
      algebraMap ℚ ℚ_[p.1] (p.1 : ℚ)
  rw [padicIntEquivValuationSubring_coe]
  simp

/-- Restoring the removed `p`-power recovers the original rational field
unit.  This is the multiplicative factorization used after completion. -/
theorem rationalPrimeUnit_mul_primeGenerator_zpow
    (x : ℚˣ) (p : Nat.Primes) :
    rationalPrimeUnit x p *
        (Units.mk0 (p.1 : ℚ) (by
          exact_mod_cast p.2.ne_zero)) ^
          padicValRat p.1 (x : ℚ) =
      x := by
  rw [rationalPrimeUnit]
  calc
    ((Units.mk0 (p.1 : ℚ) (by
          exact_mod_cast p.2.ne_zero)) ^
        (-padicValRat p.1 (x : ℚ)) * x) *
          (Units.mk0 (p.1 : ℚ) (by
            exact_mod_cast p.2.ne_zero)) ^
            padicValRat p.1 (x : ℚ) =
        x * ((Units.mk0 (p.1 : ℚ) (by
              exact_mod_cast p.2.ne_zero)) ^
            (-padicValRat p.1 (x : ℚ)) *
          (Units.mk0 (p.1 : ℚ) (by
              exact_mod_cast p.2.ne_zero)) ^
            padicValRat p.1 (x : ℚ)) := by
      ac_rfl
    _ = x := by
      rw [← zpow_add]
      simp

/-- In `ℚ_[p]ˣ`, a rational field unit is its actual integral
`rationalPrimeUnit` factor times the corresponding power of the standard
multiplicative Lubin--Tate uniformizer. -/
theorem rationalPadicFieldUnit_eq_unitFactor_mul_baseUniformizer_zpow
    (x : ℚˣ) (p : Nat.Primes) :
    Units.map (algebraMap ℚ ℚ_[p.1]).toMonoidHom x =
      LubinTate.standardLubinTateUnitFactorFieldUnit
          (padicLocalField p.1)
          (rationalPrimeUnitValuationSubringUnit x p) *
        LubinTate.standardLubinTateBaseUniformizerUnit
            (LubinTate.padicMultiplicativeLubinTateSeries_isUniformizer
              p.1) ^
          padicValRat p.1 (x : ℚ) := by
  rw [
    standardLubinTateUnitFactorFieldUnit_rationalPrimeUnit,
    standardLubinTateBaseUniformizerUnit_eq_rationalPrimeGenerator,
    ← map_zpow,
    ← map_mul,
    rationalPrimeUnit_mul_primeGenerator_zpow]

/-- The exponent selected by the complete-DVF uniformizer decomposition of a
rational element is its ordinary `p`-adic valuation. -/
theorem rationalPadicFieldUnit_uniformizerValueExponent
    (x : ℚˣ) (p : Nat.Primes) :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent
        (padicLocalField p.1).toCompleteDVF)
        (LubinTate.padicMultiplicativeLubinTateSeries_isUniformizer
          p.1)
        (Units.map (algebraMap ℚ ℚ_[p.1]).toMonoidHom x) =
      padicValRat p.1 (x : ℚ) := by
  let F := padicLocalField p.1
  let hπ :=
    LubinTate.padicMultiplicativeLubinTateSeries_isUniformizer
      p.1
  let X : ℚ_[p.1]ˣ :=
    Units.map (algebraMap ℚ ℚ_[p.1]).toMonoidHom x
  let u : F.valuationSubringˣ :=
    rationalPrimeUnitValuationSubringUnit x p
  let ϖ : ℚ_[p.1]ˣ :=
    LubinTate.standardLubinTateBaseUniformizerUnit hπ
  let V :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer
      F.toCompleteDVF) hπ
  have hfactor :
      X =
        LubinTate.standardLubinTateUnitFactorFieldUnit F u *
          ϖ ^ padicValRat p.1 (x : ℚ) := by
    simpa only [F, hπ, X, u, ϖ] using
      rationalPadicFieldUnit_eq_unitFactor_mul_baseUniformizer_zpow
        x p
  have huMem :
      LubinTate.standardLubinTateUnitFactorFieldUnit F u ∈
        F.valuation.valuationSubring.unitGroup := by
    simpa only [
      LubinTate.standardLubinTateUnitFactorFieldUnit] using
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.valuationSubringUnitsToFieldUnits_mem_unitGroup
        F.toCompleteDVF u)
  have hzero :
      V.zeroSubgroup =
        F.valuation.valuationSubring.unitGroup := by
    simpa only [V] using
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer_zeroSubgroup_eq_unitGroup
        F.toCompleteDVF hπ)
  have huZero :
      V.val
          (LubinTate.standardLubinTateUnitFactorFieldUnit F u) =
        0 := by
    apply (V.mem_zeroSubgroup_iff _).1
    rw [hzero]
    exact huMem
  have hϖeq :
      ϖ =
        Units.mk0
          ((padicIntEquivValuationSubring
              p.1 (p.1 : ℤ_[p.1]) :
            (padicLocalField p.1).valuationSubring) :
            ℚ_[p.1])
          hπ.ne_zero := by
    apply Units.ext
    change
      (ϖ : ℚ_[p.1]) =
        ((padicIntEquivValuationSubring
            p.1 (p.1 : ℤ_[p.1]) :
          (padicLocalField p.1).valuationSubring) :
          ℚ_[p.1])
    simpa only [ϖ] using
      LubinTate.standardLubinTateBaseUniformizerUnit_coe hπ
  have hϖ : V.IsUniformizer ϖ := by
    rw [hϖeq]
    simpa only [V] using
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.multiplicativeIntegerValuationOfUniformizer_isUniformizer
        F.toCompleteDVF hπ)
  change V.val X = padicValRat p.1 (x : ℚ)
  rw [
    hfactor,
    V.val_mul,
    V.val_uniformizer_zpow hϖ,
    huZero,
    zero_add]

/-- The actual unit part chosen by the standard multiplicative Lubin--Tate
uniformizer decomposition of a rational `p`-adic field unit is precisely
`rationalPrimeUnitValuationSubringUnit`. -/
theorem rationalPadicFieldUnit_uniformizerUnitPart
    (x : ℚˣ) (p : Nat.Primes) :
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitUniformizerUnitPart
        (padicLocalField p.1).toCompleteDVF
        (LubinTate.padicMultiplicativeLubinTateSeries_isUniformizer
          p.1)
        (Units.map (algebraMap ℚ ℚ_[p.1]).toMonoidHom x) =
      rationalPrimeUnitValuationSubringUnit x p := by
  let F := padicLocalField p.1
  let hπ :=
    LubinTate.padicMultiplicativeLubinTateSeries_isUniformizer
      p.1
  let X : ℚ_[p.1]ˣ :=
    Units.map (algebraMap ℚ ℚ_[p.1]).toMonoidHom x
  let u : F.valuationSubringˣ :=
    rationalPrimeUnitValuationSubringUnit x p
  let ϖ : ℚ_[p.1]ˣ :=
    LubinTate.standardLubinTateBaseUniformizerUnit hπ
  apply
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom_injective
  refine
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom_fieldUnitUniformizerUnitPart
      F.toCompleteDVF hπ X).trans ?_
  change
    X * ϖ ^
        (-((LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent
          F.toCompleteDVF) hπ X)) =
      LubinTate.standardLubinTateUnitFactorFieldUnit F u
  rw [
    show
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.uniformizerValueExponent
          F.toCompleteDVF) hπ X =
        padicValRat p.1 (x : ℚ) by
        simpa only [F, hπ, X] using
          rationalPadicFieldUnit_uniformizerValueExponent x p,
    show
      X =
        LubinTate.standardLubinTateUnitFactorFieldUnit F u *
          ϖ ^ padicValRat p.1 (x : ℚ) by
        simpa only [F, hπ, X, u, ϖ] using
          rationalPadicFieldUnit_eq_unitFactor_mul_baseUniformizer_zpow
            x p]
  rw [mul_assoc, ← zpow_add]
  simp

/-- Under the canonical equivalence between `ℚ_[p]` and the height-one
completion at `p`, the principal finite component of the rational `p`-unit
is its ordinary image in `ℚ_[p]`. -/
theorem padicCompletionEquiv_principalFiniteComponent_rationalPrimeUnit
    (x : ℚˣ) (p : Nat.Primes) :
    Units.map
        (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.toMonoidHom
        (IdeleGroup.finiteComponent
          (RayClass.rationalPrime p)
          (IdeleGroup.principalIdele ℚ
            (rationalPrimeUnit x p))) =
      Units.map (algebraMap ℚ ℚ_[p.1]).toMonoidHom
        (rationalPrimeUnit x p) := by
  apply Units.ext
  change
    (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm
        (((IdeleGroup.finiteComponent
          (RayClass.rationalPrime p)
          (IdeleGroup.principalIdele ℚ
            (rationalPrimeUnit x p)) :
              ((RayClass.rationalPrime p).adicCompletion ℚ)ˣ) :
            (RayClass.rationalPrime p).adicCompletion ℚ)) =
      algebraMap ℚ ℚ_[p.1] (rationalPrimeUnit x p : ℚ)
  rw [IdeleGroup.finiteComponent_principalIdele]
  exact
    (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.commutes
      (rationalPrimeUnit x p : ℚ)

/-- Transporting an arbitrary rational principal finite component through
the canonical `p`-adic completion equivalence gives its ordinary image in
`ℚ_[p]ˣ`. -/
theorem padicCompletionEquiv_principalFiniteComponent
    (x : ℚˣ) (p : Nat.Primes) :
    Units.map
        (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.toMonoidHom
        (IdeleGroup.finiteComponent
          (RayClass.rationalPrime p)
          (IdeleGroup.principalIdele ℚ x)) =
      Units.map (algebraMap ℚ ℚ_[p.1]).toMonoidHom x := by
  apply Units.ext
  change
    (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm
        (((IdeleGroup.finiteComponent
          (RayClass.rationalPrime p)
          (IdeleGroup.principalIdele ℚ x) :
              ((RayClass.rationalPrime p).adicCompletion ℚ)ˣ) :
            (RayClass.rationalPrime p).adicCompletion ℚ)) =
      algebraMap ℚ ℚ_[p.1] (x : ℚ)
  rw [IdeleGroup.finiteComponent_principalIdele]
  exact
    (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.commutes
      (x : ℚ)

/-- The transported rational principal finite component has the explicit
standard Lubin--Tate uniformizer/unit factorization. -/
theorem padicCompletionEquiv_principalFiniteComponent_factorization
    (x : ℚˣ) (p : Nat.Primes) :
    Units.map
        (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.toMonoidHom
        (IdeleGroup.finiteComponent
          (RayClass.rationalPrime p)
          (IdeleGroup.principalIdele ℚ x)) =
      LubinTate.standardLubinTateUnitFactorFieldUnit
          (padicLocalField p.1)
          (rationalPrimeUnitValuationSubringUnit x p) *
        LubinTate.standardLubinTateBaseUniformizerUnit
            (LubinTate.padicMultiplicativeLubinTateSeries_isUniformizer
              p.1) ^
          padicValRat p.1 (x : ℚ) := by
  rw [
    padicCompletionEquiv_principalFiniteComponent,
    rationalPadicFieldUnit_eq_unitFactor_mul_baseUniformizer_zpow]

/-- Applying the actual complete-DVF unit-part operation to a transported
rational principal finite component returns the integral
`rationalPrimeUnit` factor. -/
theorem
    padicCompletionEquiv_principalFiniteComponent_uniformizerUnitPart
    (x : ℚˣ) (p : Nat.Primes) :
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitUniformizerUnitPart
        (padicLocalField p.1).toCompleteDVF
        (LubinTate.padicMultiplicativeLubinTateSeries_isUniformizer
          p.1)
        (Units.map
          (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.toMonoidHom
          (IdeleGroup.finiteComponent
            (RayClass.rationalPrime p)
            (IdeleGroup.principalIdele ℚ x))) =
      rationalPrimeUnitValuationSubringUnit x p := by
  rw [padicCompletionEquiv_principalFiniteComponent]
  exact rationalPadicFieldUnit_uniformizerUnitPart x p

/-- The rational prime generator at its own finite place transports to the
actual standard multiplicative Lubin--Tate base uniformizer. -/
theorem
    padicCompletionEquiv_principalFiniteComponent_rationalPrimeGenerator
    (p : Nat.Primes) :
    Units.map
        (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.toMonoidHom
        (IdeleGroup.finiteComponent
          (RayClass.rationalPrime p)
          (IdeleGroup.principalIdele ℚ
            (Units.mk0 (p.1 : ℚ) (by
              exact_mod_cast p.2.ne_zero)))) =
      LubinTate.standardLubinTateBaseUniformizerUnit
        (LubinTate.padicMultiplicativeLubinTateSeries_isUniformizer
          p.1) := by
  rw [
    padicCompletionEquiv_principalFiniteComponent,
    standardLubinTateBaseUniformizerUnit_eq_rationalPrimeGenerator]

/-- The principal finite component of the rational `p`-unit is transported
to the exact field unit used by the multiplicative Lubin--Tate Artin map. -/
theorem
    padicCompletionEquiv_principalFiniteComponent_eq_lubinTateUnitFactor
    (x : ℚˣ) (p : Nat.Primes) :
    Units.map
        (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.toMonoidHom
        (IdeleGroup.finiteComponent
          (RayClass.rationalPrime p)
          (IdeleGroup.principalIdele ℚ
            (rationalPrimeUnit x p))) =
      LubinTate.standardLubinTateUnitFactorFieldUnit
        (padicLocalField p.1)
        (rationalPrimeUnitValuationSubringUnit x p) := by
  rw [
    padicCompletionEquiv_principalFiniteComponent_rationalPrimeUnit,
    standardLubinTateUnitFactorFieldUnit_rationalPrimeUnit]

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.CyclotomicIdeleValue
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# The normalized cyclotomic idele value

For a number field `K`, the actual cyclotomic `ZHat`-extension is the
compositum of the embedded copy of `K` with the rational cyclotomic
`ZHat`-extension.  Its normalization factor is the actual intersection degree

`f_K = [K ∩ ℚ̃ : ℚ]`,

constructed in `CyclotomicZHatBaseChange`.

This file first constructs the idele-level map

`(1 / f_K) v_ℚ ∘ N_{K/ℚ} : I_K → ZHat`.

The factor `f_K` is removed only after proving that the unnormalized
value lies in the actual subgroup `f_K ZHat`.  This file stops at that
idele-level construction.  Descent from `I_K` to `C_K`, together with
the resulting integer-value and norm-range identities, requires the
genuine cyclotomic principal-idele formula and is the next
source-producing frontier; no quotient projection or abstract valuation
hypothesis is substituted for it here.
-/

noncomputable section

open scoped Topology

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation

/-- The rational infinite Artin homomorphism in the canonical
`Multiplicative ZHat` coordinate supplied by the cyclotomic Galois equivalence. -/
noncomputable def rationalCyclotomicZHatIdeleValue :
    IdeleGroup ℚ →ₜ* Multiplicative ZHat :=
  (ContinuousMonoidHom.toContinuousMonoidHom
    rationalCyclotomicZHatFieldGalEquivZHat).comp
      rationalCyclotomicZHatGlobalArtin

/-- Evaluating the rational cyclotomic idele value applies the fixed
Galois-to-`ZHat` equivalence to the rational global Artin image. -/
@[simp]
theorem rationalCyclotomicZHatIdeleValue_apply
    (a : IdeleGroup ℚ) :
    rationalCyclotomicZHatIdeleValue a =
      rationalCyclotomicZHatFieldGalEquivZHat
        (rationalCyclotomicZHatGlobalArtin a) :=
  rfl

/-- The rational cyclotomic value has dense image in `ZHat`. -/
theorem rationalCyclotomicZHatIdeleValue_denseRange :
    DenseRange rationalCyclotomicZHatIdeleValue := by
  change
    DenseRange
      (fun a =>
        rationalCyclotomicZHatFieldGalEquivZHat
          (rationalCyclotomicZHatGlobalArtin a))
  exact
    rationalCyclotomicZHatFieldGalEquivZHat.surjective.denseRange.comp
      rationalCyclotomicZHatGlobalArtin_denseRange
      rationalCyclotomicZHatFieldGalEquivZHat.continuous

/-- The norm-one rational ideles already have dense image in the actual
cyclotomic `ZHat` coordinate.  This is the compact source used for
surjectivity after descent to the idele class group. -/
theorem rationalCyclotomicZHatIdeleValue_normOne_denseRange :
    DenseRange
      (fun b : IdeleGroup.normOneSubgroup (K := ℚ) =>
        rationalCyclotomicZHatIdeleValue b) := by
  change
    DenseRange
      (fun b : IdeleGroup.normOneSubgroup (K := ℚ) =>
        rationalCyclotomicZHatFieldGalEquivZHat
          (rationalCyclotomicZHatGlobalArtin b))
  exact
    rationalCyclotomicZHatFieldGalEquivZHat.surjective.denseRange.comp
      rationalCyclotomicZHatGlobalArtin_normOne_denseRange
      rationalCyclotomicZHatFieldGalEquivZHat.continuous

variable (K : Type) [Field K] [NumberField K]

local instance
    (E : FiniteGaloisIntermediateField
      ℚ rationalCyclotomicZHatField) :
    IsAbelianGalois ℚ E :=
  IsAbelianGalois.of_algHom E.toIntermediateField.val

/-- On the actual cyclotomic compositum over `K`, the chosen
local-factor product restricts to the rational cyclotomic Artin symbol
of the ordinary idele norm. -/
@[simp]
theorem
    numberFieldCyclotomicZHatCompositumRestriction_infiniteGlobalArtinMonoidHom
    (a : IdeleGroup K) :
    numberFieldCyclotomicZHatCompositumRestriction K
        (infiniteGlobalArtinMonoidHom K
          (numberFieldCyclotomicZHatCompositum K) a) =
      rationalCyclotomicZHatGlobalArtin
        (IdeleGroup.norm ℚ K a) := by
  apply
    (InfiniteGalois.continuousMulEquivToLimit
      ℚ rationalCyclotomicZHatField).injective
  apply Subtype.ext
  funext Eop
  let E := Eop.unop
  let : NumberField E :=
    NumberField.of_module_finite ℚ E
  let P :=
    numberFieldCyclotomicZHatFiniteGaloisLayerInCompositum K E
  let : NumberField P :=
    numberFieldCyclotomicZHatFiniteLayerInCompositum_numberField K E
  let : Algebra E P :=
    rationalCyclotomicZHatFiniteLayerInCompositum_algebra K E
  let : SMul E P :=
    rationalCyclotomicZHatFiniteLayerInCompositum_smul K E
  let : Module E P := Algebra.toModule
  let : IsScalarTower ℚ E P :=
    rationalCyclotomicZHatFiniteLayerInCompositum_scalarTower K E
  let : IsAbelianGalois K P :=
    numberFieldCyclotomicZHatFiniteLayerInCompositum_isAbelianGalois K E
  have hcomm :
      (IntermediateField.restrictRestrictAlgEquivMapHom
          ℚ E K P).comp
          (globalArtinMonoidHom
            (K := K) (L := P)) =
        (globalArtinMonoidHom
          (K := ℚ) (L := E)).comp
            (IdeleGroup.norm ℚ K) := by
    have hr :
        IntermediateField.restrictRestrictAlgEquivMapHom
            ℚ E K P =
          (AlgEquiv.restrictNormalHom E).comp
            (AlgEquiv.restrictScalarsHom ℚ) := by
      ext σ x
      exact rfl
    rw [hr]
    exact
      globalArtinMonoidHom_norm_restriction
        (K := ℚ) (L := E)
        (K' := K)
        (L' := P)
  have hPProjection :
      AlgEquiv.restrictNormalHom P
          (infiniteGlobalArtinMonoidHom K
            (numberFieldCyclotomicZHatCompositum K) a) =
        globalArtinMonoidHom (K := K) (L := P) a :=
    restrictNormalHom_infiniteGlobalArtinMonoidHom
      K (numberFieldCyclotomicZHatCompositum K) a P
  have hQProjection :
      AlgEquiv.restrictNormalHom E
          (rationalCyclotomicZHatGlobalArtin
            (IdeleGroup.norm ℚ K a)) =
        globalArtinMonoidHom
          (K := ℚ) (L := E) (IdeleGroup.norm ℚ K a) :=
    restrictNormalHom_rationalCyclotomicZHatGlobalArtin
      (IdeleGroup.norm ℚ K a) E
  change
    AlgEquiv.restrictNormalHom E
        (numberFieldCyclotomicZHatCompositumRestriction K
          (infiniteGlobalArtinMonoidHom K
            (numberFieldCyclotomicZHatCompositum K) a)) =
      AlgEquiv.restrictNormalHom E
        (rationalCyclotomicZHatGlobalArtin
          (IdeleGroup.norm ℚ K a))
  calc
    AlgEquiv.restrictNormalHom E
          (numberFieldCyclotomicZHatCompositumRestriction K
            (infiniteGlobalArtinMonoidHom K
              (numberFieldCyclotomicZHatCompositum K) a)) =
        IntermediateField.restrictRestrictAlgEquivMapHom ℚ E K
          P
          (AlgEquiv.restrictNormalHom
            P
            (infiniteGlobalArtinMonoidHom K
              (numberFieldCyclotomicZHatCompositum K) a)) :=
      restrictNormalHom_numberFieldCyclotomicZHatCompositumRestriction
        K E
          (infiniteGlobalArtinMonoidHom K
            (numberFieldCyclotomicZHatCompositum K) a)
    _ = IntermediateField.restrictRestrictAlgEquivMapHom ℚ E K
          P
          (globalArtinMonoidHom
            (K := K) (L := P) a) :=
      congrArg
        (IntermediateField.restrictRestrictAlgEquivMapHom ℚ E K P)
        hPProjection
    _ = globalArtinMonoidHom
          (K := ℚ) (L := E) (IdeleGroup.norm ℚ K a) :=
      DFunLike.congr_fun hcomm a
    _ = AlgEquiv.restrictNormalHom E
          (rationalCyclotomicZHatGlobalArtin
            (IdeleGroup.norm ℚ K a)) := by
      exact hQProjection.symm

/-- The rational normalization factor is one:
`[ℚ ∩ ℚ̃ : ℚ] = 1`. -/
@[simp]
theorem cyclotomicZHatIntersectionDegree_rat :
    cyclotomicZHatIntersectionDegree ℚ = 1 :=
  Nat.dvd_one.mp (by
    simpa using
      (cyclotomicZHatIntersectionDegree_dvd_finrank ℚ))

/-- The unnormalized composite
`v_ℚ ∘ N_{K/ℚ}`, in additive notation. -/
noncomputable def cyclotomicZHatNormComposite :
    Additive (IdeleGroup K) →+ ZHat :=
  MonoidHom.toAdditive
    (rationalCyclotomicZHatIdeleValue.toMonoidHom.comp
      (IdeleGroup.norm ℚ K))

/-- The additive norm composite evaluates by taking the ordinary idele
norm and then the rational cyclotomic idele value. -/
@[simp]
theorem cyclotomicZHatNormComposite_apply
    (a : IdeleGroup K) :
    cyclotomicZHatNormComposite K (Additive.ofMul a) =
      Multiplicative.toAdd
        (rationalCyclotomicZHatIdeleValue
          (IdeleGroup.norm ℚ K a)) :=
  rfl

/-- On the canonical inclusion of a rational idele into `I_K`, the
unnormalized value is multiplication by the absolute degree `[K : ℚ]`.
This is the determinant-norm formula for scalar extension, expressed in
the rational cyclotomic `ZHat` coordinate. -/
theorem cyclotomicZHatNormComposite_baseIdeleInclusion
    (a : IdeleGroup ℚ) :
    cyclotomicZHatNormComposite K
        (Additive.ofMul
          (relativeIdeleBaseChangeMulEquiv
            (K := ℚ) (L := K)
            (RelativeIdeleGroup.inclusion ℚ K a))) =
      Module.finrank ℚ K •
        Multiplicative.toAdd
          (rationalCyclotomicZHatIdeleValue a) := by
  change
    Multiplicative.toAdd
        (rationalCyclotomicZHatIdeleValue
          (IdeleGroup.norm ℚ K
            (relativeIdeleBaseChangeMulEquiv
              (K := ℚ) (L := K)
              (RelativeIdeleGroup.inclusion ℚ K a)))) =
      Module.finrank ℚ K •
        Multiplicative.toAdd
          (rationalCyclotomicZHatIdeleValue a)
  rw [IdeleGroup.norm_relativeIdeleBaseChangeMulEquiv,
    RelativeIdeleGroup.norm_inclusion, map_pow,
    toAdd_pow]

/-- The image of the unnormalized value contains the absolute-degree
multiple of the rational cyclotomic value group. -/
theorem
    nsmulImage_rationalCyclotomicZHatIdeleValue_range_le_normComposite_range :
    nsmulImage
        ((AddEquiv.additiveMultiplicative ZHat).toAddMonoidHom.comp
          (MonoidHom.toAdditive
            rationalCyclotomicZHatIdeleValue.toMonoidHom)).range
        (Module.finrank ℚ K) ≤
      (cyclotomicZHatNormComposite K).range := by
  intro z hz
  rw [mem_nsmulImage_iff] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨a, rfl⟩ := hx
  refine
    ⟨Additive.ofMul
        (relativeIdeleBaseChangeMulEquiv
          (K := ℚ) (L := K)
          (RelativeIdeleGroup.inclusion ℚ K
            (Additive.toMul a))),
      ?_⟩
  exact
    cyclotomicZHatNormComposite_baseIdeleInclusion
      K (Additive.toMul a)

/-- At every finite cyclotomic layer, the Artin image of norms from
`K` is exactly the image of restriction from the actual finite
compositum over `K`. -/
theorem finiteCyclotomicLayer_normArtin_range
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    letI : NumberField E :=
      NumberField.of_module_finite ℚ E
    let C :=
      numberFieldCyclotomicZHatFiniteCompositum K E
    ((globalArtinMonoidHom
        (K := ℚ) (L := E)).comp
          (IdeleGroup.norm ℚ K)).range =
      (IntermediateField.restrictRestrictAlgEquivMapHom
        ℚ E K C).range := by
  let : NumberField E :=
    NumberField.of_module_finite ℚ E
  let C :=
    numberFieldCyclotomicZHatFiniteCompositum K E
  let r :
      (C ≃ₐ[K] C) →* (E ≃ₐ[ℚ] E) :=
    IntermediateField.restrictRestrictAlgEquivMapHom
      ℚ E K C
  have hcomm :
      r.comp
          (globalArtinMonoidHom
            (K := K) (L := C)) =
        (globalArtinMonoidHom
          (K := ℚ) (L := E)).comp
            (IdeleGroup.norm ℚ K) :=
    by
      have hr :
          r =
            (AlgEquiv.restrictNormalHom E).comp
              (AlgEquiv.restrictScalarsHom ℚ) := by
        ext σ x
        exact rfl
      rw [hr]
      exact
        globalArtinMonoidHom_norm_restriction
          (K := ℚ) (L := E) (K' := K) (L' := C)
  apply le_antisymm
  · rintro σ ⟨a, rfl⟩
    refine
      ⟨globalArtinMonoidHom
          (K := K) (L := C) a,
        ?_⟩
    exact DFunLike.congr_fun hcomm a
  · rintro σ ⟨τ, rfl⟩
    obtain ⟨a, ha⟩ :=
      globalArtinMonoidHom_surjective
        (K := K) (L := C) τ
    refine ⟨a, ?_⟩
    have h := DFunLike.congr_fun hcomm a
    change
      r (globalArtinMonoidHom (K := K) (L := C) a) =
        globalArtinMonoidHom
          (K := ℚ) (L := E) (IdeleGroup.norm ℚ K a) at h
    calc
      globalArtinMonoidHom
            (K := ℚ) (L := E) (IdeleGroup.norm ℚ K a) =
          r (globalArtinMonoidHom (K := K) (L := C) a) := h.symm
      _ = r τ := congrArg r ha

/-- Finite-layer form of the norm-image calculation: the Artin image
of the norms from `K` is precisely the subgroup fixing the actual
intersection `K ∩ E`. -/
theorem finiteCyclotomicLayer_normArtin_range_eq_fixingSubgroup
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    letI : NumberField E :=
      NumberField.of_module_finite ℚ E
    ((globalArtinMonoidHom
        (K := ℚ) (L := E)).comp
          (IdeleGroup.norm ℚ K)).range =
      (numberFieldCyclotomicZHatFiniteIntersection K E).fixingSubgroup := by
  let : NumberField E :=
    NumberField.of_module_finite ℚ E
  rw [finiteCyclotomicLayer_normArtin_range K E]
  exact
    numberFieldCyclotomicZHatFiniteCompositum_restriction_range
      K E

/-- The ordinary norm `N_{K/ℚ}` factors through the determinant norm
from the actual intersection `K ∩ ℚ̃`.  This is determinant-norm
transitivity in the fixed-bottom-field tower presentation. -/
theorem
    ideleNorm_mem_cyclotomicZHatIntersection_relativeIdeleNorm_range
    (a : IdeleGroup K) :
    let hle :
        numberFieldCyclotomicZHatIntersection K ≤
          rationalCyclotomicZHatField :=
      inf_le_right
    let E :=
      (numberFieldCyclotomicZHatIntersection K).restrict hle
    letI : FiniteDimensional ℚ E :=
      (IntermediateField.restrictAlgEquiv hle).toLinearEquiv.finiteDimensional
    letI : NumberField E :=
      NumberField.of_module_finite ℚ E
    IdeleGroup.norm ℚ K a ∈
      (RelativeIdeleGroup.norm ℚ E).range := by
  let hle :
      numberFieldCyclotomicZHatIntersection K ≤
        rationalCyclotomicZHatField :=
    inf_le_right
  let E :=
    (numberFieldCyclotomicZHatIntersection K).restrict hle
  let : FiniteDimensional ℚ E :=
    (IntermediateField.restrictAlgEquiv hle).toLinearEquiv.finiteDimensional
  let : NumberField E :=
    NumberField.of_module_finite ℚ E
  let eEK : E →ₐ[ℚ] K :=
    (numberFieldCyclotomicZHatIntersectionEmbedding K).comp
      (IntermediateField.restrictAlgEquiv hle).symm.toAlgHom
  let : Algebra E K :=
    eEK.toRingHom.toAlgebra
  let : IsScalarTower ℚ E K :=
    IsScalarTower.of_algebraMap_eq'
      eEK.comp_algebraMap.symm
  let : FiniteDimensional E K :=
    FiniteDimensional.right ℚ E K
  let b : RelativeIdeleGroup ℚ K :=
    (relativeIdeleBaseChangeMulEquiv
      (K := ℚ) (L := K)).symm a
  let t : TowerRelativeIdeleGroup ℚ E K :=
    (towerRelativeIdeleEquiv ℚ E K).symm b
  refine
    ⟨TowerRelativeIdeleGroup.norm ℚ E K t,
      ?_⟩
  calc
    RelativeIdeleGroup.norm ℚ E
          (TowerRelativeIdeleGroup.norm
            ℚ E K t) =
        RelativeIdeleGroup.norm ℚ K
          (towerRelativeIdeleEquiv
            ℚ E K t) :=
      TowerRelativeIdeleGroup.norm_transitive_flatten ℚ E K t
    _ = RelativeIdeleGroup.norm ℚ K b := by
      rw [show
        towerRelativeIdeleEquiv ℚ E K t = b by
          simp [t]]
    _ = IdeleGroup.norm ℚ K
          (relativeIdeleBaseChangeMulEquiv
            (K := ℚ) (L := K) b) :=
      (IdeleGroup.norm_relativeIdeleBaseChangeMulEquiv
        ℚ K b).symm
    _ = IdeleGroup.norm ℚ K a := by
      rw [show
        relativeIdeleBaseChangeMulEquiv
            (K := ℚ) (L := K) b = a by
          simp [b]]

/-- The infinite rational Artin symbol of `N_{K/ℚ}(a)` fixes the actual
intersection `K ∩ ℚ̃`. -/
theorem
    rationalCyclotomicZHatGlobalArtin_norm_mem_intersection_fixingSubgroup
    (a : IdeleGroup K) :
    rationalCyclotomicZHatGlobalArtin
          (IdeleGroup.norm ℚ K a) ∈
      ((numberFieldCyclotomicZHatIntersection K).restrict
        (show
          numberFieldCyclotomicZHatIntersection K ≤
            rationalCyclotomicZHatField from
          inf_le_right)).fixingSubgroup := by
  let hle :
      numberFieldCyclotomicZHatIntersection K ≤
        rationalCyclotomicZHatField :=
    inf_le_right
  let E₀ :=
    (numberFieldCyclotomicZHatIntersection K).restrict hle
  let : FiniteDimensional ℚ E₀ :=
    (IntermediateField.restrictAlgEquiv hle).toLinearEquiv.finiteDimensional
  let : NumberField E₀ :=
    NumberField.of_module_finite ℚ E₀
  let : IsAbelianGalois ℚ rationalCyclotomicZHatField :=
    rationalCyclotomicZHatField_isAbelianGalois
  let inclusion : E₀ →ₐ[ℚ] rationalCyclotomicZHatField :=
    E₀.val.toRingHom.toRatAlgHom
  let E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField :=
    { toIntermediateField := E₀
      finiteDimensional := inferInstance
      isGalois :=
        (IsAbelianGalois.of_algHom (K := ℚ) (L := E₀)
          (M := rationalCyclotomicZHatField) inclusion).toIsGalois }
  let : NumberField E :=
    NumberField.of_module_finite ℚ E
  have hnorm :
      IdeleGroup.norm ℚ K a ∈
        (RelativeIdeleGroup.norm ℚ E).range := by
    change
      IdeleGroup.norm ℚ K a ∈
        (RelativeIdeleGroup.norm ℚ E₀).range
    simpa only [E₀, hle] using
      ideleNorm_mem_cyclotomicZHatIntersection_relativeIdeleNorm_range
        K a
  obtain ⟨z, hz⟩ := hnorm
  let : IsAbelianGalois ℚ E :=
    IsAbelianGalois.of_algHom (K := ℚ) (L := E)
      (M := rationalCyclotomicZHatField)
      (show E →ₐ[ℚ] rationalCyclotomicZHatField from
        E.toIntermediateField.val.toRingHom.toRatAlgHom)
  have hfinite :
      globalArtinMonoidHom
          (K := ℚ) (L := E)
          (IdeleGroup.norm ℚ K a) =
        1 := by
    rw [← hz]
    exact
      globalArtinMonoidHom_relativeIdeleNorm_eq_one
        (K := ℚ) (L := E) z
  change
    rationalCyclotomicZHatGlobalArtin
          (IdeleGroup.norm ℚ K a) ∈
      E.fixingSubgroup
  rw [
    FiniteGaloisIntermediateField.mem_fixingSubgroup_iff]
  calc
    AlgEquiv.restrictNormalHom E
          (rationalCyclotomicZHatGlobalArtin
            (IdeleGroup.norm ℚ K a)) =
        globalArtinMonoidHom
          (K := ℚ) (L := E) (IdeleGroup.norm ℚ K a) :=
      restrictNormalHom_rationalCyclotomicZHatGlobalArtin
        (IdeleGroup.norm ℚ K a) E
    _ = 1 := hfinite

/-- The rational Artin symbols of norms from `K` are dense in the
subgroup fixing the actual intersection `K ∩ ℚ̃`.  At each finite
cyclotomic layer this is the exact restriction-image calculation above;
the Krull neighborhood basis then gives density in the inverse limit. -/
theorem
    rationalCyclotomicZHatGlobalArtin_norm_denseRange_in_intersection_fixingSubgroup :
    let hle :
        numberFieldCyclotomicZHatIntersection K ≤
          rationalCyclotomicZHatField :=
      inf_le_right
    let F :=
      (numberFieldCyclotomicZHatIntersection K).restrict hle
    DenseRange
      (fun a : IdeleGroup K =>
        (⟨rationalCyclotomicZHatGlobalArtin
              (IdeleGroup.norm ℚ K a),
            rationalCyclotomicZHatGlobalArtin_norm_mem_intersection_fixingSubgroup
              K a⟩ :
          F.fixingSubgroup)) := by
  let hle :
      numberFieldCyclotomicZHatIntersection K ≤
        rationalCyclotomicZHatField :=
    inf_le_right
  let F :=
    (numberFieldCyclotomicZHatIntersection K).restrict hle
  change
    DenseRange
      (fun a : IdeleGroup K =>
        (⟨rationalCyclotomicZHatGlobalArtin
              (IdeleGroup.norm ℚ K a),
            rationalCyclotomicZHatGlobalArtin_norm_mem_intersection_fixingSubgroup
              K a⟩ :
          F.fixingSubgroup))
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨σ, hσU⟩
  rw [isOpen_induced_iff] at hU
  obtain ⟨U₀, hU₀open, hUeq⟩ := hU
  have hσU₀ :
      σ.1 ∈ U₀ := by
    have hσpre :
        σ ∈
          Subtype.val ⁻¹' U₀ := by
      exact hUeq.symm ▸ hσU
    exact hσpre
  let V :
      Set
        (rationalCyclotomicZHatField ≃ₐ[ℚ]
          rationalCyclotomicZHatField) :=
    (Homeomorph.mulLeft
      σ.1) ⁻¹' U₀
  have hVopen : IsOpen V :=
    hU₀open.preimage
      (Homeomorph.mulLeft
        σ.1).continuous
  have hVone : ((1 : F.fixingSubgroup).1) ∈ V := by
    change
      σ.1 * (1 : F.fixingSubgroup).1 ∈ U₀
    rw [show
      σ.1 * (1 : F.fixingSubgroup).1 = σ.1 by
        exact congrArg Subtype.val (mul_one σ)]
    exact hσU₀
  have hVnhds :
      V ∈ 𝓝 ((1 : F.fixingSubgroup).1) :=
    hVopen.mem_nhds hVone
  have hkrull :=
    InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois
      (k := ℚ) (K := rationalCyclotomicZHatField) V
  obtain ⟨E, hEV⟩ :=
    hkrull.mp hVnhds
  let hENumberField : NumberField E :=
    NumberField.of_module_finite ℚ E
  let : NumberField E := hENumberField
  let hEAbelian : IsAbelianGalois ℚ E :=
    IsAbelianGalois.of_algHom E.toIntermediateField.val
  let : IsAbelianGalois ℚ E := hEAbelian
  have hσfix :
      ∀ x : rationalCyclotomicZHatField,
        x ∈ F →
          σ.1 x = x := by
    exact
      (IntermediateField.mem_fixingSubgroup_iff F σ.1).1
        σ.property
  have hrestrictFix :
      AlgEquiv.restrictNormalHom E
          σ.1 ∈
        (numberFieldCyclotomicZHatFiniteIntersection K E).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply Subtype.ext
    have hxF :
        ((x : E) : rationalCyclotomicZHatField) ∈ F := by
      apply
        (IntermediateField.mem_restrict hle
          ((x : E) : rationalCyclotomicZHatField)).2
      exact
        numberFieldCyclotomicZHatFiniteIntersection_coe_mem_intersection
          K E x hx
    calc
      (((AlgEquiv.restrictNormalHom E
            σ.1) x : E) :
          rationalCyclotomicZHatField) =
          σ.1
            ((x : E) : rationalCyclotomicZHatField) :=
        AlgEquiv.restrictNormal_commutes
          σ.1 E x
      _ = ((x : E) : rationalCyclotomicZHatField) :=
        hσfix ((x : E) : rationalCyclotomicZHatField) hxF
  have hrestrictRange :
      AlgEquiv.restrictNormalHom E
          σ.1 ∈
        ((globalArtinMonoidHom
            (K := ℚ) (L := E)).comp
          (IdeleGroup.norm ℚ K)).range := by
    rw [
      finiteCyclotomicLayer_normArtin_range_eq_fixingSubgroup
        K E]
    exact hrestrictFix
  obtain ⟨a, ha⟩ := hrestrictRange
  let τ :
      F.fixingSubgroup :=
    ⟨rationalCyclotomicZHatGlobalArtin
        (IdeleGroup.norm ℚ K a),
      rationalCyclotomicZHatGlobalArtin_norm_mem_intersection_fixingSubgroup
        K a⟩
  let δ : F.fixingSubgroup := σ⁻¹ * τ
  have hδ :
      δ.1 = (σ.1)⁻¹ * τ.1 :=
    rfl
  have hτ :
      τ.1 =
        rationalCyclotomicZHatGlobalArtin
          (IdeleGroup.norm ℚ K a) :=
    rfl
  have ha' :
      globalArtinMonoidHom
          (K := ℚ) (L := E) (IdeleGroup.norm ℚ K a) =
        AlgEquiv.restrictNormalHom E σ.1 := by
    simpa only [MonoidHom.comp_apply] using ha
  have hτProjection :
      AlgEquiv.restrictNormalHom E τ.1 =
        globalArtinMonoidHom
          (K := ℚ) (L := E) (IdeleGroup.norm ℚ K a) := by
    rw [hτ]
    change
      AlgEquiv.restrictNormalHom E
          (infiniteGlobalArtinMonoidHom
            ℚ rationalCyclotomicZHatField
            (IdeleGroup.norm ℚ K a)) =
        globalArtinMonoidHom
          (K := ℚ) (L := E) (IdeleGroup.norm ℚ K a)
    exact
      restrictNormalHom_rationalCyclotomicZHatGlobalArtin_of_structures
        (IdeleGroup.norm ℚ K a) E hENumberField hEAbelian
  have hrestrictEq :
      AlgEquiv.restrictNormalHom E τ.1 =
        AlgEquiv.restrictNormalHom E σ.1 :=
    hτProjection.trans ha'
  have hfixE :
      δ.1 ∈ E.fixingSubgroup := by
    apply
      (IntermediateField.mem_fixingSubgroup_iff
        E.toIntermediateField δ.1).2
    intro x hx
    have hrestrictedValue :=
      congrArg
        (fun f : E ≃ₐ[ℚ] E => f ⟨x, hx⟩)
        hrestrictEq
    have hτx : τ.1 x = σ.1 x := by
      calc
        τ.1 x =
            ((AlgEquiv.restrictNormalHom E τ.1)
              ⟨x, hx⟩ : E) :=
          (AlgEquiv.restrictNormal_commutes
            τ.1 E ⟨x, hx⟩).symm
        _ =
            ((AlgEquiv.restrictNormalHom E σ.1)
              ⟨x, hx⟩ : E) :=
          congrArg Subtype.val hrestrictedValue
        _ = σ.1 x :=
          AlgEquiv.restrictNormal_commutes
            σ.1 E ⟨x, hx⟩
    calc
      δ.1 x = ((σ.1)⁻¹ * τ.1) x :=
        congrArg (fun f => f x) hδ
      _ = (σ.1)⁻¹ (τ.1 x) := rfl
      _ = (σ.1)⁻¹ (σ.1 x) :=
        congrArg
          (fun y : rationalCyclotomicZHatField =>
            (σ.1)⁻¹ y)
          hτx
      _ = x := (σ.1).symm_apply_apply x
  have hmemV :
      δ.1 ∈ V :=
    hEV hfixE
  have hτU₀ :
      τ.1 ∈ U₀ := by
    change σ.1 * δ.1 ∈ U₀ at hmemV
    have hcancel : σ * δ = τ := by
      dsimp only [δ]
      exact mul_inv_cancel_left σ τ
    have hcancelVal := congrArg Subtype.val hcancel
    change σ.1 * δ.1 = τ.1 at hcancelVal
    rw [hcancelVal] at hmemV
    exact hmemV
  have hτU : τ ∈ U := by
    have hτpre : τ ∈ Subtype.val ⁻¹' U₀ :=
      hτU₀
    exact hUeq ▸ hτpre
  exact ⟨τ, hτU, ⟨a, rfl⟩⟩

/-- The unnormalized value `v_ℚ(N_{K/ℚ}(a))` lies in the actual
subgroup `f_K ZHat`. -/
theorem cyclotomicZHatNormComposite_mem_mulNat_range
    (a : Additive (IdeleGroup K)) :
    cyclotomicZHatNormComposite K a ∈
      (zHatMulNat
        (cyclotomicZHatIntersectionDegree K)).toAddMonoidHom.range := by
  let σ :=
    rationalCyclotomicZHatGlobalArtin
      (IdeleGroup.norm ℚ K (Additive.toMul a))
  have hfix :
      σ ∈
        ((numberFieldCyclotomicZHatIntersection K).restrict
          (show
            numberFieldCyclotomicZHatIntersection K ≤
              rationalCyclotomicZHatField from
            inf_le_right)).fixingSubgroup := by
    exact
      rationalCyclotomicZHatGlobalArtin_norm_mem_intersection_fixingSubgroup
        K (Additive.toMul a)
  have hmap :
      rationalCyclotomicZHatFieldGalEquivZHat σ ∈
        ((numberFieldCyclotomicZHatIntersection K).restrict
          (show
            numberFieldCyclotomicZHatIntersection K ≤
              rationalCyclotomicZHatField from
            inf_le_right)).fixingSubgroup.map
          rationalCyclotomicZHatFieldGalEquivZHat.toMonoidHom :=
    ⟨σ, hfix, rfl⟩
  have hadd :
      Multiplicative.toAdd
          (rationalCyclotomicZHatFieldGalEquivZHat σ) ∈
        Subgroup.toAddSubgroup'
          (((numberFieldCyclotomicZHatIntersection K).restrict
            (show
              numberFieldCyclotomicZHatIntersection K ≤
                rationalCyclotomicZHatField from
              inf_le_right)).fixingSubgroup.map
          rationalCyclotomicZHatFieldGalEquivZHat.toMonoidHom) := by
    rw [Subgroup.mem_toAddSubgroup']
    simpa using hmap
  rw [
    rationalCyclotomicZHatFieldGal_fixingSubgroup_image_eq_mulNat_range
      K] at hadd
  change
    Multiplicative.toAdd
        (rationalCyclotomicZHatFieldGalEquivZHat σ) ∈
      (zHatMulNat
        (cyclotomicZHatIntersectionDegree K)).toAddMonoidHom.range
  exact hadd

/-- Subgroup form of the upper image bound:
`v_ℚ(N_{K/ℚ}(I_K)) ⊆ f_K ZHat`. -/
theorem cyclotomicZHatNormComposite_range_le_mulNat_range :
    (cyclotomicZHatNormComposite K).range ≤
      (zHatMulNat
        (cyclotomicZHatIntersectionDegree K)).toAddMonoidHom.range := by
  rintro _ ⟨a, rfl⟩
  exact cyclotomicZHatNormComposite_mem_mulNat_range K a

/-- The unnormalized composite, with codomain restricted to the actual
multiple subgroup `f_K ZHat`. -/
noncomputable def cyclotomicZHatNormCompositeInMulNatRange :
    Additive (IdeleGroup K) →+
      (zHatMulNat
        (cyclotomicZHatIntersectionDegree K)).toAddMonoidHom.range :=
  (cyclotomicZHatNormComposite K).codRestrict
    (zHatMulNat
    (cyclotomicZHatIntersectionDegree K)).toAddMonoidHom.range
    (cyclotomicZHatNormComposite_mem_mulNat_range K)

/-- The unnormalized norm value is dense in its exact ambient subgroup
`f_K ℤ̂`.  This is the additive-coordinate form of the Krull-density
statement for norm Artin symbols. -/
theorem cyclotomicZHatNormCompositeInMulNatRange_denseRange :
    DenseRange
      (cyclotomicZHatNormCompositeInMulNatRange K) := by
  let hle :
      numberFieldCyclotomicZHatIntersection K ≤
        rationalCyclotomicZHatField :=
    inf_le_right
  let F :=
    (numberFieldCyclotomicZHatIntersection K).restrict hle
  let H := F.fixingSubgroup
  let f := cyclotomicZHatIntersectionDegree K
  let R :=
    (zHatMulNat f).toAddMonoidHom.range
  let e :=
    rationalCyclotomicZHatFieldGalEquivZHat
  have himage :
      (H.map e.toMonoidHom).toAddSubgroup' = R := by
    simpa only [H, F, f, R, e] using
      (rationalCyclotomicZHatFieldGal_fixingSubgroup_image_eq_mulNat_range
        K)
  let g : H → R :=
    fun σ =>
      ⟨Multiplicative.toAdd (e σ.1), by
        have hσ :
            Multiplicative.toAdd (e σ.1) ∈
              (H.map e.toMonoidHom).toAddSubgroup' := by
          rw [Subgroup.mem_toAddSubgroup']
          exact ⟨σ.1, σ.2, rfl⟩
        rw [himage] at hσ
        exact hσ⟩
  have hgContinuous : Continuous g := by
    apply Continuous.subtype_mk
    change
      Continuous
        (fun σ : H =>
          e σ.1)
    exact e.continuous.comp continuous_subtype_val
  have hgSurjective : Function.Surjective g := by
    intro z
    have hz :
        z.1 ∈
          (H.map e.toMonoidHom).toAddSubgroup' := by
      rw [himage]
      exact z.2
    rw [Subgroup.mem_toAddSubgroup'] at hz
    obtain ⟨σ, hσ, hσz⟩ := hz
    refine ⟨⟨σ, hσ⟩, ?_⟩
    apply Subtype.ext
    exact congrArg Multiplicative.toAdd hσz
  have hnormDense :
      DenseRange
        (fun a : IdeleGroup K =>
          (⟨rationalCyclotomicZHatGlobalArtin
                (IdeleGroup.norm ℚ K a),
              rationalCyclotomicZHatGlobalArtin_norm_mem_intersection_fixingSubgroup
                K a⟩ :
            H)) := by
    simpa only [H, F] using
      (rationalCyclotomicZHatGlobalArtin_norm_denseRange_in_intersection_fixingSubgroup
        K)
  have hcompDense :
      DenseRange
        (fun a : IdeleGroup K =>
          g
            (⟨rationalCyclotomicZHatGlobalArtin
                  (IdeleGroup.norm ℚ K a),
                rationalCyclotomicZHatGlobalArtin_norm_mem_intersection_fixingSubgroup
                  K a⟩ :
              H)) :=
    hgSurjective.denseRange.comp
      hnormDense hgContinuous
  apply hcompDense.mono
  rintro z ⟨a, rfl⟩
  refine ⟨Additive.ofMul a, ?_⟩
  apply Subtype.ext
  rfl

/-- The normalized cyclotomic value on ideles:
`(1 / f_K) v_ℚ ∘ N_{K/ℚ}`. -/
noncomputable def normalizedCyclotomicZHatIdeleValue :
    Additive (IdeleGroup K) →+ ZHat :=
  (zHatDivide
    (cyclotomicZHatIntersectionDegree K)
    (cyclotomicZHatIntersectionDegree_pos K)).toAddMonoidHom.comp
      (cyclotomicZHatNormCompositeInMulNatRange K)

/-- The normalized cyclotomic value has dense image in `ℤ̂`. -/
theorem normalizedCyclotomicZHatIdeleValue_denseRange :
    DenseRange (normalizedCyclotomicZHatIdeleValue K) := by
  change
    DenseRange
      (fun a =>
        zHatDivide
          (cyclotomicZHatIntersectionDegree K)
          (cyclotomicZHatIntersectionDegree_pos K)
          (cyclotomicZHatNormCompositeInMulNatRange K a))
  exact
    (zHatMulNatRangeEquiv
        (cyclotomicZHatIntersectionDegree K)
        (cyclotomicZHatIntersectionDegree_pos K)).symm.surjective.denseRange.comp
      (cyclotomicZHatNormCompositeInMulNatRange_denseRange K)
      (zHatDivide
        (cyclotomicZHatIntersectionDegree K)
        (cyclotomicZHatIntersectionDegree_pos K)).continuous

/-- The defining normalization identity
`f_K v_K(a) = v_ℚ(N_{K/ℚ}(a))` at the idele level. -/
theorem cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleValue
    (a : Additive (IdeleGroup K)) :
    cyclotomicZHatIntersectionDegree K •
        normalizedCyclotomicZHatIdeleValue K a =
      cyclotomicZHatNormComposite K a := by
  exact
    zHatMulNat_zHatDivide
      (cyclotomicZHatIntersectionDegree K)
      (cyclotomicZHatIntersectionDegree_pos K)
      (cyclotomicZHatNormCompositeInMulNatRange K a)

/-- On scalar extension of a rational idele, the normalized value is
multiplication by the relative factor `[K : ℚ] / f_K`. -/
theorem normalizedCyclotomicZHatIdeleValue_baseIdeleInclusion
    (a : IdeleGroup ℚ) :
    normalizedCyclotomicZHatIdeleValue K
        (Additive.ofMul
          (relativeIdeleBaseChangeMulEquiv
            (K := ℚ) (L := K)
            (RelativeIdeleGroup.inclusion ℚ K a))) =
      (Module.finrank ℚ K /
          cyclotomicZHatIntersectionDegree K) •
        Multiplicative.toAdd
          (rationalCyclotomicZHatIdeleValue a) := by
  apply
    zHatMulNat_injective
      (cyclotomicZHatIntersectionDegree_pos K)
  rw [zHatMulNat_apply, zHatMulNat_apply,
    cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleValue,
    cyclotomicZHatNormComposite_baseIdeleInclusion,
    ← mul_nsmul,
    Nat.div_mul_cancel
      (cyclotomicZHatIntersectionDegree_dvd_finrank K)]

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.CyclotomicPrincipalIdele
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# Principal ideles and the rational cyclotomic value

This file isolates the part of the rational principal-idele product
formula which follows from the existing archimedean reciprocity API.
Every rational idele is split into its archimedean and finite parts.
The archimedean part has Artin image of order at most two at every
finite layer; the actual Galois group of the rational `ZHat`-extension
is torsion-free, so its image in that extension is trivial.

Consequently the rational cyclotomic value of a principal idele is
exactly the value of its finite part.  At every finite cyclotomic layer
that remaining value is the genuine finite product of the chosen local
Artin maps.  Proving that product trivial requires a pointwise
compatibility theorem between the chosen finite-place Artin map and
the explicit cyclotomic action; no such compatibility is assumed here.
-/

open scoped BigOperators Classical NumberField IsMulCommutative
open NumberField IsDedekindDomain ClassFormation

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

-- Keep the prime-power presentation explicit for canonical instance synthesis.
-- Both structures are the existing canonical cyclotomic-level instances.
local instance rationalCyclotomicPrimePowerNumberField
    (p : Nat.Primes) (k : ℕ) :
    NumberField
      (KummerTheory.rationalCyclotomicLevel
        ⟨p.1 ^ k, pow_pos p.2.pos k⟩) :=
  KummerTheory.rationalCyclotomicLevel_numberField
    ⟨p.1 ^ k, pow_pos p.2.pos k⟩

local instance rationalCyclotomicPrimePowerIsGalois
    (p : Nat.Primes) (k : ℕ) :
    IsGalois ℚ
      (KummerTheory.rationalCyclotomicLevel
        ⟨p.1 ^ k, pow_pos p.2.pos k⟩) :=
  KummerTheory.rationalCyclotomicLevel_isGalois
    ⟨p.1 ^ k, pow_pos p.2.pos k⟩

local instance rationalCyclotomicPrimePowerIsAbelianGalois
    (p : Nat.Primes) (k : ℕ) :
  IsAbelianGalois ℚ
      (KummerTheory.rationalCyclotomicLevel
        ⟨p.1 ^ k, pow_pos p.2.pos k⟩) :=
  IsAbelianGalois.of_algHom
    (KummerTheory.rationalCyclotomicLevel
      ⟨p.1 ^ k, pow_pos p.2.pos k⟩).val

local instance (p : Nat.Primes) : Fact p.1.Prime :=
  ⟨p.2⟩

noncomputable local instance
    cyclotomicPrincipalLevelIsAbelianGalois
    (m : ℕ+) :
    IsAbelianGalois ℚ
      (KummerTheory.rationalCyclotomicLevel m) := by
  have : IsGalois ℚ
      (KummerTheory.rationalCyclotomicLevel m) :=
    inferInstance
  let e :=
    IsCyclotomicExtension.Rat.galEquivZMod
      (m : ℕ) (KummerTheory.rationalCyclotomicLevel m)
  exact
    { is_comm.comm σ τ := by
        apply e.injective
        simp only [map_mul]
        exact mul_comm _ _ }

/-- Every finite subextension of the rational cyclotomic closure is
contained in one of its internal finite cyclotomic levels.  The proof
uses finite generation of the intermediate field together with the
divisibility-directed presentation of `ℚ(μ∞)`. -/
theorem finiteSubfieldOfRationalCyclotomicField_le_level
    (E :
      IntermediateField ℚ
        KummerTheory.rationalCyclotomicField)
    [FiniteDimensional ℚ E] :
    ∃ n : ℕ+,
      E ≤ KummerTheory.rationalCyclotomicLevel n := by
  classical
  have hdirected :
      Directed (· ≤ ·)
        (KummerTheory.rationalCyclotomicLevel :
          ℕ+ →
            IntermediateField ℚ
              KummerTheory.rationalCyclotomicField) := by
    intro m n
    refine ⟨m * n, ?_, ?_⟩
    · apply KummerTheory.rationalCyclotomicLevel_mono
      exact ⟨(n : ℕ), rfl⟩
    · apply KummerTheory.rationalCyclotomicLevel_mono
      exact ⟨(m : ℕ), by simp [Nat.mul_comm]⟩
  have helement :
      ∀ x : KummerTheory.rationalCyclotomicField,
        ∃ n : ℕ+,
          x ∈ KummerTheory.rationalCyclotomicLevel n := by
    intro x
    have hx :
        x ∈
          ⋃ n : ℕ+,
            (KummerTheory.rationalCyclotomicLevel n :
              Set KummerTheory.rationalCyclotomicField) := by
      rw [← IntermediateField.coe_iSup_of_directed hdirected,
        KummerTheory.iSup_rationalCyclotomicLevel]
      exact Set.mem_univ x
    rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
    exact ⟨n, hn⟩
  let levelIndex :
      KummerTheory.rationalCyclotomicField → ℕ+ :=
    fun x => Classical.choose (helement x)
  have hlevelIndex
      (x : KummerTheory.rationalCyclotomicField) :
      x ∈
        KummerTheory.rationalCyclotomicLevel
          (levelIndex x) :=
    Classical.choose_spec (helement x)
  have hmoduleFinite : E.toSubmodule.FG :=
    Submodule.FG.of_finite
  have hfg : E.FG :=
    E.fg_of_fg_toSubalgebra
      (Subalgebra.fg_of_fg_toSubmodule hmoduleFinite)
  obtain ⟨s, hsFinite, hsE⟩ :=
    IntermediateField.fg_def.mp hfg
  let t : Finset KummerTheory.rationalCyclotomicField :=
    hsFinite.toFinset
  let N : ℕ :=
    ∏ x ∈ t, (levelIndex x : ℕ)
  have hNpos : 0 < N := by
    dsimp only [N]
    exact Finset.prod_pos fun x _ => (levelIndex x).property
  let n : ℕ+ := ⟨N, hNpos⟩
  refine ⟨n, ?_⟩
  rw [← hsE, IntermediateField.adjoin_le_iff]
  intro x hx
  have hxt : x ∈ t := by
    simpa only [t, Set.Finite.mem_toFinset] using hx
  have hdiv :
      (levelIndex x : ℕ) ∣ (n : ℕ) := by
    change
      (levelIndex x : ℕ) ∣
        ∏ y ∈ t, (levelIndex y : ℕ)
    exact
      Finset.dvd_prod_of_mem
        (fun y => (levelIndex y : ℕ)) hxt
  exact
    KummerTheory.rationalCyclotomicLevel_mono hdiv
      (hlevelIndex x)

/-- Every finite Galois coordinate of the rational cyclotomic
`ZHat`-extension has a canonical image inside a finite internal
cyclotomic level.  The image field is retained explicitly so that
restriction of actual global Artin automorphisms can be applied in a
scalar tower. -/
theorem finiteSubfieldOfRationalCyclotomicZHatField_mapsIntoLevel
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    ∃ (n : ℕ+)
        (F :
          IntermediateField ℚ
            KummerTheory.rationalCyclotomicField)
        (_e : E ≃ₐ[ℚ] F),
      F ≤ KummerTheory.rationalCyclotomicLevel n := by
  let hfull :
      rationalCyclotomicZHatField ≤
        KummerTheory.rationalCyclotomicField :=
    IntermediateField.lift_le
      KummerTheory.rationalCyclotomicTorsionFixedField
  let i :
      rationalCyclotomicZHatField →ₐ[ℚ]
        KummerTheory.rationalCyclotomicField :=
    IntermediateField.inclusion hfull
  let F :
      IntermediateField ℚ
        KummerTheory.rationalCyclotomicField :=
    (E : IntermediateField ℚ
      rationalCyclotomicZHatField).map i
  let e : E ≃ₐ[ℚ] F :=
    IntermediateField.equivMap
      (E : IntermediateField ℚ
        rationalCyclotomicZHatField) i
  let _ : FiniteDimensional ℚ F :=
    e.toLinearEquiv.finiteDimensional
  obtain ⟨n, hn⟩ :=
    finiteSubfieldOfRationalCyclotomicField_le_level F
  exact ⟨n, F, e, hn⟩

/-- Restriction to the lifted torsion-free cyclotomic field commutes with its
canonical inclusion into the full rational cyclotomic field.  Keeping this
pointwise compatibility separate prevents the finite-coordinate Artin
comparison below from accumulating the cost of unfolding the lift. -/
private theorem rationalCyclotomicFullRestrictionToZHat_commutes
    (σ : KummerTheory.rationalCyclotomicField ≃ₐ[ℚ]
      KummerTheory.rationalCyclotomicField)
    (x : rationalCyclotomicZHatField) :
    (IntermediateField.inclusion
        (IntermediateField.lift_le
          KummerTheory.rationalCyclotomicTorsionFixedField))
        (rationalCyclotomicFullRestrictionToZHat σ x) =
      σ
        ((IntermediateField.inclusion
          (IntermediateField.lift_le
            KummerTheory.rationalCyclotomicTorsionFixedField)) x) := by
  let T := KummerTheory.rationalCyclotomicTorsionFixedField
  let hTZ : IntermediateField.lift T ≤
      KummerTheory.rationalCyclotomicField :=
    IntermediateField.lift_le T
  let φ := IntermediateField.liftAlgEquiv T
  let _ : Normal ℚ T := by
    dsimp only [T]
    exact KummerTheory.rationalCyclotomicTorsionFixedField_normal
  let rσ : T ≃ₐ[ℚ] T :=
    AlgEquiv.restrictNormalHom T σ
  change
    (IntermediateField.inclusion hTZ) (φ.autCongr rσ x) =
      σ ((IntermediateField.inclusion hTZ) x)
  have hlift (y : T) :
      (IntermediateField.inclusion hTZ) (φ y) = y.1 := by
    apply Subtype.ext
    rfl
  have hinv :
      ((φ.symm x : T) : KummerTheory.rationalCyclotomicField) =
        (IntermediateField.inclusion hTZ) x := by
    apply Subtype.ext
    rfl
  calc
    (IntermediateField.inclusion hTZ) (φ.autCongr rσ x) =
        (IntermediateField.inclusion hTZ) (φ (rσ (φ.symm x))) := by
      rfl
    _ = (rσ (φ.symm x) : T) := hlift _
    _ = σ ((φ.symm x : T) :
          KummerTheory.rationalCyclotomicField) := by
      exact AlgEquiv.restrictNormalHom_apply T σ (φ.symm x)
    _ = σ ((IntermediateField.inclusion hTZ) x) :=
      congrArg σ hinv

/-- Restriction along the two sides of a commuting tower square gives the
same automorphism of the finite bottom field.  Keeping the field types
abstract makes this a stable interface for concrete inverse-limit fields. -/
private theorem restrictNormalHom_eq_of_commuting_square
    (K E Z Ω : Type*)
    [Field K] [Field E] [Field Z] [Field Ω]
    [Algebra K E] [Algebra K Z] [Algebra K Ω]
    [Algebra E Z] [Algebra E Ω] [Algebra Z Ω]
    [IsScalarTower K E Z] [IsScalarTower K E Ω]
    [IsScalarTower K Z Ω] [IsScalarTower E Z Ω]
    [Normal K E]
    (τ : Z ≃ₐ[K] Z) (σ : Ω ≃ₐ[K] Ω)
    (hcommutes : ∀ z : Z,
      algebraMap Z Ω (τ z) = σ (algebraMap Z Ω z)) :
    AlgEquiv.restrictNormalHom E τ =
      AlgEquiv.restrictNormalHom E σ := by
  apply AlgEquiv.ext
  intro x
  apply (algebraMap E Ω).injective
  calc
    algebraMap E Ω ((AlgEquiv.restrictNormalHom E τ) x) =
        algebraMap Z Ω
          (algebraMap E Z ((AlgEquiv.restrictNormalHom E τ) x)) :=
      IsScalarTower.algebraMap_apply E Z Ω _
    _ = algebraMap Z Ω (τ (algebraMap E Z x)) :=
      congrArg (algebraMap Z Ω)
        (AlgEquiv.restrictNormal_commutes τ E x)
    _ = σ (algebraMap Z Ω (algebraMap E Z x)) :=
      hcommutes _
    _ = σ (algebraMap E Ω x) :=
      congrArg σ (IsScalarTower.algebraMap_apply E Z Ω x).symm
    _ = algebraMap E Ω ((AlgEquiv.restrictNormalHom E σ) x) :=
      (AlgEquiv.restrictNormal_commutes σ E x).symm

/-- The infinite Artin automorphism of the actual rational
`ZHat`-field is the restriction of the infinite Artin automorphism of
the full rational cyclotomic field.  The statement uses the genuine
torsion-fixed subfield and its actual lift inside `SeparableClosure ℚ`. -/
theorem rationalCyclotomicZHatGlobalArtin_eq_fullRestriction
    (a : IdeleGroup ℚ) :
    rationalCyclotomicZHatGlobalArtin a =
      rationalCyclotomicFullRestrictionToZHat
        (infiniteGlobalArtinMonoidHom
          ℚ KummerTheory.rationalCyclotomicField a) := by
  let hfull :
      rationalCyclotomicZHatField ≤
        KummerTheory.rationalCyclotomicField :=
    IntermediateField.lift_le
      KummerTheory.rationalCyclotomicTorsionFixedField
  let i :
      rationalCyclotomicZHatField →ₐ[ℚ]
        KummerTheory.rationalCyclotomicField :=
    IntermediateField.inclusion hfull
  apply
    (InfiniteGalois.continuousMulEquivToLimit
      ℚ rationalCyclotomicZHatField).injective
  apply Subtype.ext
  funext Eop
  let E := Eop.unop
  let hENumberField : NumberField E :=
    NumberField.of_module_finite ℚ E
  let hEAbelian : IsAbelianGalois ℚ E :=
    IsAbelianGalois.of_algHom
      (E : IntermediateField ℚ
        rationalCyclotomicZHatField).val
  let : NumberField E := hENumberField
  let : IsAbelianGalois ℚ E := hEAbelian
  let σ : KummerTheory.rationalCyclotomicField ≃ₐ[ℚ]
      KummerTheory.rationalCyclotomicField :=
    infiniteGlobalArtinMonoidHom
      ℚ KummerTheory.rationalCyclotomicField a
  let j : E →ₐ[ℚ] KummerTheory.rationalCyclotomicField :=
    i.comp
      (E : IntermediateField ℚ
        rationalCyclotomicZHatField).val
  let algZHatFull : Algebra rationalCyclotomicZHatField
      KummerTheory.rationalCyclotomicField :=
    i.toRingHom.toAlgebra
  let _ : SMul rationalCyclotomicZHatField
      KummerTheory.rationalCyclotomicField :=
    @Algebra.toSMul rationalCyclotomicZHatField
      KummerTheory.rationalCyclotomicField _ _ algZHatFull
  let _ : Algebra rationalCyclotomicZHatField
      KummerTheory.rationalCyclotomicField :=
    algZHatFull
  let _ : IsScalarTower ℚ rationalCyclotomicZHatField
      KummerTheory.rationalCyclotomicField :=
    IsScalarTower.of_algHom i
  let algEFull : Algebra E
      KummerTheory.rationalCyclotomicField :=
    j.toRingHom.toAlgebra
  let _ : SMul E KummerTheory.rationalCyclotomicField :=
    @Algebra.toSMul E
      KummerTheory.rationalCyclotomicField _ _ algEFull
  let _ : Algebra E KummerTheory.rationalCyclotomicField :=
    algEFull
  let _ : IsScalarTower ℚ E
      KummerTheory.rationalCyclotomicField :=
    IsScalarTower.of_algHom j
  let _ : IsScalarTower E rationalCyclotomicZHatField
      KummerTheory.rationalCyclotomicField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have htransport :
      AlgEquiv.restrictNormalHom E
          (rationalCyclotomicFullRestrictionToZHat σ) =
        AlgEquiv.restrictNormalHom E σ := by
    apply restrictNormalHom_eq_of_commuting_square
      ℚ E rationalCyclotomicZHatField
        KummerTheory.rationalCyclotomicField
    intro x
    exact rationalCyclotomicFullRestrictionToZHat_commutes σ x
  have hfullArtin :
      AlgEquiv.restrictNormalHom E σ =
        globalArtinMonoidHom (K := ℚ) (L := E) a :=
    restrictNormalHom_infiniteGlobalArtinMonoidHom_of_scalarTower
      ℚ E KummerTheory.rationalCyclotomicField a
  change
    AlgEquiv.restrictNormalHom E
        (rationalCyclotomicZHatGlobalArtin a) =
      AlgEquiv.restrictNormalHom E
        (rationalCyclotomicFullRestrictionToZHat
          (infiniteGlobalArtinMonoidHom
            ℚ KummerTheory.rationalCyclotomicField a))
  calc
    AlgEquiv.restrictNormalHom E
          (rationalCyclotomicZHatGlobalArtin a) =
        globalArtinMonoidHom (K := ℚ) (L := E) a :=
      restrictNormalHom_rationalCyclotomicZHatGlobalArtin a E
    _ = AlgEquiv.restrictNormalHom E σ :=
      hfullArtin.symm
    _ = AlgEquiv.restrictNormalHom E
          (rationalCyclotomicFullRestrictionToZHat σ) :=
      htransport.symm

/-- The rational cyclotomic idele value is the genuine torsion-free
factor of the full cyclotomic character of its infinite Artin symbol. -/
theorem rationalCyclotomicZHatIdeleValue_eq_fullCharacterFreePart
    (a : IdeleGroup ℚ) :
    rationalCyclotomicZHatIdeleValue a =
      (KummerTheory.zHatUnitsDecomposition
        (KummerTheory.rationalCyclotomicCharacterContinuousMulEquiv
          (infiniteGlobalArtinMonoidHom
            ℚ KummerTheory.rationalCyclotomicField a))).1 := by
  rw [rationalCyclotomicZHatIdeleValue_apply,
    rationalCyclotomicZHatGlobalArtin_eq_fullRestriction,
    rationalCyclotomicZHatFieldGalEquivZHat_fullRestriction]

/-- The archimedean part of a rational idele, with all finite
components replaced by one. -/
def rationalIdeleArchimedeanPart
    (a : IdeleGroup ℚ) :
    IdeleGroup ℚ :=
  (a.1, 1)

/-- The finite part of a rational idele, with its archimedean
component replaced by one. -/
def rationalIdeleFinitePart
    (a : IdeleGroup ℚ) :
    IdeleGroup ℚ :=
  (1, a.2)

/-- The archimedean part preserves every infinite component. -/
@[simp]
theorem rationalIdeleArchimedeanPart_infiniteComponent
    (a : IdeleGroup ℚ)
    (v : InfinitePlace ℚ) :
    IdeleGroup.infiniteComponent v
        (rationalIdeleArchimedeanPart a) =
      IdeleGroup.infiniteComponent v a :=
  rfl

/-- Every finite component of the archimedean part is one. -/
@[simp]
theorem rationalIdeleArchimedeanPart_finiteComponent
    (a : IdeleGroup ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    IdeleGroup.finiteComponent v
        (rationalIdeleArchimedeanPart a) =
      1 :=
  rfl

/-- Every infinite component of the finite part is one. -/
@[simp]
theorem rationalIdeleFinitePart_infiniteComponent
    (a : IdeleGroup ℚ)
    (v : InfinitePlace ℚ) :
    IdeleGroup.infiniteComponent v
        (rationalIdeleFinitePart a) =
      1 :=
  rfl

/-- The finite part preserves every finite component. -/
@[simp]
theorem rationalIdeleFinitePart_finiteComponent
    (a : IdeleGroup ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    IdeleGroup.finiteComponent v
        (rationalIdeleFinitePart a) =
      IdeleGroup.finiteComponent v a :=
  rfl

private theorem globalArtinMonoidHom_rationalIdeleFinitePart
    {L : Type}
    [Field L] [NumberField L] [Algebra ℚ L]
    [IsAbelianGalois ℚ L]
    (a : IdeleGroup ℚ) :
    globalArtinMonoidHom (K := ℚ) (L := L)
        (rationalIdeleFinitePart a) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        chosenFinitePlaceArtinMonoidHom
          (K := ℚ) (L := L) v
          (IdeleGroup.finiteComponent v a) := by
  rw [globalArtinMonoidHom_apply, Fintype.prod_unique]
  have harch (v : InfinitePlace ℚ) :
      chosenInfinitePlaceArtinMonoidHom
          (K := ℚ) (L := L) v
          (IdeleGroup.infiniteComponent v
            (rationalIdeleFinitePart a)) =
        1 := by
    rw [rationalIdeleFinitePart_infiniteComponent, map_one]
  have hfinite :
      (∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        chosenFinitePlaceArtinMonoidHom
          (K := ℚ) (L := L) v
          (IdeleGroup.finiteComponent v
            (rationalIdeleFinitePart a))) =
        ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
          chosenFinitePlaceArtinMonoidHom
            (K := ℚ) (L := L) v
            (IdeleGroup.finiteComponent v a) := by
    apply finprod_congr
    intro v
    rw [rationalIdeleFinitePart_finiteComponent]
  rw [harch, one_mul, hfinite]

/-- The archimedean and finite parts multiply back to the original
rational idele. -/
theorem rationalIdeleArchimedeanPart_mul_finitePart
    (a : IdeleGroup ℚ) :
    rationalIdeleArchimedeanPart a *
        rationalIdeleFinitePart a =
      a := by
  ext <;> simp [rationalIdeleArchimedeanPart,
    rationalIdeleFinitePart]

/-- At a finite abelian layer, the global Artin image of the
archimedean part of a rational idele has order at most two. -/
theorem globalArtinMonoidHom_rationalIdeleArchimedeanPart_sq
    {L : Type}
    [Field L] [NumberField L] [Algebra ℚ L]
    [IsAbelianGalois ℚ L]
    (a : IdeleGroup ℚ) :
    globalArtinMonoidHom
          (K := ℚ) (L := L)
          (rationalIdeleArchimedeanPart a) ^ 2 =
      1 := by
  rw [globalArtinMonoidHom_apply, Fintype.prod_unique]
  have hfinite :
      (∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        chosenFinitePlaceArtinMonoidHom
          (K := ℚ) (L := L) v
          (IdeleGroup.finiteComponent v
            (rationalIdeleArchimedeanPart a))) =
        1 := by
    apply finprod_eq_one_of_forall_eq_one
    intro v
    rw [rationalIdeleArchimedeanPart_finiteComponent,
      map_one]
  rw [hfinite, mul_one]
  rw [show (default : InfinitePlace ℚ) = Rat.infinitePlace by
    exact Subsingleton.elim _ _]
  rw [← map_pow]
  apply
    chosenInfinitePlaceArtinMonoidHom_eq_one_of_real_pos
      (K := ℚ) (L := L)
      Rat.infinitePlace Rat.isReal_infinitePlace
  have hne :
      InfinitePlace.Completion.ringEquivRealOfIsReal
          Rat.isReal_infinitePlace
          ((IdeleGroup.infiniteComponent
            Rat.infinitePlace
            (rationalIdeleArchimedeanPart a) :
              Rat.infinitePlace.Completionˣ) :
            Rat.infinitePlace.Completion) ≠
        0 := by
    exact
      (map_ne_zero
        (InfinitePlace.Completion.ringEquivRealOfIsReal
          Rat.isReal_infinitePlace)).2
        (Units.ne_zero
          (IdeleGroup.infiniteComponent
            Rat.infinitePlace
            (rationalIdeleArchimedeanPart a)))
  simpa only [Units.val_pow_eq_pow_val, map_pow] using
    sq_pos_of_ne_zero hne

/-- The actual rational `ZHat` Artin homomorphism kills every idele
supported at the archimedean place.  The finite-layer images have
order at most two, while the inverse-limit Galois group is
torsion-free. -/
@[simp]
theorem
    rationalCyclotomicZHatGlobalArtin_rationalIdeleArchimedeanPart
    (a : IdeleGroup ℚ) :
    rationalCyclotomicZHatGlobalArtin
        (rationalIdeleArchimedeanPart a) =
      1 := by
  let _
      (E :
        FiniteGaloisIntermediateField
          ℚ rationalCyclotomicZHatField) :
      NumberField E :=
    NumberField.of_module_finite ℚ E
  let _
      (E :
        FiniteGaloisIntermediateField
          ℚ rationalCyclotomicZHatField) :
      IsAbelianGalois ℚ E :=
    IsAbelianGalois.of_algHom E.toIntermediateField.val
  have hsq :
      rationalCyclotomicZHatGlobalArtin
          (rationalIdeleArchimedeanPart a) ^ 2 =
        1 := by
    have happly :
        InfiniteGalois.continuousMulEquivToLimit
            ℚ rationalCyclotomicZHatField
            (rationalCyclotomicZHatGlobalArtin
              (rationalIdeleArchimedeanPart a)) =
          infiniteGlobalArtinToLimit
            ℚ rationalCyclotomicZHatField
            (rationalIdeleArchimedeanPart a) := by
      exact
        (InfiniteGalois.continuousMulEquivToLimit
          ℚ rationalCyclotomicZHatField).apply_symm_apply _
    apply
      (InfiniteGalois.continuousMulEquivToLimit
        ℚ rationalCyclotomicZHatField).injective
    rw [map_pow, happly, map_one]
    apply Subtype.ext
    funext E
    exact
      globalArtinMonoidHom_rationalIdeleArchimedeanPart_sq
        (L := E.unop) a
  exact eq_of_pow_eq_pow_of_commute (n := 2) (by norm_num)
    (Commute.one_right _) (by simpa using hsq)

/-- The rational cyclotomic value kills the archimedean part of every
rational idele. -/
@[simp]
theorem
    rationalCyclotomicZHatIdeleValue_rationalIdeleArchimedeanPart
    (a : IdeleGroup ℚ) :
    rationalCyclotomicZHatIdeleValue
        (rationalIdeleArchimedeanPart a) =
      1 := by
  rw [rationalCyclotomicZHatIdeleValue_apply,
    rationalCyclotomicZHatGlobalArtin_rationalIdeleArchimedeanPart,
    map_one]

/-- The rational cyclotomic value depends only on the finite part of
an idele. -/
theorem rationalCyclotomicZHatIdeleValue_eq_finitePart
    (a : IdeleGroup ℚ) :
    rationalCyclotomicZHatIdeleValue a =
      rationalCyclotomicZHatIdeleValue
        (rationalIdeleFinitePart a) := by
  calc
    rationalCyclotomicZHatIdeleValue a =
        rationalCyclotomicZHatIdeleValue
          (rationalIdeleArchimedeanPart a *
            rationalIdeleFinitePart a) :=
      congrArg rationalCyclotomicZHatIdeleValue
        (rationalIdeleArchimedeanPart_mul_finitePart a).symm
    _ = rationalCyclotomicZHatIdeleValue
          (rationalIdeleArchimedeanPart a) *
        rationalCyclotomicZHatIdeleValue
          (rationalIdeleFinitePart a) :=
      (rationalCyclotomicZHatIdeleValue).map_mul _ _
    _ = rationalCyclotomicZHatIdeleValue
          (rationalIdeleFinitePart a) := by
      rw [
        rationalCyclotomicZHatIdeleValue_rationalIdeleArchimedeanPart,
        one_mul]

/-- Restriction of the infinite Artin symbol to a concrete prime-power
cyclotomic level is its finite global Artin symbol. -/
private theorem rationalCyclotomicGlobalArtin_restrict_primePowerLevel
    (a : IdeleGroup ℚ) (p : Nat.Primes) (k : ℕ) :
    AlgEquiv.restrictNormalHom
        (KummerTheory.rationalCyclotomicLevel
          ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        (infiniteGlobalArtinMonoidHom
          ℚ KummerTheory.rationalCyclotomicField a) =
      globalArtinMonoidHom
        (K := ℚ)
        (L := KummerTheory.rationalCyclotomicLevel
          ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        a := by
  exact
    restrictNormalHom_infiniteGlobalArtinMonoidHom_intermediateField
      ℚ KummerTheory.rationalCyclotomicField a
        (KummerTheory.rationalCyclotomicLevel
          ⟨p.1 ^ k, pow_pos p.2.pos k⟩)

/-- Applying the prime-power cyclotomic character to a finite projection of
the infinite Artin symbol gives the finite global Artin symbol.  This is kept
separate from character evaluation so both dependent comparisons elaborate
within the default heartbeat budget. -/
private theorem rationalCyclotomicGlobalArtin_projection_toZModPow
    (a : IdeleGroup ℚ) (p : Nat.Primes) (k : ℕ) :
    IsCyclotomicExtension.Rat.galEquivZMod
        (p.1 ^ k)
        (KummerTheory.rationalCyclotomicLevel
          ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        (hK :=
          KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        ((infiniteGlobalArtinMonoidHom
            ℚ KummerTheory.rationalCyclotomicField a).restrictNormal
          (KummerTheory.rationalCyclotomicLevel
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)) =
      IsCyclotomicExtension.Rat.galEquivZMod
        (p.1 ^ k)
        (KummerTheory.rationalCyclotomicLevel
          ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        (hK :=
          KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        (globalArtinMonoidHom
          (K := ℚ)
          (L := KummerTheory.rationalCyclotomicLevel
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
          a) := by
  exact
    congrArg
      (IsCyclotomicExtension.Rat.galEquivZMod
        (p.1 ^ k)
        (KummerTheory.rationalCyclotomicLevel
          ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        (hK :=
          KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩))
      (rationalCyclotomicGlobalArtin_restrict_primePowerLevel a p k)

/-- Evaluating the actual infinite global Artin symbol in the full
rational cyclotomic extension at the `p ^ k` cyclotomic character is
exactly the finite global Artin symbol at the internal `p ^ k`-th
cyclotomic level.  This is the field-theoretic bridge from the inverse
limit Artin map to the explicit cyclotomic character. -/
theorem rationalCyclotomicGlobalArtin_character_toZModPow
    (a : IdeleGroup ℚ) (p : Nat.Primes) (k : ℕ) :
    Units.map (PadicInt.toZModPow k).toMonoidHom
        (KummerTheory.rationalCyclotomicCharacterPrimeProduct
          (infiniteGlobalArtinMonoidHom
            ℚ KummerTheory.rationalCyclotomicField a) p) =
      IsCyclotomicExtension.Rat.galEquivZMod
        (p.1 ^ k)
        (KummerTheory.rationalCyclotomicLevel
          ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        (hK :=
          KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        (globalArtinMonoidHom
          (K := ℚ)
          (L :=
            KummerTheory.rationalCyclotomicLevel
              ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
          a) := by
  exact
    (KummerTheory.rationalCyclotomicCharacterPrimeProduct_toZModPow
      (infiniteGlobalArtinMonoidHom
        ℚ KummerTheory.rationalCyclotomicField a) p k).trans
      (rationalCyclotomicGlobalArtin_projection_toZModPow a p k)

/-- After removing the archimedean component, the `p ^ k` coordinate
of the full rational cyclotomic Artin character is the genuine finite
product of the chosen finite-place Artin maps. -/
theorem rationalCyclotomicGlobalArtin_character_toZModPow_finitePart
    (a : IdeleGroup ℚ) (p : Nat.Primes) (k : ℕ) :
    Units.map (PadicInt.toZModPow k).toMonoidHom
        (KummerTheory.rationalCyclotomicCharacterPrimeProduct
          (infiniteGlobalArtinMonoidHom
            ℚ KummerTheory.rationalCyclotomicField
            (rationalIdeleFinitePart a)) p) =
      IsCyclotomicExtension.Rat.galEquivZMod
        (p.1 ^ k)
        (KummerTheory.rationalCyclotomicLevel
          ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        (hK :=
          KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        (∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
          chosenFinitePlaceArtinMonoidHom
            (K := ℚ)
            (L :=
              KummerTheory.rationalCyclotomicLevel
                ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
            v
            (IdeleGroup.finiteComponent v a)) := by
  rw [
    rationalCyclotomicGlobalArtin_character_toZModPow,
    globalArtinMonoidHom_rationalIdeleFinitePart]

/-- The finite-part cyclotomic character is the `finprod` of the
actual chosen local Artin characters.  This is the pointwise form into
which the p-adic unit formula and the unramified Frobenius formula
substitute directly. -/
theorem
    rationalCyclotomicGlobalArtin_character_toZModPow_finitePart_eq_finprod
    (a : IdeleGroup ℚ) (p : Nat.Primes) (k : ℕ) :
    Units.map (PadicInt.toZModPow k).toMonoidHom
        (KummerTheory.rationalCyclotomicCharacterPrimeProduct
          (infiniteGlobalArtinMonoidHom
            ℚ KummerTheory.rationalCyclotomicField
            (rationalIdeleFinitePart a)) p) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        IsCyclotomicExtension.Rat.galEquivZMod
          (p.1 ^ k)
          (KummerTheory.rationalCyclotomicLevel
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
          (hK :=
            KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
              ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
          (chosenFinitePlaceArtinMonoidHom
            (K := ℚ)
            (L :=
              KummerTheory.rationalCyclotomicLevel
                ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
            v
            (IdeleGroup.finiteComponent v a)) := by
  rw [rationalCyclotomicGlobalArtin_character_toZModPow_finitePart]
  exact
    MonoidHom.map_finprod
      (IsCyclotomicExtension.Rat.galEquivZMod
        (p.1 ^ k)
        (KummerTheory.rationalCyclotomicLevel
          ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        (hK :=
          KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)).toMonoidHom
      (finitePlaceArtinFactors_hasFiniteMulSupport
        (K := ℚ)
        (L :=
          KummerTheory.rationalCyclotomicLevel
            ⟨p.1 ^ k, pow_pos p.2.pos k⟩)
        a)

/-- Principal-idele evaluation reduced to its genuine finite local
part. -/
theorem
    rationalCyclotomicZHatIdeleValue_principalIdele_eq_finitePart
    (x : ℚˣ) :
    rationalCyclotomicZHatIdeleValue
        (IdeleGroup.principalIdele ℚ x) =
      rationalCyclotomicZHatIdeleValue
        (rationalIdeleFinitePart
          (IdeleGroup.principalIdele ℚ x)) :=
  rationalCyclotomicZHatIdeleValue_eq_finitePart
    (IdeleGroup.principalIdele ℚ x)

/-- At a finite cyclotomic layer, the Artin image of the finite part
of a rational idele is exactly the finite product of the chosen local
Artin symbols. -/
theorem
    restrictNormalHom_rationalCyclotomicZHatGlobalArtin_finitePart
    (a : IdeleGroup ℚ)
    (E :
      FiniteGaloisIntermediateField
        ℚ rationalCyclotomicZHatField) :
    letI : NumberField E :=
      NumberField.of_module_finite ℚ E
    letI : IsAbelianGalois ℚ E :=
      IsAbelianGalois.of_algHom E.toIntermediateField.val
    AlgEquiv.restrictNormalHom E
        (rationalCyclotomicZHatGlobalArtin
          (rationalIdeleFinitePart a)) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        chosenFinitePlaceArtinMonoidHom
          (K := ℚ) (L := E) v
          (IdeleGroup.finiteComponent v a) := by
  let hE : NumberField E :=
    NumberField.of_module_finite ℚ E
  let hAbelian : IsAbelianGalois ℚ E :=
    IsAbelianGalois.of_algHom E.toIntermediateField.val
  let _ : NumberField E := hE
  let _ : IsAbelianGalois ℚ E := hAbelian
  exact
    (restrictNormalHom_rationalCyclotomicZHatGlobalArtin_of_structures
      (rationalIdeleFinitePart a) E hE hAbelian).trans
      (globalArtinMonoidHom_rationalIdeleFinitePart
        (L := E) a)

/-- The unnormalized value on a principal idele over a number field
is the rational cyclotomic value of the finite part of its field-norm
principal idele. -/
theorem cyclotomicZHatNormComposite_principalIdele_eq_finitePart
    (K : Type) [Field K] [NumberField K]
    (x : Kˣ) :
    cyclotomicZHatNormComposite K
        (Additive.ofMul
          (IdeleGroup.principalIdele K x)) =
      Multiplicative.toAdd
        (rationalCyclotomicZHatIdeleValue
          (rationalIdeleFinitePart
            (IdeleGroup.principalIdele ℚ
              (Units.map (Algebra.norm ℚ) x)))) := by
  rw [cyclotomicZHatNormComposite_apply,
    IdeleGroup.norm_principalIdele,
    rationalCyclotomicZHatIdeleValue_principalIdele_eq_finitePart]

/-- Normalized principal-idele vanishing is equivalent to the
remaining rational finite-part product formula.  Thus the only missing
input for descent to the idele class group is the finite local
cyclotomic compatibility, not an archimedean calculation. -/
theorem
    normalizedCyclotomicZHatIdeleValue_principalIdele_eq_zero_iff_finitePart
    (K : Type) [Field K] [NumberField K]
    (x : Kˣ) :
    normalizedCyclotomicZHatIdeleValue K
          (Additive.ofMul
            (IdeleGroup.principalIdele K x)) =
        0 ↔
      rationalCyclotomicZHatIdeleValue
          (rationalIdeleFinitePart
            (IdeleGroup.principalIdele ℚ
              (Units.map (Algebra.norm ℚ) x))) =
        1 := by
  constructor
  · intro hzero
    have hnormalize :=
      cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleValue
        K
        (Additive.ofMul
          (IdeleGroup.principalIdele K x))
    rw [hzero, smul_zero,
      cyclotomicZHatNormComposite_principalIdele_eq_finitePart]
        at hnormalize
    simpa using hnormalize.symm
  · intro hfinite
    apply
      zHatMulNat_injective
        (cyclotomicZHatIntersectionDegree_pos K)
    rw [zHatMulNat_apply, zHatMulNat_apply,
      cyclotomicZHatIntersectionDegree_nsmul_normalizedIdeleValue,
      cyclotomicZHatNormComposite_principalIdele_eq_finitePart,
      hfinite, smul_zero]
    rfl

end Reciprocity
end GlobalClassFieldTheory

end

end
