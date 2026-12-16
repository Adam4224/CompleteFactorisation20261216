module

public import KalaiAcceptedIdeal
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-! Astra 6.2. Actual modular roots, their CRT factorization, and the exact
half-open centered representative used by the class sampler. -/

noncomputable section
namespace KalaiRootCRT
open scoped Classical BigOperators

def ModularRoot (D : ℤ) (a : ℕ) := {w : ZMod a // w ^ 2 = (D : ZMod a)}

instance (D : ℤ) (a : ℕ) [NeZero a] : Fintype (ModularRoot D a) := by
  unfold ModularRoot
  infer_instance

def CenteredRoot (D : ℤ) (a : ℕ) :=
  {r : ℤ // -(a : ℤ) < 2 * r ∧ 2 * r ≤ (a : ℤ) ∧ (a : ℤ) ∣ r ^ 2 - D}

theorem root_iff (D r : ℤ) (a : ℕ) :
    ((r : ZMod a) ^ 2 = (D : ZMod a)) ↔ (a : ℤ) ∣ r ^ 2 - D := by
  rw [← sub_eq_zero, ← Int.cast_pow, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]

def centered_equiv (D : ℤ) (a : ℕ) [NeZero a] :
    ModularRoot D a ≃ CenteredRoot D a where
  toFun w := by
    have h := w.val.valMinAbs_mem_Ioc
    change -(a : ℤ) < w.val.valMinAbs * 2 ∧ w.val.valMinAbs * 2 ≤ (a : ℤ) at h
    refine ⟨w.val.valMinAbs, by linarith only [h.1], by linarith only [h.2], ?_⟩
    exact (root_iff D _ a).mp (by rw [ZMod.coe_valMinAbs]; exact w.property)
  invFun r := ⟨r.val, (root_iff D _ a).mpr r.property.2.2⟩
  left_inv w := by
    apply Subtype.ext
    exact ZMod.coe_valMinAbs w.val
  right_inv r := by
    have h := (r.val : ZMod a).valMinAbs_mem_Ioc
    change -(a : ℤ) < (r.val : ZMod a).valMinAbs * 2 ∧
      (r.val : ZMod a).valMinAbs * 2 ≤ (a : ℤ) at h
    apply Subtype.ext
    change (r.val : ZMod a).valMinAbs = r.val
    apply KalaiAcceptedIdeal.centered_unique (Nat.pos_of_ne_zero (NeZero.ne a))
      (by linarith only [h.1]) (by linarith only [h.2]) r.property.1 r.property.2.1
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, ZMod.coe_valMinAbs, sub_self]

theorem crt_iff (D : ℤ) {a b : ℕ} (h : a.Coprime b) (x : ZMod (a * b)) :
    x ^ 2 = (D : ZMod (a * b)) ↔
      ((ZMod.chineseRemainder h x).1) ^ 2 = (D : ZMod a) ∧
      ((ZMod.chineseRemainder h x).2) ^ 2 = (D : ZMod b) := by
  rw [← (ZMod.chineseRemainder h).injective.eq_iff, map_pow, map_intCast, Prod.ext_iff]
  rfl

/-- CRT applied to the actual square-root predicate. Its inverse sends
each independently selected ordered pair of local roots to one global root. -/
def combine (D : ℤ) {a b : ℕ} (h : a.Coprime b) :
    ModularRoot D (a * b) ≃ ModularRoot D a × ModularRoot D b where
  toFun x := ⟨⟨(ZMod.chineseRemainder h x.val).1, ((crt_iff D h _).mp x.property).1⟩,
    ⟨(ZMod.chineseRemainder h x.val).2, ((crt_iff D h _).mp x.property).2⟩⟩
  invFun p := by
    refine ⟨(ZMod.chineseRemainder h).symm (p.1.val, p.2.val), ?_⟩
    apply (crt_iff D h _).mpr
    rw [RingEquiv.apply_symm_apply]
    exact ⟨p.1.property, p.2.property⟩
  left_inv x := by
    apply Subtype.ext
    exact (ZMod.chineseRemainder h).symm_apply_apply x.val
  right_inv p := by
    have he := (ZMod.chineseRemainder h).apply_symm_apply (p.1.val, p.2.val)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))

def count (D : ℤ) (a : ℕ) := Nat.card (ModularRoot D a)

theorem count_coprime (D : ℤ) {a b : ℕ} (h : a.Coprime b) :
    count D (a * b) = count D a * count D b := by
  rw [count, Nat.card_congr (combine D h), Nat.card_prod]
  rfl

theorem count_one (D : ℤ) : count D 1 = 1 := by
  have h : ∀ x : ZMod 1, x ^ 2 = (D : ZMod 1) := fun _ => Subsingleton.elim _ _
  have e : ModularRoot D 1 ≃ ZMod 1 := Equiv.subtypeUnivEquiv h
  rw [count, Nat.card_congr e, Nat.card_zmod]

theorem count_finset_prod (D : ℤ) (s : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → (f p).Coprime (f q)) :
    count D (∏ p ∈ s, f p) = ∏ p ∈ s, count D (f p) := by
  induction s using Finset.induction_on with
  | empty => simpa using count_one D
  | @insert p s hp ih =>
    have hcop : (f p).Coprime (∏ q ∈ s, f q) :=
      Nat.Coprime.prod_right fun q hq =>
        h p (Finset.mem_insert_self _ _) q (Finset.mem_insert_of_mem hq)
          (fun he => hp (he.symm ▸ hq))
    rw [Finset.prod_insert hp, count_coprime D hcop, Finset.prod_insert hp, ih]
    exact fun q hq r hr => h q (Finset.mem_insert_of_mem hq) r (Finset.mem_insert_of_mem hr)

theorem count_prime_powers (D : ℤ) (a : ℕ) (ha : 0 < a) :
    count D a = ∏ p ∈ a.primeFactors, count D (p ^ a.factorization p) := by
  have h := Nat.prod_factorization_pow_eq_self ha.ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors] at h
  calc
    count D a = count D (∏ p ∈ a.primeFactors, p ^ a.factorization p) := congrArg _ h.symm
    _ = ∏ p ∈ a.primeFactors, count D (p ^ a.factorization p) :=
      count_finset_prod D a.primeFactors _
        fun p hp q hq hn => Nat.coprime_pow_primes _ _
          (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) hn

theorem accepted_count_pos {D : ℤ} (x : KalaiAcceptedIdeal.Accepted D) :
    0 < count D x.a := by
  letI : NeZero x.a := ⟨x.positive.ne'⟩
  rw [count, Nat.card_eq_fintype_card]
  exact Fintype.card_pos_iff.mpr ⟨⟨x.r, (root_iff D _ _).mpr x.divides⟩⟩

end KalaiRootCRT

#print axioms KalaiRootCRT.centered_equiv
#print axioms KalaiRootCRT.combine
#print axioms KalaiRootCRT.count_coprime
#print axioms KalaiRootCRT.count_one
#print axioms KalaiRootCRT.count_prime_powers
#print axioms KalaiRootCRT.accepted_count_pos
