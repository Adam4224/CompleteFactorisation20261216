module

public import UsableSplitSourceBand
public import KalaiClassLaw
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

/-! Astra 6.2. Distinct squarefree products of surviving source primes
give distinct actual reduced classes of the private sampler. -/
noncomputable section
namespace PrivateWindowNorms
open Finset KalaiClassLaw KalaiRootCRT
open scoped Classical BigOperators

private theorem hasRoot {N : ℕ} (S : Finset ℕ)
    (prime : ∀ p ∈ S, Nat.Prime p)
    (split : ∀ p ∈ S, PrivateSplitSupply.accepts (3*N) p) :
    Nonempty (ModularRoot (disc N) (∏ p ∈ S, p)) := by
  let a := ∏ p ∈ S, p
  have ap : 0 < a := prod_pos (fun p hp => (prime p hp).pos)
  letI : NeZero a := ⟨ap.ne'⟩
  have positive (p : ℕ) (hp : p ∈ S) : 0 < count (disc N) p := by
    letI : NeZero p := ⟨(prime p hp).ne_zero⟩
    letI : Fact p.Prime := ⟨prime p hp⟩
    obtain ⟨v, hv⟩ := ZMod.isSquare_of_jacobiSym_eq_one (split p hp).2
    rw [count, Nat.card_eq_fintype_card]
    apply Fintype.card_pos_iff.mpr
    refine ⟨⟨v, ?_⟩⟩
    simpa only [disc, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      Nat.cast_mul, Nat.cast_ofNat, pow_two] using hv.symm
  have m : count (disc N) a = ∏ p ∈ S, count (disc N) p :=
    count_finset_prod (disc N) S id (fun p hp q hq hn =>
      (Nat.coprime_primes (prime p hp) (prime q hq)).mpr hn)
  have cpos := m.symm ▸ (prod_pos positive : 0 < ∏ p ∈ S, count (disc N) p)
  change Nonempty (ModularRoot (disc N) a)
  rw [count, Nat.card_eq_fintype_card] at cpos
  exact Fintype.card_pos_iff.mp cpos

theorem represents {N : ℕ} (S : Finset ℕ)
    (prime : ∀ p ∈ S, Nat.Prime p)
    (split : ∀ p ∈ S, PrivateSplitSupply.accepts (3*N) p)
    (small : (∏ p ∈ S, p)^2 < 3*N) :
    ∃ x : Reduced N, x.a = ∏ p ∈ S, p := by
  let a := ∏ p ∈ S, p
  have ap : 0 < a := prod_pos (fun p hp => (prime p hp).pos)
  letI : NeZero a := ⟨ap.ne'⟩
  obtain ⟨v⟩ := hasRoot S prime split
  let r := centered_equiv (disc N) a v
  obtain ⟨c, hc⟩ := r.property.2.2
  have hs : (a:ℤ)^2 < 3*(N:ℤ) := by exact_mod_cast small
  have ac : (a:ℤ) < c := by
    apply lt_of_mul_lt_mul_left (a:=(a:ℤ)) _ (Int.natCast_nonneg _)
    dsimp only [disc] at hc
    nlinarith only [hs,hc,sq_nonneg r.val]
  have prf (p : ℕ) (hp : p ∈ S) : p.Coprime (2*r.val).natAbs := by
    have pr := prime p hp
    have cop := (split p hp).1
    have unit2 : p.Coprime 2 := cop.coprime_dvd_right (dvd_mul_of_dvd_left (by decide : 2∣4) (3*N))
    have unitN : p.Coprime (3*N) := cop.coprime_dvd_right (dvd_mul_left (3*N) 4)
    have ha : p ∣ a := dvd_prod_of_mem id hp
    have dv : (p:ℤ) ∣ r.val^2 - disc N :=
      dvd_trans (Int.natCast_dvd_natCast.mpr ha) r.property.2.2
    have nr : ¬p∣r.val.natAbs := by
      intro h
      have d : (p:ℤ)∣r.val := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)
      have dp : (p:ℤ)∣r.val^2 := d.pow (by decide : (2:ℕ)≠0)
      have divN : (p:ℤ)∣((3*N:ℕ):ℤ) := by
        have d' : (p:ℤ) ∣ r.val^2 + (3*(N:ℤ)) := by simpa [disc] using dv
        simpa only [Nat.cast_mul,Nat.cast_ofNat] using (dvd_add_right dp).mp d'
      exact pr.coprime_iff_not_dvd.mp unitN (Int.natCast_dvd_natCast.mp divN)
    rw [Int.natAbs_mul]
    exact unit2.mul_right (pr.coprime_iff_not_dvd.mpr nr)
  have primitive : a.Coprime (2*r.val).natAbs := Nat.Coprime.prod_left prf
  exact ⟨⟨a,r.val,c,ap,r.property.1,r.property.2.1,hc.symm,ac.le,
    fun h => (ac.ne h).elim,by rw [primitive.gcd_eq_one,Nat.gcd_one_left]⟩,rfl⟩

/-- The set counts different products only once. Each product gives an
actual accepted norm, and different products have different ideal classes. -/
theorem distinctClasses {N : ℕ} [IsDomain (Zsqrtd (disc N))]
    (C : Finset (Finset ℕ)) (prime : ∀ S ∈ C, ∀ p ∈ S, Nat.Prime p)
    (split : ∀ S ∈ C, ∀ p ∈ S, PrivateSplitSupply.accepts (3*N) p)
    (small : ∀ S ∈ C, (∏ p ∈ S, p)^2 < 3*N) :
    ∃ select : C → Reduced N,
      (∀ s : C, (select s).a = ∏ p ∈ s.val, p) ∧
      Function.Injective (fun s => (select s).classOf) := by
  classical
  let chooseForm (s : C) := (represents s.val (prime _ s.property)
    (split _ s.property) (small _ s.property)).choose
  have ha (s : C) : (chooseForm s).a = ∏ p ∈ s.val, p :=
    (represents s.val (prime _ s.property) (split _ s.property) (small _ s.property)).choose_spec
  refine ⟨chooseForm,ha,?_⟩
  intro s t h
  have neg : disc N ≤ 0 := neg_nonpos.mpr (mul_nonneg (by norm_num) (Int.natCast_nonneg N))
  have eqf := KalaiClassDistinct.class_injective neg h
  have eqp := congrArg KalaiAcceptedIdeal.Accepted.a eqf
  rw [ha s,ha t] at eqp
  apply Subtype.ext
  have pfs := congrArg Nat.primeFactors eqp
  rwa [Nat.primeFactors_prod (prime _ s.property),Nat.primeFactors_prod (prime _ t.property)] at pfs

/-- The predicates here use the actual split/clean/numerical masks on the
realised field. No independence among its five windows is required. -/
theorem fromUsable {N : ℕ} [IsDomain (Zsqrtd (disc N))]
    (C : Finset (Finset ℕ)) (small : ∀ S ∈ C, (∏ p ∈ S, p)^2 < 3*N)
    (witness : ∀ S ∈ C, ∀ p ∈ S, ∃ (P : ℕ) (bad : ℕ → Prop),
      p ∈ UsableSplitSourceBand.usable (3*N) P bad) :
    ∃ select : C → Reduced N,
      (∀ s : C, (select s).a = ∏ p ∈ s.val, p) ∧
      Function.Injective (fun s => (select s).classOf) := by
  apply distinctClasses C _ _ small
  · intro s hs p hp
    obtain ⟨P,bad,m⟩ := witness s hs p hp
    exact (FifthIncoming.sourcePrimeData (mem_filter.mp m).1).1
  · intro s hs p hp
    obtain ⟨P,bad,m⟩ := witness s hs p hp
    exact (mem_filter.mp m).2.1
end PrivateWindowNorms
#print axioms PrivateWindowNorms.fromUsable
