module

public import BitGenusCMEmbedding

@[expose] public section

/-! The two theta factors have a common Frobenius multiplier in the
first argument. Changing either lift contributes a separate scalar. -/
noncomputable section
namespace BitGenusCM.Periods
open Normalized
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {M : Type} [AddCommGroup M] {L : Periods M}
variable {O : ValuationSubring ℂ} (N : L.Normalized O)

theorem Normalized.pair_congr (two : O.valuation 2 = 1) {u v : Q L}
    (e : L.proj u.val = L.proj v.val) :
    ∃ c : κ O, c ≠ 0 ∧ ∀ z, N.pair u z = c * N.pair v z := by
  rw [← sub_eq_zero,← map_sub,L.proj_zero] at e
  obtain ⟨m,hm⟩ := e
  have q : u = v + (⟨L.ι m,L.rational_period _⟩ : Q L) := by
    apply Subtype.ext
    change u.val = v.val + L.ι m
    rw [hm]; abel
  rw [q,N.pair_period two]
  exact ⟨_,pow_ne_zero 2 (red_ne (val_phase O (L.rational_period m) v.property)),fun _ => rfl⟩

variable {p : ℕ} (S : L.Similitude p)

theorem Similitude.pair_power {m : M} {a : κ O} (ha : a ≠ 0)
    (e : ∀ z ∈ L.rational, N.value (S.A z) =
      a * (red O (phase (half (L.ι m)) (-z)) * N.value (z + half (L.ι m))) ^ p)
    (x : Q L) : ∃ b : κ O, b ≠ 0 ∧ ∀ y : Q L,
      N.pair (S.act x) (S.act y) = b * N.pair (x + L.hpoint m) y ^ p := by
  let h := half (L.ι m)
  have hh := L.rational_half (L.rational_period m)
  let r := red O (phase h (-x.val + -x.val))
  have ne : r ≠ 0 := red_ne (val_phase O hh
    (L.rational.add_mem (L.rational.neg_mem x.property) (L.rational.neg_mem x.property)))
  refine ⟨a^2 * r^p,mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ ne),fun y => ?_⟩
  have hp := L.rational.add_mem x.property y.property
  have hm := L.rational.sub_mem x.property y.property
  have t : red O (phase h (-(x.val+y.val))) * red O (phase h (-(x.val-y.val))) = r := by
    rw [← red_mul (val_phase O hh (L.rational.neg_mem hp)).le
      (val_phase O hh (L.rational.neg_mem hm)).le,← phase_add',
      show -(x.val+y.val) + -(x.val-y.val) = -x.val + -x.val by abel]
  change N.K (S.A x.val) (S.A y.val) = _ * N.K (x.val+h) y.val ^ p
  rw [K,K,← map_add,← map_sub,e _ hp,e _ hm,← t,add_right_comm x.val h y.val,
    add_sub_right_comm x.val h y.val]
  unfold h
  simp only [mul_pow]
  ring

end BitGenusCM.Periods
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Similitude.pair_power
