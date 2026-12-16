module

public import BitGenusCMQuartetLaws

@[expose] public section

/-! Frobenius on balanced products. In the character factor the four
column arguments cancel, so the multiplier only depends on the row. -/
noncomputable section
namespace BitGenusCM.Periods
open Module BitGenusCM.Projective Normalized
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 9000
variable {M : Type} [AddCommGroup M] {L : Periods M}
variable {O : ValuationSubring ℂ} {N : L.Normalized O}


namespace Quartet

variable {p : ℕ} (S : L.Similitude p)

def push (U : Quartet L) : Quartet L :=
  ⟨S.act U.a,S.act U.b,S.act U.c,S.act U.d,by
    rw [← map_add,← map_add,← map_add,U.balance,map_zero]⟩

theorem push_double (v : Q L) : (double v).push S = double (S.act v) := by
  simp [push,double]

theorem power (N : L.Normalized O) {m : M} {a : κ O} (ha : a ≠ 0)
    (e : ∀ z ∈ L.rational, N.value (S.A z) =
      a * (red O (phase (half (L.ι m)) (-z)) * N.value (z + half (L.ι m))) ^ p)
    (x : Q L) : ∃ b : κ O, b ≠ 0 ∧ ∀ U : Quartet L,
      (U.push S).eval N (S.act x) = b * U.eval N (x + L.hpoint m) ^ p := by
  let h := L.hpoint m
  refine ⟨a^4 * (rho O h (-x)^4)^p,
    mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ (pow_ne_zero _ (rho_ne _ _ _))),fun U => ?_⟩
  have law (u : Q L) : N.valQ (S.act x - S.act u) =
      a * (rho O h (-(x-u)) * N.valQ (x+h-u)) ^ p := by
    rw [← map_sub,add_sub_right_comm]
    exact e _ (x-u).property
  have eq : rho O h (-(x-U.a)) * rho O h (-(x-U.b)) * rho O h (-(x-U.c)) *
      rho O h (-(x-U.d)) = rho O h (-x)^4 := by
    rw [← rho_add',← rho_add',← rho_add',
      show -(x-U.a) + -(x-U.b) + -(x-U.c) + -(x-U.d) =
        -x + -x + -x + -x + (U.a+U.b+U.c+U.d) by abel,
      U.balance,add_zero,rho_add',rho_add',rho_add']
    ring
  change _ = a^4 * (rho O h (-x)^4)^p * U.eval N (x+h)^p
  rw [← eq]
  simp only [push,eval,four,law,mul_pow]
  ring

end Quartet
end BitGenusCM.Periods
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Quartet.power
