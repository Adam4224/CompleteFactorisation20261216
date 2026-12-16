module

public import BitGenusCMMonomial

@[expose] public section

/-! Detection of the leading monomial by a prescribed word in the two tangent directions. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

variable {f g : Fn L O} {N : L.Normalized O} {v x : V}


namespace Ladder
variable (A : Ladder N) {p : ℕ} [CharP (κ O) p]
variable {X Y R : Fn L O} {d : ℕ}

theorem hit (x : Q L) (hX : L.Grade O d X) (hY : L.Grade O d Y)
    (zx : X x = 0) (zy : Y x = 0)
    (dx : ∀ t, A.step t d X x ≠ 0 ↔ t = false)
    (dy : ∀ t, A.step t d Y x ≠ 0 ↔ t = true)
    (ts : List Bool) (hR : L.Grade O m R) {a b : ℕ} (ha : a < p) (hb : b < p)
    (le : ts.length ≤ a+b) :
    A.test x ts (cost d m a b) (X^a * Y^b * R) ≠ 0 ↔
      ts.count false = a ∧ ts.count true = b ∧ R x ≠ 0 := by
  induction ts generalizing m R a b with
  | nil =>
    cases a <;> cases b <;> simp [zx,zy]
  | cons t ts ih =>
    rw [List.length_cons] at le
    rw [A.monomial x t ts hX hY hR]
    have z : A.test x ts (cost d m a b+2) (X^a * Y^b * A.step t m R) = 0 := by
      rw [show cost d m a b+2 = cost d (m+2) a b by unfold cost; omega]
      by_contra e
      obtain ⟨h₁,h₂,_⟩ := (ih (A.raised t hR) ha hb (by omega)).mp e
      have c : ts.count false + ts.count true = ts.length := by
        clear * - ts
        induction ts with
        | nil => rfl
        | cons t ts ih => cases t <;> simp <;> omega
      omega
    have ex : a • A.test x ts (cost d m a b+2) (X^(a-1) * Y^b * (A.step t d X * R)) ≠ 0 ↔
        0 < a ∧ ts.count false = a-1 ∧ ts.count true = b ∧ t = false ∧ R x ≠ 0 := by
      rw [times_ne ha]
      apply and_congr_right
      intro pos
      rw [cost_left a b pos,ih ((A.raised t hX).mul hR) (by omega : a-1 < p) hb (by omega),
        Pi.mul_apply,mul_ne_zero_iff,dx]
    have ey : b • A.test x ts (cost d m a b+2) (X^a * Y^(b-1) * (A.step t d Y * R)) ≠ 0 ↔
        0 < b ∧ ts.count false = a ∧ ts.count true = b-1 ∧ t = true ∧ R x ≠ 0 := by
      rw [times_ne hb]
      apply and_congr_right
      intro pos
      rw [cost_right a b pos,ih ((A.raised t hY).mul hR) ha (by omega : b-1 < p) (by omega),
        Pi.mul_apply,mul_ne_zero_iff,dy]
    rw [z,add_zero]
    cases t with
    | false =>
      rw [not_ne_iff.mp (mt ey.mp (by simp)),add_zero,ex]
      by_cases er : R x = 0 <;> simp [er]; omega
    | true =>
      rw [not_ne_iff.mp (mt ex.mp (by simp)),zero_add,ey]
      by_cases er : R x = 0 <;> simp [er]; omega

end Ladder

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Ladder.hit
