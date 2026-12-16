module

public import BitGenusCMIterated

@[expose] public section

/-! One derivative of a homogeneous monomial, with an arbitrary graded coefficient. -/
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
variable (A : Ladder N)
variable {X Y R : Fn L O} {d : ℕ}

def cost (d m a b : ℕ) := d*a + d*b + m

theorem monomial (x : Q L) (t : Bool) (ts : List Bool)
    (hX : L.Grade O d X) (hY : L.Grade O d Y) (hR : L.Grade O m R) (a b : ℕ) :
    A.test x (t::ts) (cost d m a b) (X^a * Y^b * R) =
      a • A.test x ts (cost d m a b+2) (X^(a-1) * Y^b * (A.step t d X * R)) +
      b • A.test x ts (cost d m a b+2) (X^a * Y^(b-1) * (A.step t d Y * R)) +
      A.test x ts (cost d m a b+2) (X^a * Y^b * A.step t m R) := by
  rw [test_cons,← map_nsmul,← map_nsmul,← map_add,← map_add]
  congr 1
  unfold cost
  rw [A.prod t ((hX.pow a).mul (hY.pow b)) hR,A.prod t (hX.pow a) (hY.pow b),
    A.power t hX,A.power t hY]
  simp only [nsmul_eq_mul]
  ring

theorem cost_left (a b : ℕ) (ha : 0 < a) :
    cost d m a b+2 = cost d (d+2+m) (a-1) b := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [cost,cost,Nat.succ_sub_one,Nat.mul_succ]; omega

theorem cost_right (a b : ℕ) (hb : 0 < b) :
    cost d m a b+2 = cost d (d+2+m) a (b-1) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [cost,cost,Nat.succ_sub_one,Nat.mul_succ]; omega

variable {p : ℕ} [CharP (κ O) p]

theorem times_ne {a : ℕ} (ha : a < p) (u : κ O) : a • u ≠ 0 ↔ 0 < a ∧ u ≠ 0 := by
  rw [nsmul_eq_mul,mul_ne_zero_iff,ne_eq,CharP.cast_eq_zero_iff _ p]
  have e : p ∣ a ↔ a = 0 := ⟨fun h => by_contra fun h' =>
    ha.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h') h),by rintro rfl; exact dvd_zero _⟩
  rw [e,← ne_eq,Nat.pos_iff_ne_zero]
end Ladder

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Ladder.monomial
