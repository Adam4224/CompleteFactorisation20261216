module

public import BitGenusCMCongruence

@[expose] public section

/-! Evaluating bivariate polynomials in two functions on a curve. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Rect
variable {X K : Type} [Field K] (r s : X → K) {n m i j : ℕ}


def B (n m : ℕ) := Submodule.span K (Set.range
  (fun v : Fin (n+1) × Fin (m+1) => r^v.1.val * s^v.2.val))

instance (n m) : Module.Finite K (B r s n m) := Module.Finite.span_of_finite K (Set.finite_range _)

def h (n m : ℕ) := finrank K (B r s n m)

theorem mon (a : i ≤ n) (b : j ≤ m) : r^i * s^j ∈ B r s n m :=
  Submodule.subset_span ⟨(⟨i,by omega⟩,⟨j,by omega⟩),rfl⟩

theorem le {U : Submodule K (X → K)} (v : ∀ i ≤ n, ∀ j ≤ m, r^i*s^j ∈ U) :
    B r s n m ≤ U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p,rfl⟩
  exact v _ (Nat.le_of_lt_succ p.1.isLt) _ (Nat.le_of_lt_succ p.2.isLt)

theorem mono (a : i ≤ n) (b : j ≤ m) : B r s i j ≤ B r s n m :=
  le r s fun _ t _ u => mon r s (t.trans a) (u.trans b)

def mul (f : X → K) := LinearMap.mulLeft K f

theorem move (a b : K) {f} (e : f ∈ B r s n m) :
    (r - fun _ => a)*f ∈ B r s (n+1) m ∧ (s - fun _ => b)*f ∈ B r s n (m+1) := by
  have l : B r s n m ≤ (B r s (n+1) m).comap (mul r) := by
    apply le
    intro i hi j hj
    change r * (r^i*s^j) ∈ B r s (n+1) m
    rw [← mul_assoc,← pow_succ']
    exact mon r s (by omega) hj
  have t : B r s n m ≤ (B r s n (m+1)).comap (mul s) := by
    apply le
    intro i hi j hj
    change s * (r^i*s^j) ∈ B r s n (m+1)
    rw [mul_left_comm,← pow_succ']
    exact mon r s hi (by omega)
  rw [sub_mul,sub_mul]
  exact ⟨Submodule.sub_mem _ (l e) (Submodule.smul_mem _ a (mono r s (by omega) le_rfl e)),
    Submodule.sub_mem _ (t e) (Submodule.smul_mem _ b (mono r s le_rfl (by omega) e))⟩
end Rect
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Rect.move
