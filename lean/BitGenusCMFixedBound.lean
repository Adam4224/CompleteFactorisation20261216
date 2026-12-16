module

public import BitGenusCMQuadraticGrowth

@[expose] public section

/-! A uniform cardinality bound for fixed points of a homogeneous endomorphism with surjective difference on the parameter space. -/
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

namespace Normalized
variable (N : L.Normalized O)


open Projective
variable {N}
namespace Frame
variable (T : N.Frame)

theorem rates {a c m : ℕ} (pos : 0 < a) (h : ∀ k : ℕ, m^k ≤ c*a^k) : m ≤ a := by
  by_contra! lt
  have u (k : ℕ) : (a+k)*a^k ≤ a*m^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,pow_succ,← mul_assoc a (m^k)]
      apply le_trans _ (Nat.mul_le_mul_right _ ih)
      rw [← mul_assoc]
      exact le_trans (b := (a+k)*a^k*(a+1))
        (by nlinarith [Nat.zero_le (k*a^k)]) (Nat.mul_le_mul_left _ lt)
  have v := (u (a*c)).trans (Nat.mul_le_mul_left _ (h (a*c)))
  rw [← mul_assoc a c] at v
  exact (not_lt_of_ge v) (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity))

theorem fixed_bound {s : Q L →+ Q L} {q : ℕ} (P : T.model.Power s q)
    (hP : ∀ i, Form q (fun X => P.F X i)) (surj : Function.Surjective fun x => s x - x)
    {J : Type} [Fintype J] {Y : J → T.Surface}
    (fix : ∀ j, P.hom (Y j) = Y j) (inj : Function.Injective Y) :
    Fintype.card J ≤ ((4*(q+3)+3)/3)^2 := by
  let a := (4*(q+3)+3)/3
  have pull (t) : ∃ b, Model.Pull N.coord s (3*t) (4*(q+3)*t) b := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (N.coord_ne T 0)
    refine ⟨fun x => (N.coord (s x+3 • x) i)^t,?_,fun F h => ?_⟩
    · simpa only [map_zero,smul_zero,add_zero] using pow_ne_zero t hi
    · exact Rep.triples (A := fun x => N.coord (s x-x)) (b := fun x => N.coord (s x+3 • x) i)
        (T.fourPair P hP i) h
  have pa : 0 < a := by unfold a; omega
  apply rates (a := a^2) (c := 256*(3*(Fintype.card J+1))^2) (by positivity)
  intro k
  have h := Model.Rank.bound T.regular hP pull surj fix inj (a := a) (by unfold a; omega) k
  apply (T.upper (by positivity) h).trans
  rw [← mul_assoc 3,mul_pow (3*_),(pow_right_comm a k 2),mul_assoc 256]
end Frame

end Normalized

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Frame.fixed_bound
