module

public import BitGenusThetaPoleWeight

@[expose] public section

/-! Norm to the line. Two distinct zeros in a fibre force a double
root of the norm. Odd degree prevents cancellation of leading terms. -/
noncomputable section
namespace BitGenusThetaSections
open BitGenusGeometricMark Polynomial Module
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8500
variable {U K : Type} [Field K]
namespace Quintic
variable {x y : U → K} {i : U → U} (Q : Quintic x y i)

def norm (a b : K[X]) := a ^ 2 - b ^ 2 * Q.f

theorem norm_degree {a b : K[X]} {n : ℕ} (ha : Weight a 0 n) (hb : Weight b 5 n) :
    (Q.norm a b).natDegree ≤ n := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · rcases ha with rfl|ha
    · simp
    rw [natDegree_pow];omega
  rcases hb with rfl|hb
  · simp
  apply natDegree_mul_le.trans
  rw [natDegree_pow,Q.deg];omega

theorem norm_zero {a b : K[X]} (h : Q.norm a b = 0) : a = 0 ∧ b = 0 := by
  have e := sub_eq_zero.mp h
  by_cases nb : b = 0
  · rw [nb,zero_pow (by decide : 2 ≠ 0),zero_mul] at e
    exact ⟨eq_zero_of_pow_eq_zero e,nb⟩
  have nf : Q.f ≠ 0 := by
    intro z
    have := Q.deg
    rw [z,natDegree_zero] at this
    contradiction
  have d := congrArg natDegree e
  rw [natDegree_pow,natDegree_mul (pow_ne_zero _ nb) nf,natDegree_pow,Q.deg] at d
  omega

theorem single_root {a b : K[X]} {u : U} (h : a.eval (x u) + b.eval (x u) * y u = 0) :
    X - C (x u) ∣ Q.norm a b := by
  apply dvd_iff_isRoot.mpr
  rw [IsRoot.def,norm,eval_sub,eval_mul,eval_pow,eval_pow,← Q.eq,eq_neg_of_add_eq_zero_left h]
  ring

include Q in
theorem distinguish {u v : U} (e : x v = x u) (ne : u ≠ v) : y u ≠ y v := by
  have h := ((Q.cover.fibers u v).mp e).resolve_left ne.symm
  subst v
  rw [Q.odd]
  intro he
  exact mul_ne_zero Q.two (Q.nz u ne.symm) ((two_mul _).trans (eq_neg_iff_add_eq_zero.mp he))

theorem double_root {a b : K[X]} {u v : U} (e : x v = x u) (ne : u ≠ v)
    (h : a.eval (x u) + b.eval (x u) * y u = 0)
    (g : a.eval (x v) + b.eval (x v) * y v = 0) :
    (X - C (x u))^2 ∣ Q.norm a b := by
  rw [e] at g
  have z : b.eval (x u) = 0 := by
    by_contra nz
    exact Q.distinguish e ne (mul_left_cancel₀ nz (add_left_cancel (h.trans g.symm)))
  rw [z,zero_mul,add_zero] at h
  have da : X - C (x u) ∣ a := dvd_iff_isRoot.mpr h
  have db : X - C (x u) ∣ b := dvd_iff_isRoot.mpr z
  exact dvd_sub (pow_dvd_pow_of_dvd da _) (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd db _) _)

end Quintic
end BitGenusThetaSections
set_option linter.hashCommand false in
#print axioms BitGenusThetaSections.Quintic.double_root
