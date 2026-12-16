module

public import BitGenusCMProjectiveGroup

@[expose] public section

/-! Homogeneous coordinate polynomials and degree-preserving operations. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K] [AddCommGroup G]

variable {d e : ℕ} {f g : (I → K) → K}


inductive Form : ℕ → ((I → K) → K) → Prop
  | zero (n) : Form n (fun _ => 0)
  | const (a : K) : Form 0 (fun _ => a)
  | add {n f g} : Form n f → Form n g → Form n (fun X => f X + g X)
  | step {n f} (i : I) : Form n f → Form (n+1) (fun X => f X * X i)

namespace Form

theorem coord (i : I) : Form 1 (fun X : I → K => X i) := by
  simpa using step i (const (1 : K))

theorem poly (h : Form d f) : Poly f := by
  induction h with
  | zero => exact .const _
  | const => exact .const _
  | add _ _ u v => exact u.add v
  | step i _ u => exact u.mul (.coord i)

theorem scale (h : Form d f) (a : K) (X : I → K) : f (a • X) = a^d * f X := by
  induction h with
  | zero => simp
  | const => simp
  | add _ _ u v => simp only [u,v,mul_add]
  | step i _ u => simp only [u,Pi.smul_apply,smul_eq_mul,pow_succ]; ring

theorem scalar (h : Form d f) (a : K) : Form d (fun X => a * f X) := by
  induction h with
  | zero n => simpa using (zero (I := I) (K := K) n)
  | const => exact .const _
  | add _ _ u v => simpa only [mul_add] using u.add v
  | step i _ u => simpa only [mul_assoc] using step i u

theorem mul (h : Form d f) (u : Form e g) : Form (d+e) (fun X => f X * g X) := by
  induction u with
  | zero n => simpa using (zero (I := I) (K := K) (d+n))
  | const a => simpa only [Nat.add_zero,mul_comm a] using h.scalar a
  | add _ _ a b => simpa only [mul_add] using a.add b
  | step i _ v => simpa only [mul_assoc,Nat.add_assoc] using step i v

theorem pow (h : Form d f) (n : ℕ) : Form (d*n) (fun X => f X ^ n) := by
  induction n with
  | zero => simpa using (const (I := I) (1 : K))
  | succ n ih => simpa only [Nat.mul_succ,pow_succ] using ih.mul h

theorem comp (h : Form d f) {P : (I → K) → I → K}
    (p : ∀ i, Form e (fun X => P X i)) : Form (e*d) (fun X => f (P X)) := by
  induction h with
  | zero => exact .zero _
  | const => simp only [Nat.mul_zero]; exact .const _
  | add _ _ u v => exact u.add v
  | step i _ u => rw [Nat.mul_succ]; exact u.mul (p i)
end Form

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Form.comp
