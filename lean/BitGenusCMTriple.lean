module

public import BitGenusCMRepresented

@[expose] public section

/-! A cubic pullback formula for coordinates extends to every polynomial whose degree is divisible by three. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K]

variable {W : G → I → K} {d e : ℕ} {f g : G → K}


namespace Rep

theorem peel {P : (I → K) → K} (h : Form d P) (eq : d = e+1)
    (A : G → I → K) (b : G → K) (n : ℕ)
    (hyp : ∀ i Q, Form e Q → Rep W n (fun x => Q (A x) * A x i * b x)) :
    Rep W n (fun x => P (A x) * b x) := by
  induction h with
  | zero => simp only [zero_mul]; exact zero W _
  | const => omega
  | add _ _ u v => simp only [add_mul]; exact (u eq).add (v eq)
  | @step k f i g =>
    obtain rfl := Nat.succ.inj eq
    exact hyp i f g

theorem triples {P : (I → K) → K} {A : G → I → K} {b : G → K}
    (rule : ∀ i j k, Rep W e (fun x => b x * A x i * A x j * A x k))
    (h : Form (3*d) P) :
    Rep W (e*d) (fun x => P (A x) * b x ^ d) := by
  induction d generalizing P with
  | zero =>
    rw [Nat.mul_zero] at h
    simp only [pow_zero,mul_one,Nat.mul_zero]
    have aux {m} {Q : (I → K) → K} (g : Form m Q) (a : m = 0) :
        Rep W 0 (fun x => Q (A x)) := by
      induction g with
      | zero => exact zero _ _
      | const => exact const _ _
      | add _ _ u v => exact (u a).add (v a)
      | step => omega
    exact aux h rfl
  | succ d ih =>
    rw [Nat.mul_succ] at h ⊢
    refine peel h (e := 3*d+2) rfl A _ _ (fun k R u => ?_)
    simp only [mul_assoc]
    refine peel u (e := 3*d+1) rfl A _ _ (fun j Q v => ?_)
    simp only [mul_assoc]
    refine peel v (e := 3*d) rfl A _ _ (fun i H w => ?_)
    convert (ih w).mul (rule i j k) using 1
    funext x
    ring
end Rep

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Rep.triples
