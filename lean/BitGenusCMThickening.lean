module

public import BitGenusCMFiltration

@[expose] public section

/-! Successive powers of the local equation give independent conditions to the full multiplicity. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K] [AddCommGroup G]

namespace Filtered
variable {W : G → I → K} {D : Model W} {q : ℕ} {s : G →+ G}

variable {U S : Set D.Carrier} {a b d e k m n t : ℕ} {J : Type} [Fintype J]
  {A B C F L : (I → K) → K}


theorem thicken (h : Dense D U S) (p : Form a A) (q : Form e B) (v : Form e L)
    (onU : ∀ x ∈ U, B (D.vec x) ≠ 0)
    (onS : ∀ x ∈ S, B (D.vec x) = 0 ∧ A (D.vec x) ≠ 0 ∧ L (D.vec x) ≠ 0)
    (low : Count D S n m) (k : ℕ) :
    Packet D U A B a e k (e*k+n) (k*m) := by
  induction k with
  | zero =>
    exact ⟨Empty,inferInstance,fun _ _ => 0,by simp,fun _ => .zero _,by intro c t T h e g i;exact Empty.elim i⟩
  | succ k ih =>
    obtain ⟨J,inst,P,w,u,li⟩ := low
    obtain ⟨Z,iz,Q,z,r,ind⟩ := ih
    let R : J ⊕ Z → (I → K) → K := Sum.elim
      (fun j X => L X ^ (k+1) * P j X) (fun j X => B X * Q j X)
    have g (j) : Form (e*(k+1)+n) (R j) := by
      cases j with
      | inl j => exact (v.pow _).mul (u j)
      | inr j => rw [Nat.mul_succ,add_comm (e*k),add_assoc];exact q.mul (r j)
    refine ⟨_,inferInstance,R,by rw [Fintype.card_sum,w,z,Nat.succ_mul,add_comm],g,?_⟩
    intro c t T tH deg eq
    have left := p.mul (Form.sum Finset.univ fun i => (g i).scalar (c i))
    have right := (q.pow (k+1)).mul tH
    rw [add_comm (e*(k+1)),deg] at right
    have ev := h.eq left right eq
    have y (j) : c (.inl j) = 0 := by
      apply li (fun i => c (.inl i)) _ j
      intro x hx
      obtain ⟨e₁,e₂,e₃⟩ := onS x hx
      have t := ev x hx
      simp only [Fintype.sum_sum_type,R,Sum.elim_inl,Sum.elim_inr,e₁,zero_pow (Nat.succ_ne_zero k),
        zero_mul,mul_zero,Finset.sum_const_zero,add_zero] at t
      apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero (k+1) e₃)
      rw [Finset.mul_sum]
      simpa only [mul_left_comm (L (D.vec x)^(k+1))] using (mul_eq_zero.mp t).resolve_left e₂
    have w' := ind (fun j => c (.inr j)) tH (by rw [Nat.mul_succ] at deg;omega)
    have u' : ∀ j, c (.inr j) = 0 := by
      apply w'
      intro x hx
      have f := eq x hx
      simp only [Fintype.sum_sum_type,R,Sum.elim_inl,Sum.elim_inr,y,zero_mul,Finset.sum_const_zero,
        zero_add,pow_succ',mul_assoc] at f
      apply mul_left_cancel₀ (onU x hx)
      rw [mul_left_comm,Finset.mul_sum]
      simpa only [mul_left_comm (B (D.vec x))] using f
    exact fun j => Sum.rec y u' j
end Filtered

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Filtered.thicken
