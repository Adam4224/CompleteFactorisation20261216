module

public import BitGenusCMThickening

@[expose] public section

/-! A local equation of multiplicity k gives k independent copies of the sections on the smaller locus. -/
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


structure Layer (D : Model W) (U S : Set D.Carrier) (d e k : ℕ) where
  a : ℕ
  t : ℕ
  A : (I → K) → K
  B : (I → K) → K
  C : (I → K) → K
  F : (I → K) → K
  L : (I → K) → K
  ha : Form a A
  hb : Form e B
  hc : Form t C
  hf : Form d F
  hl : Form e L
  deg : a+d = e*k+t
  eq : ∀ x ∈ U, A (D.vec x) * F (D.vec x) = B (D.vec x)^k * C (D.vec x)
  dens : Dense D U S
  generic : ∀ x ∈ U, B (D.vec x) ≠ 0 ∧ F (D.vec x) ≠ 0
  special : ∀ x ∈ S, B (D.vec x) = 0 ∧ A (D.vec x) ≠ 0 ∧ L (D.vec x) ≠ 0

theorem Layer.step (l : Layer D U S d e k) (lo : Count D U n a) (hi : Count D S m b)
    (w : d+n = e*k+m) : Count D U (d+n) (a+k*b) := by
  obtain ⟨J,inst,P,c,p,li⟩ := lo
  have t := thicken l.dens l.ha l.hb l.hl (fun x hx => (l.generic x hx).1) l.special hi k
  rw [← w] at t
  obtain ⟨Z,iz,Q,y,q,u⟩ := t
  let R : J ⊕ Z → (I → K) → K := Sum.elim (fun j X => l.F X * P j X) Q
  refine ⟨_,inferInstance,R,by rw [Fintype.card_sum,c,y],?_,?_⟩
  · rintro (i|i)
    · exact l.hf.mul (p i)
    · exact q i
  intro f h
  have g (x) (hx : x ∈ U) :
      l.F (D.vec x) * (∑ i, f (.inl i) * P i (D.vec x)) +
        ∑ i, f (.inr i) * Q i (D.vec x) = 0 := by
    simpa only [Fintype.sum_sum_type,R,Sum.elim_inl,Sum.elim_inr,Finset.mul_sum,
      mul_left_comm (l.F (D.vec x))] using h x hx
  have v : ∀ i, f (.inr i) = 0 := by
    apply u (fun i => f (.inr i)) ((l.hc.mul (Form.sum Finset.univ fun i =>
      (p i).scalar (f (.inl i)))).scalar (-1)) (by have := l.deg;omega)
    intro x hx
    rw [eq_neg_of_add_eq_zero_right (g x hx),mul_neg,← mul_assoc,l.eq x hx]
    ring
  have j : ∀ i, f (.inl i) = 0 := by
    apply li (fun i => f (.inl i))
    intro x hx
    have r := g x hx
    simp only [v,zero_mul,Finset.sum_const_zero,add_zero] at r
    exact (mul_eq_zero.mp r).resolve_left (l.generic x hx).2
  exact Sum.rec j v
end Filtered

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Filtered.Layer.step
