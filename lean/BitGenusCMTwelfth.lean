module

public import BitGenusCMTripleChart

@[expose] public section

/-! A local equation of order twelve along a translate, with all auxiliary factors invertible at the selected points. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K] [AddCommGroup G]

namespace Model
variable {W : G → I → K} {D : Model W} {q : ℕ} {s : G →+ G}

variable {F H L : (I → K) → K} {d : ℕ} {Z : Type}


variable {t : G} {x : Z → G}

structure Twelfth (D : Model W) (F : (I → K) → K) (t : G) (x : Z → G) where
  A : (I → K) → K
  B : (I → K) → K
  C : (I → K) → K
  P : (I → K) → K
  L : (I → K) → K
  ha : Form 28 A
  hb : Form 2 B
  hc : Form 8 C
  hp : Form 4 P
  hl : Form 2 L
  eq : ∀ y, A (D.vec y) * P (D.vec y) = B (D.vec y)^12 * C (D.vec y)
  shift : ∀ y, A (D.vec y) ≠ 0 → C (D.vec y) ≠ 0 →
    (P (D.vec y) = 0 ↔ F (D.vec (y+D.param t)) = 0)
  units : ∀ i, A (W (x i)) ≠ 0 ∧ C (W (x i)) ≠ 0 ∧ L (W (x i)) ≠ 0

theorem twelfth (h : Form 1 F) (k : Triple D F t x)
    (z : FourthRoot W F (fun i => x i+t)) : Nonempty (Twelfth D F t x) := by
  refine ⟨⟨_,_,_,_,_,((z.ha.comp k.ha).pow 3).mul k.hq,z.hb.comp k.ha,
    ((z.hc.comp k.ha).pow 3).mul k.hj,k.hp,z.hc.comp k.ha,?_,?_,?_⟩⟩
  · intro y
    have e := transfer (z.ha.mul h) ((z.hb.pow 4).mul z.hc) z.eq
      (X := k.A (D.vec y)) (by obtain ⟨a,g⟩ := k.shift y; rw [g]; exact (D.vcone _).smul _)
    rw [mul_assoc,mul_comm (k.Q _),k.eq _ (D.vcone y),← mul_assoc,← mul_pow,e]
    ring
  · intro y a c
    obtain ⟨b,g⟩ := k.shift y
    have nz := left_ne_zero_of_mul a
    have q := right_ne_zero_of_mul a
    have j := right_ne_zero_of_mul c
    have nb : b ≠ 0 := by
      intro e
      apply nz
      rw [g,z.ha.scale,e]
      simp
    have r := k.eq _ (D.vcone y)
    rw [g,h.scale] at r
    exact (mul_eq_zero_iff_right q).symm.trans (by
      rw [r,mul_eq_zero_iff_right j,pow_eq_zero_iff (by decide : 3 ≠ 0),
        mul_eq_zero_iff_left (pow_ne_zero _ nb)])
  · intro i
    obtain ⟨q,j,b,u,e⟩ := k.units i
    obtain ⟨l,w⟩ := z.unit i
    simp only [e,z.ha.scale,z.hc.scale]
    exact ⟨mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ u) l)) q,
      mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ u) w)) j,
      mul_ne_zero (pow_ne_zero _ u) w⟩
end Model

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Model.twelfth
