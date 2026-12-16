module

public import BitGenusCMFixedSlope

@[expose] public section

/-! Clearing both denominators in a rectangle of rational functions. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Rect
variable {X K : Type} [Field K] (r s : X → K) {n m i j : ℕ}

variable {I G : Type} [AddCommGroup G] {W : G → I → K} {D : Model W}
variable {d e : ℕ} {Y : X → D.Carrier}


def Ratio (D : Model W) (Y : X → D.Carrier) (r : X → K) (d : ℕ) :=
  ∃ A B, Form d A ∧ Form d B ∧ ∀ x, B (D.vec (Y x)) ≠ 0 ∧ A (D.vec (Y x)) = r x * B (D.vec (Y x))

def Degree (D : Model W) (Y : X → D.Carrier) (d : ℕ) (f : X → K) :=
  ∃ A, Form d A ∧ ∀ x, A (D.vec (Y x)) = f x

variable {r s}
theorem ratio_box (a : Ratio D Y r d) (b : Ratio D Y s e) (n m) :
    ∃ w : X → K, (∀ x, w x ≠ 0) ∧ ∀ f ∈ B r s n m, Degree D Y (d*n+e*m) (f*w) := by
  obtain ⟨A,P,u,v,h⟩ := a
  obtain ⟨C,Q,g,l,t⟩ := b
  refine ⟨fun x => P (D.vec (Y x)) ^ n * Q (D.vec (Y x)) ^ m,
    fun x => mul_ne_zero (pow_ne_zero _ (h x).1) (pow_ne_zero _ (t x).1),?_⟩
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨i,j⟩,rfl⟩ := hf
    have a : d*i.val+d*(n-i.val) = d*n := by rw [← Nat.mul_add,Nat.add_sub_of_le (by omega)]
    have c : e*j.val+e*(m-j.val) = e*m := by rw [← Nat.mul_add,Nat.add_sub_of_le (by omega)]
    have p := ((u.pow i.val).mul (v.pow (n-i.val))).mul ((g.pow j.val).mul (l.pow (m-j.val)))
    rw [a,c] at p
    refine ⟨_,p,fun x => ?_⟩
    simp only [Pi.mul_apply,Pi.pow_apply,(h x).2,(t x).2,mul_pow,mul_assoc]
    rw [← pow_add,Nat.add_sub_of_le (by omega),← mul_assoc (P _ ^ i.val),← pow_add,
      Nat.add_sub_of_le (by omega)]
    ring
  | zero => exact ⟨_,.zero _,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨_,p,hp⟩ := ha
    obtain ⟨_,q,hq⟩ := hb
    exact ⟨_,p.add q,fun x => by rw [hp,hq,add_mul];rfl⟩
  | smul c f _ e =>
    obtain ⟨_,p,hp⟩ := e
    exact ⟨_,p.scalar c,fun x => by simp [hp,mul_assoc]⟩
end Rect
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Rect.ratio_box
