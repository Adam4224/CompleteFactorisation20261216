module

public import BitGenusCMPencilRank

@[expose] public section

/-! On an irreducible locus, distinct pencils give cancellation along the diagonal. -/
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


open HomRing
variable {r s}
theorem cancellation (c : Curve D (Set.range Y))
    (a : Ratio D Y r d) (b : Ratio D Y s e) {x} (ne : r x ≠ s x) : Cancel r s := by
  have q : r-s ∈ B r s 1 1 := by
    exact Submodule.sub_mem _ (by simpa using mon r s (le_refl 1) (Nat.zero_le 1))
      (by simpa using mon r s (Nat.zero_le 1) (le_refl 1))
  obtain ⟨u,h,t⟩ := ratio_box a b 1 1
  obtain ⟨P,p,w⟩ := t _ q
  have v : P (D.vec (Y x)) ≠ 0 := by rw [w];exact mul_ne_zero (sub_ne_zero.mpr ne) (h _)
  intro n f l g
  obtain ⟨z,k,j⟩ := ratio_box a b n n
  obtain ⟨Q,y,r⟩ := j _ l
  funext i
  by_contra m
  have o : Q (D.vec (Y i)) ≠ 0 := by rw [r]; exact mul_ne_zero m (k _)
  apply c.1
  apply ((c.2 p _ ⟨x,rfl⟩ v).union (c.2 y _ ⟨i,rfl⟩ o)).subset
  rintro _ ⟨a,rfl⟩
  rcases mul_eq_zero.mp (show _ * _ = (0:K) from congrFun g a) with m|m
  · exact .inl ⟨⟨a,rfl⟩,by rw [w,Pi.mul_apply,m,zero_mul]⟩
  · exact .inr ⟨⟨a,rfl⟩,by rw [r,Pi.mul_apply,m,zero_mul]⟩

theorem fixed_bound [Infinite K] (g : D.Regular) (bd : Bounded W) {F} (p : Form 1 F)
    {z} (nz : F (W z) ≠ 0) (c : Curve D (Set.range Y)) {Z : X → D.Carrier}
    (sub : ∀ x, F (D.vec (Y x)) = 0) (tz : ∀ x, F (D.vec (Z x)) = 0)
    (a : Ratio D Y r 1) (b : Ratio D Y s d)
    (u : Ratio D Z r e) (v : Ratio D Z s 1)
    {y} (ne : r y ≠ s y) {k} (x : Fin k → X)
    (inj : Function.Injective (r ∘ x)) (eq : ∀ i, r (x i) = s (x i)) : k ≤ 2048 := by
  apply bound r s (cancellation c a b ne) x inj eq (c := 1024) (d := d+e)
  · intro n m
    apply (size g bd p nz sub a b n m).trans
    simp only [one_mul,Nat.add_mul];omega
  intro n m
  apply (size g bd p nz tz u v n m).trans
  simp only [one_mul,Nat.add_mul]; omega
end Rect
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Rect.fixed_bound
