module

public import BitGenusThetaAligned

@[expose] public section

/-! An ordinate with a single choice of sign across the two patches. -/
noncomputable section
namespace BitGenusTheta
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500
variable {X k K : Type} [Field k] [Field K]
open BitGenusThetaSections

namespace Display
variable {j : k →+* K} {P : k → K} (D : Display X j P)

structure ModelY (a b : k) (y : X → K) : Prop where
  odd : ∀ z, y (D.i z) = -y z
  square : ∀ z, y z ^ 2 = branchValue P (D.q z)
  first : D.Sheet a (fun z => y z * linearValue j a (D.q z))
  second : D.Sheet b (fun z => y z * linearValue j b (D.q z))

theorem modelY {a b : k} (ha : P a ≠ 0) (hb : P b ≠ 0) (ab : a ≠ b) :
    ∃ y, D.ModelY a b y := by
  obtain ⟨f,g,m,n,e⟩ := D.aligned ha hb ab
  let A := fun z => linearValue j a (D.q z)
  let B := fun z => linearValue j b (D.q z)
  let y := fun z => if A z = 0 then g z / B z else f z / A z
  have nb (z : X) (h : A z = 0) : B z ≠ 0 := by
    intro k
    unfold A at h
    unfold B at k
    cases t : D.q z <;> simp only [t,linearValue,map_eq_zero_iff j j.injective,sub_eq_zero] at h k
    all_goals exact ab (h.symm.trans k)
  have fa (z) : f z = y z * A z := by
    unfold y
    split
    · next hz =>
      rw [hz,mul_zero]
      exact eq_zero_of_pow_eq_zero (n := 2) ((m.square z).trans (by change branchValue P (D.q z) * A z ^ 2 = 0;simp [hz]))
    · next hz => exact (div_mul_cancel₀ _ hz).symm
  have gb (z) : g z = y z * B z := by
    unfold y
    split
    · next hz => exact (div_mul_cancel₀ _ (nb z hz)).symm
    · next hz =>
      apply mul_right_cancel₀ hz
      rw [mul_right_comm,div_mul_cancel₀ _ hz]
      exact (e z).symm
  refine ⟨y,?_,?_,funext fa ▸ m,funext gb ▸ n⟩
  · intro z
    have s : A (D.i z) = A z := by unfold A;rw [D.same]
    have t : B (D.i z) = B z := by unfold B;rw [D.same]
    simp only [y,s,t,m.mem.2,n.mem.2,neg_div]
    split <;> rfl
  intro z
  unfold y
  split
  · next h => rw [div_pow,n.square,mul_div_cancel_right₀ _ (pow_ne_zero _ (nb z h))]
  · next h => rw [div_pow,m.square,mul_div_cancel_right₀ _ (pow_ne_zero _ h)]

variable {D} {a b : k} {y : X → K}

theorem ModelY.inj (h : D.ModelY a b y) {u v : X} (e : D.q v = D.q u) (f : y v = y u) :
    v = u := by
  rcases (D.fibers u v).mp e with h'|rfl
  · exact h'
  apply (D.ram _).mpr
  have z : y u = -y u := f.symm.trans (h.odd u)
  have r := (mul_eq_zero.mp ((two_mul _).trans (eq_neg_iff_add_eq_zero.mp z))).resolve_left D.two
  rw [← h.square,r];simp

theorem ModelY.match_point {Z : Type} {E : Display Z j P} {w : Z → K} (h : D.ModelY a b y)
    (l : E.ModelY a b w) (x : X) : ∃ v, E.q v = D.q x ∧ w v = y x := by
  obtain ⟨t,ht⟩ := E.onto (D.q x)
  have sq : w t ^ 2 = y x ^ 2 := by rw [l.square,h.square,ht]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
  · exact ⟨t,ht,e⟩
  exact ⟨E.i t,(E.same t).trans ht,by rw [l.odd,e,neg_neg]⟩

end Display
end BitGenusTheta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Display.modelY
