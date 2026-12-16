module

public import BitGenusCMPencilCancel

@[expose] public section

/-! One linear combination avoids a prescribed finite collection of zero tests. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Rect
variable {X K : Type} [Field K]  {n m i j : ℕ}

variable {I G : Type} [AddCommGroup G] {W : G → I → K} {D : Model W}
variable {d e : ℕ} {Y : X → D.Carrier}

variable {Z P : X → D.Carrier}


theorem simultaneous [Infinite K] (P : (X → K) → Prop)
    (zero : P 0) (step : ∀ u v, P u → P v → ∀ a : K, P (u+a • v)) (s : Finset X)
    (each : ∀ x ∈ s, ∃ v, P v ∧ v x ≠ 0) : ∃ u, P u ∧ ∀ x ∈ s, u x ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,zero,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨u,h,g⟩ := ih (fun y hy => each y (Finset.mem_insert_of_mem hy))
    obtain ⟨v,b,c⟩ := each x (Finset.mem_insert_self _ _)
    obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset ((insert x s).image (fun y => -u y / v y))
    refine ⟨_,step u v h b a,fun y hy e => ?_⟩
    change u y + a * v y = 0 at e
    by_cases z : v y = 0
    · rcases Finset.mem_insert.mp hy with rfl|i
      · exact c z
      exact g _ i (by simpa [z] using e)
    exact ha (Finset.mem_image.mpr ⟨y,hy,((eq_div_iff z).mpr (eq_neg_of_add_eq_zero_right e)).symm⟩)

theorem separating [Infinite K] (s : Finset D.Carrier) :
    ∃ A B, Form 1 A ∧ Form 1 B ∧ (∀ x ∈ s, B (D.vec x) ≠ 0) ∧
    Set.InjOn (fun x => A (D.vec x)/B (D.vec x)) (↑s : Set D.Carrier) := by
  obtain ⟨B,b,k⟩ := Model.avoid s
  let U := (s ×ˢ s).filter fun p => p.1 ≠ p.2
  let v := fun A : (I → K) → K => fun p : D.Carrier × D.Carrier =>
    A (D.vec p.1)/B (D.vec p.1) - A (D.vec p.2)/B (D.vec p.2)
  let P := fun f => ∃ A, Form 1 A ∧ v A = f
  have z : P 0 := ⟨_,.zero _,by ext; simp [v]⟩
  have h : ∀ u w, P u → P w → ∀ a : K, P (u+a • w) := by
    rintro _ _ ⟨A,t,rfl⟩ ⟨C,g,rfl⟩ a
    refine ⟨_,t.add (g.scalar a),?_⟩
    funext i
    simp only [v,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
  have l : ∀ x ∈ U, ∃ f, P f ∧ f x ≠ 0 := by
    rintro ⟨x,y⟩ t
    obtain ⟨g,e⟩ := Finset.mem_filter.mp t
    obtain ⟨A,r,m,n⟩ := Model.separate x y
    refine ⟨v A,⟨A,r,rfl⟩,?_⟩
    simp [v,m,n e,k _ (Finset.mem_product.mp g).1]
  obtain ⟨_,⟨A,a,rfl⟩,w⟩ := simultaneous P z h U l
  exact ⟨A,B,a,b,k,fun x hx y hy e => by
    by_contra ne
    exact w (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,ne⟩) (sub_eq_zero.mpr e)⟩
end Rect
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Rect.separating
