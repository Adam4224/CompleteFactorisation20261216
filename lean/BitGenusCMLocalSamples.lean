module

public import BitGenusCMLocalMaps
public import BitGenusCMGenericScalar

@[expose] public section

/-! A single expression for a projective map on any prescribed finite sample. -/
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


theorem Local.samples [Infinite K] (p : Local D Y Z) (s : Finset X) :
    ∃ d, ∃ A : (I → K) → I → K, (∀ i, Form d (fun V => A V i)) ∧
      ∃ u : X → K, (∀ x ∈ s, u x ≠ 0) ∧ ∀ x, A (D.vec (Y x)) = u x • D.vec (Z x) := by
  obtain ⟨d,h⟩ := p
  let P (u : X → K) := ∃ A : (I → K) → I → K, (∀ i, Form d (fun V => A V i)) ∧
    ∀ x, A (D.vec (Y x)) = u x • D.vec (Z x)
  have z : P 0 := ⟨fun _ => 0,fun _ => .zero _,by simp⟩
  have step : ∀ u v, P u → P v → ∀ a : K, P (u+a • v) := by
    rintro u v ⟨A,b,c⟩ ⟨B,g,t⟩ a
    refine ⟨fun X => A X + a • B X,fun i => (b i).add ((g i).scalar a),fun x => ?_⟩
    simp [c,t,add_smul,smul_smul]
  obtain ⟨u,⟨A,b,c⟩,m⟩ := simultaneous P z step s (fun x _ => by
    obtain ⟨F,t,v,g,l⟩ := h x;exact ⟨v,⟨F,t,l⟩,g⟩)
  exact ⟨d,A,b,u,m,c⟩

def quot (D : Model W) (A B : (I → K) → K) (x : D.Carrier) := A (D.vec x)/B (D.vec x)

theorem plain {A B} (a : Form 1 A) (b : Form 1 B) (nz : ∀ x, B (D.vec (Y x)) ≠ 0) :
    Ratio D Y (fun x => quot D A B (Y x)) 1 :=
  ⟨_,_,a,b,fun x => ⟨nz x,(div_mul_cancel₀ _ (nz x)).symm⟩⟩

theorem pull {A B} (a : Form 1 A) (b : Form 1 B) (nz : ∀ x, B (D.vec (Z x)) ≠ 0)
    {P : (I → K) → I → K} (p : ∀ i, Form d (fun V => P V i))
    (v : ∀ x, ∃ u : K, u ≠ 0 ∧ P (D.vec (Y x)) = u • D.vec (Z x)) :
    Ratio D Y (fun x => quot D A B (Z x)) (d*1) := by
  refine ⟨_,_,a.comp p,b.comp p,fun x => ?_⟩
  obtain ⟨u,h,e⟩ := v x
  dsimp only [quot]
  rw [e,a.scale,b.scale,pow_one]
  exact ⟨mul_ne_zero h (nz x),by rw [mul_left_comm,div_mul_cancel₀ _ (nz x)]⟩
end Rect
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Rect.pull
