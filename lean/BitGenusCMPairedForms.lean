module

public import BitGenusCMQuartets

@[expose] public section

/-! Products of equal-degree forms in two vectors depend homogeneously on their pairwise products. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K]

variable {W : G → I → K} {d e : ℕ} {f g : G → K}


theorem Form.constant {n : ℕ} {P : (I → K) → K} (h : Form n P) (e : n = 0) :
    ∃ a, ∀ x, P x = a := by
  induction h with
  | zero => exact ⟨_,fun _ => rfl⟩
  | const => exact ⟨_,fun _ => rfl⟩
  | add _ _ u v =>
    obtain ⟨a,t⟩ := u e
    obtain ⟨b,w⟩ := v e
    exact ⟨a+b,fun x => congrArg₂ (· + ·) (t x) (w x)⟩
  | step => omega

theorem Rep.paired {A B : G → I → K}
    (h : ∀ i j, Rep W e (fun x => A x i * B x j))
    {P Q : (I → K) → K} (u : Form d P) (v : Form d Q) :
    Rep W (e*d) (fun x => P (A x) * Q (B x)) := by
  induction d generalizing P Q with
  | zero =>
    obtain ⟨a,t⟩ := u.constant rfl
    obtain ⟨b,w⟩ := v.constant rfl
    simp only [t,w,Nat.mul_zero]
    exact .const _ _
  | succ d ih =>
    rw [Nat.mul_succ]
    refine Rep.peel u rfl A (fun x => Q (B x)) _ (fun i R r => ?_)
    simp_rw [mul_comm (_ * _) (Q _)]
    refine Rep.peel v rfl B _ _ (fun j S s => ?_)
    convert (ih r s).mul (h i j) using 1
    funext x; ring

namespace Model
variable [AddCommGroup G] {D : Model W} (r : D.Regular)
include r
theorem Regular.pair (t : G) (i j : I) :
    Rep W 2 (fun x => W (x+t) i * W (x-t) j) :=
  ⟨_,r.column (A := id) (B := fun _ => W t) (fun k => Form.coord k)
    (fun _ => Form.const _) i j,fun x => (r.formula x t i j).symm⟩

theorem Regular.balanced (a b c : G) {U V P Q : (I → K) → K}
    (u : Form 1 U) (v : Form 1 V) (p : Form 1 P) (q : Form 1 Q) :
    Rep W 4 (fun x =>
      (U (W (x+a+b)) * V (W (x+a-b))) * (P (W (x-a+c)) * Q (W (x-a-c)))) := by
  obtain ⟨S,s,z⟩ := Rep.paired (A := fun x => W (x+b)) (B := fun x => W (x-b)) (r.pair b) u v
  obtain ⟨T,t,w⟩ := Rep.paired (A := fun x => W (x+c)) (B := fun x => W (x-c)) (r.pair c) p q
  simp_rw [z,w]
  exact Rep.paired (A := fun x => W (x+a)) (B := fun x => W (x-a)) (r.pair a) s t
end Model

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Model.Regular.balanced
