module

public import BitGenusCMTriple
public import BitGenusCMProjectiveFrobenius

@[expose] public section

/-! Polynomial degree bookkeeping for the addition law, inversion, and powers. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K] [AddCommGroup G]

variable {W : G → I → K} {D : Model W} {d : ℕ} {f g : (I → K) → K}


theorem Rep.form {d : ℕ} {F : (I → K) → K}
    (h : Rep (fun X => X) d F) : Form d F := by
  obtain ⟨P,a,e⟩ := h
  exact (funext e).symm ▸ a

theorem Form.rep {d : ℕ} {F : (I → K) → K} (h : Form d F) :
    Rep (fun X => X) d F := ⟨F,h,fun _ => rfl⟩

theorem Form.sum {d : ℕ} {J : Type} (s : Finset J) {F : J → (I → K) → K}
    (h : ∀ i, Form d (F i)) : Form d (fun X => ∑ i ∈ s, F i X) :=
  (Rep.sum s (fun i => (h i).rep)).form

theorem Form.product {d : ℕ} {J : Type} (s : Finset J) {F : J → (I → K) → K}
    (h : ∀ i, Form d (F i)) : Form (s.card*d) (fun X => ∏ i ∈ s, F i X) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.card_empty,zero_mul,Finset.prod_empty]; exact .const _
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha,Nat.succ_mul,add_comm]
    simpa only [Finset.prod_insert ha] using (h a).mul ih

namespace Model

structure Regular {W : G → I → K} (D : Model W) : Prop where
  dom : Domain W
  column : ∀ {d e : ℕ} {A B : (I → K) → I → K},
    (∀ i, Form d (fun X => A X i)) → (∀ i, Form e (fun X => B X i)) →
    ∀ i j, Form (d+d+(e+e)) (fun X => D.col j (A X) (B X) i)
  rev : ∀ i, Form 1 (fun X => D.rev X i)
  formula : ∀ x y i j, D.col j (W x) (W y) i = W (x+y) i * W (x-y) j

theorem Power.iter_form {W : G → I → K} {D : Model W} {q : ℕ} {s : G →+ G}
    (P : D.Power s q) (h : ∀ i, Form q (fun X => P.F X i)) (m : ℕ) :
    ∀ i, Form (q^m) (fun X => (P.iter m).F X i) := by
  change ∀ i, Form (q^m) (fun X => (P.F^[m] X) i)
  induction m with
  | zero => exact fun i => Form.coord i
  | succ m ih =>
    rw [pow_succ,Function.iterate_succ']
    exact fun i => (h i).comp (P := P.F^[m]) ih
end Model

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Model.Power.iter_form
