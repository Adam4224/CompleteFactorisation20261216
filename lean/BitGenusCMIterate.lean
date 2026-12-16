module

public import BitGenusCMLang

@[expose] public section

/-! Iterating a projective endomorphism and excluding any additional fixed coset. -/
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


theorem Power.iter_hom (P : D.Power s q) (m : ℕ) (x : D.Carrier) :
    (P.iter m).hom x = P.hom^[m] x := by
  induction m with
  | zero => exact Point.ext (Point.normal x)
  | succ m ih =>
    rw [Function.iterate_succ_apply',← ih]
    apply Point.ext
    change norm (P.F^[m+1] (D.vec x)) = norm (P.F (D.vec ((P.iter m).hom x)))
    obtain ⟨c,hc,v⟩ := (P.iter m).repr x
    change D.vec ((P.iter m).hom x) = c • P.F^[m] (D.vec x) at v
    rw [v,P.scale,norm_smul (pow_ne_zero _ hc),Function.iterate_succ_apply']

theorem exhaust {A B : Type} [AddCommGroup A] [AddCommGroup B] (u : A → A)
    (v : B →+ B) (g : A →+ B) (inj : Function.Injective g) (h : ∀ x, v (g x) = g (u x))
    [Finite {x // u x = x}] {c : ℕ} (big : c < 2 * Nat.card {x // u x = x})
    (small : ∀ {X : Type} [Fintype X] {Y : X → B},
      (∀ j, v (Y j) = Y j) → Function.Injective Y → Fintype.card X ≤ c)
    {y : B} (hy : v y = y) : ∃ x, u x = x ∧ g x = y := by
  suffices ∃ x, g x = y by
    obtain ⟨x,rfl⟩ := this
    exact ⟨x,inj ((h x).symm.trans hy),rfl⟩
  by_contra! ne
  let T := {x // u x = x}
  let : Fintype T := Fintype.ofFinite _
  let Y := fun p : Bool × T => g p.2.val + if p.1 then y else 0
  have fix (j) : v (Y j) = Y j := by
    rcases j with ⟨i,x⟩
    cases i <;> simp [Y,h,hy,x.property]
  have dis (x z : T) : g x.val ≠ g z.val + y := by
    intro e
    exact ne (x.val-z.val) (by rw [map_sub,e,add_sub_cancel_left])
  have li : Function.Injective Y := by
    rintro ⟨i,x⟩ ⟨j,z⟩ e
    cases i <;> cases j <;> simp [Y] at e ⊢
    · exact Subtype.ext (inj e)
    · exact dis _ _ e
    · exact dis _ _ e.symm
    · exact Subtype.ext (inj e)
  have r := small fix li
  rw [Fintype.card_prod,Fintype.card_bool,← Nat.card_eq_fintype_card] at r
  exact (not_lt_of_ge r) big
end Model

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Model.exhaust
