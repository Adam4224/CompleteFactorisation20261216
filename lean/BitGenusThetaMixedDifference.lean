module

public import BitGenusThetaCrossRows

@[expose] public section

/-! Constancy of the second multiplicative differences away from
a finite union of exceptional sets. -/
noncomputable section
namespace BitGenusTheta.Theta
open BitGenusPeriodic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {G : Type} [AddCommGroup G] (T : Theta G)
variable {H K : Type} [AddCommGroup H] [Field K] (q : H →+ G)
variable (W : Submodule K (T.S → K)) (f g : H → K)

def variation (R : H → K) (h x : H) := R (x+h)/R x

def Usually (P : H → Prop) := T.Typical (fun a => ∀ x, q x = a → P x)

variable {T q W f g} {a b c d x y : H} {z w : T.S}
namespace Evaluation
variable (E : T.Evaluation q W f) (E' : T.Evaluation q W g)
include E E'

theorem column_change (sys : T.System W) (sur : Function.Surjective q)
    (rich : T.Rich) (hx : q x = z.val) (hy : q y = w.val) (k : H) :
    ∃ t : K, t ≠ 0 ∧ T.Usually q (fun a =>
      crossRow (g/f) x y (a-k) / crossRow (g/f) x y a = t) := by
  have u := T.typical_clear z w
  obtain ⟨p,v,l⟩ := (u.both (u.shift (-(q k)))).some rich
  obtain ⟨b,rfl⟩ := sur p
  rw [add_comm,← sub_eq_add_neg,← map_sub] at l
  have nb := E.cross_ne E' hx hy v.off.1 v.off.2
  have nk := E.cross_ne E' hx hy l.off.1 l.off.2
  refine ⟨_,div_ne_zero nk nb,?_⟩
  have good := (T.typical_clean_at z w l).both ((T.typical_clean_at z w v).shift (-(q k)))
  refine good.mono ?_
  rintro _ ⟨h,j⟩ a rfl
  rw [add_comm,← sub_eq_add_neg,← map_sub] at j
  have n := E.cross_ne E' hx hy h.2.1.off.1 h.2.1.off.2
  rw [div_eq_div_iff n nb,mul_comm _ (crossRow _ _ _ b)]
  exact E.cross_equal E' sys sur hx hy j h (by abel)

theorem mixed (sys : T.System W) (sur : Function.Surjective q)
    (rich : T.Rich) (h k : H) :
    ∃ t : K, t ≠ 0 ∧ T.Usually q (fun a => variation (variation (g/f) h) k a = t) := by
  obtain ⟨⟨w,r⟩,p⟩ := T.onto (q h)
  let z := T.flip r
  obtain ⟨x,hx⟩ := sur z.val
  have hy : q (x+h) = w.val := by
    rw [map_add,hx,← p]
    change T.c-r.val + (w.val+r.val-T.c) = w.val
    abel
  obtain ⟨t,n,j⟩ := E.column_change E' sys sur rich hx hy k
  refine ⟨t,n,?_⟩
  unfold Usually at j ⊢
  refine ((j.shift (q x)).negate).mono ?_
  intro u hu v hv
  have e := hu (x-v) (by rw [map_sub,hv,sub_eq_add_neg])
  simp only [crossRow,sub_sub_cancel] at e
  rw [show x+h-(x-v-k) = v+k+h by abel,show x-(x-v-k) = v+k by abel,
    show x+h-(x-v) = v+h by abel] at e
  exact e
end Evaluation
end BitGenusTheta.Theta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Theta.Evaluation.mixed
