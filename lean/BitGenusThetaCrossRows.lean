module

public import BitGenusThetaEvaluation

@[expose] public section

/-! The quotient of two theta evaluations has a row cross ratio
depending only on the sum of two generic columns. -/
noncomputable section
namespace BitGenusTheta.Theta
open BitGenusPeriodic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {G : Type} [AddCommGroup G] (T : Theta G)
variable {H K : Type} [AddCommGroup H] [Field K] (q : H →+ G)
variable (W : Submodule K (T.S → K)) (f g : H → K)

def crossRow (R : H → K) (x y a : H) := R (y-a) / R (x-a)

variable {T q W f g} {a b c d x y : H} {z w : T.S}
namespace Evaluation
variable (E : T.Evaluation q W f) (E' : T.Evaluation q W g)
include E E'

theorem quotient_ne (hx : q x = z.val) (l : z.val ∉ T.axis (q a)) : (g/f) (x-a) ≠ 0 :=
  div_ne_zero (mt (E'.axis hx a).mp l) (mt (E.axis hx a).mp l)

theorem cross_ne (hx : q x = z.val) (hy : q y = w.val)
    (l : z.val ∉ T.axis (q a)) (r : w.val ∉ T.axis (q a)) :
    crossRow (g/f) x y a ≠ 0 :=
  div_ne_zero (E.quotient_ne E' hy r) (E.quotient_ne E' hx l)

theorem cross_product (sys : T.System W) (sur : Function.Surjective q)
    (hx : q x = z.val) (hy : q y = w.val)
    (h : T.Anchor z w (q a) (q b) (q c) (q d)) (sum : a+b+c+d = 0) :
    crossRow (g/f) x y a * crossRow (g/f) x y b * crossRow (g/f) x y c * crossRow (g/f) x y d =
      (E'.wt y / E.wt y) / (E'.wt x / E.wt x) := by
  obtain ⟨t,k⟩ := E.proportional E' sys sur hx hy h sum
  obtain ⟨u,v⟩ := E.off hx hy h
  have nt : t ≠ 0 := by
    have m := (E'.off hx hy h).1
    have p := k x z hx u
    have b : fourValue (g/f) a b c d x ≠ 0 := by
      simp only [fourValue,Pi.div_apply,div_mul_div_comm]
      exact div_ne_zero m u
    rw [p] at b
    exact right_ne_zero_of_mul b
  simp only [crossRow,div_mul_div_comm]
  exact (congrArg₂ (· / ·) (k y w hy v) (k x z hx u)).trans (mul_div_mul_right _ _ nt)

theorem cross_equal (sys : T.System W) (sur : Function.Surjective q)
    (hx : q x = z.val) (hy : q y = w.val)
    (h : T.CleanAt z w (q a) (q b)) (k : T.CleanAt z w (q c) (q d))
    (eq : a+b = c+d) :
    crossRow (g/f) x y a * crossRow (g/f) x y b =
      crossRow (g/f) x y c * crossRow (g/f) x y d := by
  obtain ⟨u,v,m,t,l⟩ := common_pad sys.finite h k
  obtain ⟨s,rfl⟩ := sur u
  let j := -(a+b+s)
  have e : q j = v := by
    rw [show q j = _ from map_neg q (a+b+s),map_add,map_add]
    exact neg_eq_of_add_eq_zero_right m
  rw [← e] at t l
  obtain ⟨i,b,p,r⟩ := t.clear
  apply mul_right_cancel₀ (E.cross_ne E' hx hy i p)
  apply mul_right_cancel₀ (E.cross_ne E' hx hy b r)
  rw [E.cross_product E' sys sur hx hy t (add_neg_cancel _),
    E.cross_product E' sys sur hx hy l (by rw [← eq];exact add_neg_cancel _)]

end Evaluation
end BitGenusTheta.Theta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Theta.Evaluation.cross_equal
