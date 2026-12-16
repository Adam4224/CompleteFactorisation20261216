module

public import ConcretePrivateMultiplier
public import PrivateRepresentative

@[expose] public section

/-! Astra 6.2. The quotient of the computed conjugate numerator and
oriented determinant is a local unit carrying the actual input ideal
to its computed endpoint. -/
noncomputable section
namespace ConcreteLocalizedMultiplier
open PrivateLocalization PrivateRepresentative ConcretePrivateMultiplier
open scoped nonZeroDivisors

private theorem asIdeal {R A : Type} [CommRing R] [IsDomain R] [CommRing A] [Nontrivial A]
    (e : R→+*A) (x : R) (ux : IsUnit (e x)) :
    (principal e (integralUnit e x ux):frac R)=↑(Ideal.span {x}) := by
  rw [principalVal,integralVal,fractionIntegral,FractionalIdeal.coeIdeal_span_singleton]

theorem ratio {R A : Type} [CommRing R] [IsDomain R] [CommRing A] [Nontrivial A]
    (e : R→+*A) (x b : R) (ux : IsUnit (e x)) (ub : IsUnit (e b))
    (L J : FI R) (li ji : Ideal R) (rL : (L:frac R)=↑li) (rJ : (J:frac R)=↑ji)
    (eq : Ideal.span {x}*li=Ideal.span {b}*ji) :
    let g:=integralUnit e x ux/integralUnit e b ub
    principal e g*L=J ∧ observe e (g:Local e)*e b=e x := by
  intro g
  have clear : principal e (integralUnit e x ux)*L=principal e (integralUnit e b ub)*J := by
    apply Units.ext
    simp only [Units.val_mul,asIdeal,rL,rJ,←FractionalIdeal.coeIdeal_mul,eq]
  have cancel : (g:Local e)*algebraMap R (Local e) b=algebraMap R (Local e) x := by
    rw [←integralVal e b ub,←Units.val_mul,div_mul_cancel,integralVal]
  constructor
  · apply mul_left_cancel (a:=principal e (integralUnit e b ub))
    change principal e (integralUnit e b ub)*(principal e (integralUnit e x ux/integralUnit e b ub)*L)=_
    rw [map_div]
    calc
      _ = (principal e (integralUnit e x ux))*L := by
        rw [←mul_assoc,mul_comm (principal e (integralUnit e b ub)) (_ / _),div_mul_cancel]
      _ = _ := clear
  · simpa only [map_mul,observeIntegral] using congrArg (observe e) cancel

theorem oriented {d : ℤ} [IsDomain (Zsqrtd d)] {A : Type} [CommRing A] [Nontrivial A]
    (e : Zsqrtd d→+*A) (z w : Zsqrtd d) (hn : index z w∣norm z) (ht : index z w∣dot z w)
    (ub : IsUnit (e (index z w:Zsqrtd d))) (ua : IsUnit (e (leading z w:Zsqrtd d)))
    (L J : FI (Zsqrtd d)) (rL : (L:frac (Zsqrtd d))=↑(pair z w))
    (rJ : (J:frac (Zsqrtd d))=↑(pair (leading z w:Zsqrtd d) (QuadraticIdeals.shift d (middle z w)))) :
    ∃ux : IsUnit (e (star z)),let g:=integralUnit e (star z) ux/integralUnit e (index z w:Zsqrtd d) ub
    principal e g*L=J ∧ observe e (g:Local e)*e (index z w:Zsqrtd d)=e (star z) := by
  have prod : (index z w)*(leading z w)=norm z:=by rw [leading,mul_comm,Int.ediv_mul_cancel hn]
  have both : IsUnit (e (star z)*e z) := by
    rw [←map_mul,(conjugateProducts z w).1,←prod,Int.cast_mul,map_mul]
    exact ub.mul ua
  have ux:=isUnit_of_mul_isUnit_left both
  exact ⟨ux,ratio e _ _ ux ub L J _ _ rL rJ (ConcretePrivateMultiplier.exact z w hn ht)⟩
end ConcreteLocalizedMultiplier
set_option linter.hashCommand false in
#print axioms ConcreteLocalizedMultiplier.oriented
