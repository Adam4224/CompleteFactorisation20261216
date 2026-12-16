module

public import BitGenusCMProperIntersection

@[expose] public section

/-! The actual theta hyperplane, its fourth roots and the sharp square-level bound. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

variable {f g : Fn L O} {N : L.Normalized O} {v x : V}

namespace Normalized
variable (N : L.Normalized O)


open Projective
variable {N}
namespace Frame
variable (T : N.Frame)

include T in
theorem theta_form : ∃ F, Form 1 F ∧ ∀ x, F (N.coord x) = N.valQ x ^ 4 := by
  obtain ⟨F,u,v⟩ := T.quartet 0
  exact ⟨F,u,fun x => by rw [← v];simp;ring⟩

def thetaForm := T.theta_form.choose

theorem linear : Form 1 T.thetaForm := T.theta_form.choose_spec.1
theorem theta_eval (x) : T.thetaForm (N.coord x) = N.valQ x ^ 4 := T.theta_form.choose_spec.2 x

include T in
theorem outside : ∃ y, T.thetaForm (N.coord y) ≠ 0 := by
  obtain ⟨z,hz,e⟩ := N.value_unit
  refine ⟨⟨z,(L.rational_iff _).mpr ⟨2,by decide,hz⟩⟩,?_⟩
  rw [T.theta_eval,valQ,e,one_pow]
  exact one_ne_zero

theorem root {Z : Type} [Fintype Z] (x : Z → Q L) :
    Nonempty (Model.FourthRoot N.coord T.thetaForm x) := by
  let := residue_closed O
  obtain ⟨y,h⟩ := T.outside
  refine Model.fourth T.regular T.linear h x (fun z => ⟨mid (-z),by rw [twice_mid,neg_neg]⟩)
    (fun a => ?_)
  obtain ⟨B,u,v⟩ := T.quartet a
  refine ⟨B,u,fun z => ?_⟩
  rw [← v,T.theta_eval,T.theta_eval,T.theta_eval]
  ring

include T in
theorem limit (m) (r : Model.Rank N.coord 1024 m) : m ≤ 64^4 := by
  obtain ⟨Z,inst,H,card,g,li⟩ := r
  have gr (i) : L.Grade O (64^2) (H i) := by
    obtain ⟨P,u,v⟩ := g i
    rw [funext v]
    exact T.grade_form u
  have e : O.valuation ((64:ℕ):ℂ) = 1 := by
    rw [show 64 = 2^6 by decide,Nat.cast_pow,Nat.cast_ofNat,map_pow,T.two,one_pow]
  exact card ▸ grade_bound T (by decide : Even 64) e gr li

def thetaLocus := {x | T.thetaForm (T.model.vec x) = 0}

theorem proper (big : T.model.Wide) (t : Q L)
    (fin : {y | y ∈ T.thetaLocus ∧ y+T.uniformize t ∈ T.thetaLocus}.Finite)
    (x : Fin 3 → Q L) (inj : Function.Injective (T.uniformize ∘ x))
    (ix : ∀ i, T.uniformize (x i) ∈ T.thetaLocus ∧ T.uniformize (x i+t) ∈ T.thetaLocus) : False := by
  let := residue_closed O
  obtain ⟨y,h⟩ := T.outside
  have v (z) (e : T.uniformize z ∈ T.thetaLocus) : T.thetaForm (N.coord z) = 0 :=
    not_not.mp (mt (Model.param_ne (D := T.model) T.linear).mpr (not_not.mpr e))
  exact Model.proper_intersection T.regular T.finite_indices big T.limit T.linear h fin
    (x := x) inj (fun i => ⟨v _ (ix i).1,v _ (ix i).2⟩) (T.root x).some
    (Model.twelfth T.linear (Model.triple T.regular T.linear t x).some
      (T.root (fun i => x i+t)).some).some
end Frame

end Normalized

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Frame.proper
