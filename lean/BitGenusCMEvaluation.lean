module

public import BitGenusThetaEvaluation
public import BitGenusCMPeriodicIso

@[expose] public section

/-! A theta function on arbitrary simultaneous lifts gives a system of
quartet evaluations on the curve. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPWeilBox BitGenusWittCM BitGenusPeriodic Periods
open Periods.Normalized BitGenusTheta BitGenusGeometricMark Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

namespace CM
variable {p : ℕ} {a b : ℤ} {R : Regular p a b} [Fact p.Prime]
variable (D : Common R) (J : Pairs p a b)
variable (ord : ¬(p:ℤ) ∣ b) (reg : ¬∃d : ℤ, d^2 = deltaTwo p a b)
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {T : Theta G} (q : H →+ G) {W : Submodule (κ D.place.V) (T.S → κ D.place.V)}

def sampleTheta (v : H →+ Q (surface D J)) (t : Q (surface D J)) (x : H) :=
  (sectionData D J).valQ (v x + t)

theorem evaluation (v : H →+ Q (surface D J)) (t : Q (surface D J))
    (g : H → A J) (e : T.S → (thetaSet D J ord reg).S)
    (proj : ∀ x, (surface D J).proj (v x + t).val = points D.choice J (g x+offset D J ord))
    (mem : ∀ x, g x ∈ (thetaSet D J ord reg).S ↔ q x ∈ T.S)
    (row_eq : ∀ x (u : T.S), q x = u.val → g x = (e u).val)
    (weight : ∃ w : T.S → κ D.place.V, (∀ z, w z ≠ 0) ∧ ∀ f ∈ spaceFour D J ord reg,
      ∃ F ∈ W, ∀ z, F z = w z * f (e z)) :
    Nonempty (T.Evaluation q W (sampleTheta D J v t)) := by
  obtain ⟨w,nw,carry⟩ := weight
  let N := sectionData D J
  have scale (x : H) : ∃ a : κ D.place.V, a ≠ 0 ∧ ∀ (u : T.S), q x = u.val →
      ∀ U : Quartet (surface D J), U.eval N (v x+t) = a * (w u * quart D J ord reg U (e u)) := by
    by_cases h : q x ∈ T.S
    · let z : T.S := ⟨q x,h⟩
      have a : (surface D J).proj (v x+t).val = (surface D J).proj (row D J ord (e z).val).val := by
        rw [proj,row,rep_proj,row_eq x z rfl]
      obtain ⟨c,n,b⟩ := Quartet.congr_row N (frame D J) a
      refine ⟨c/w z,div_ne_zero n (nw _),fun u hu U => ?_⟩
      rw [show u = z from Subtype.ext hu.symm,← mul_assoc,div_mul_cancel₀ _ (nw _)]
      exact b U
    exact ⟨1,one_ne_zero,fun u hu => (h (hu.symm ▸ u.property)).elim⟩
  choose a ha b using scale
  refine ⟨a,ha,fun x => ?_,fun i j k l h => ?_⟩
  · change N.value _ = 0 ↔ _
    rw [← support_iff D J (proj x),← mem]
    change _ ↔ g x ∈ (rational D J ord reg).divisor.S
    rw [support_eq];rfl
  let U : Quartet (surface D J) := ⟨v i,v j,v k,v l,by rw [← map_add,← map_add,← map_add,h,map_zero]⟩
  obtain ⟨F,m,lift⟩ := carry _ (quart_mem D J ord reg U)
  refine ⟨F,m,fun x u hx => ?_⟩
  rw [lift,← b _ _ hx U]
  simp only [Theta.fourValue,sampleTheta,map_sub,sub_add_eq_add_sub,Quartet.eval,U,four,N]

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.evaluation
