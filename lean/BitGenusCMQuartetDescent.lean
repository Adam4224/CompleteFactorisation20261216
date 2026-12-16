module

public import BitGenusCMQuartetPower
public import BitGenusCMConic

@[expose] public section

/-! Common multipliers on the periodic theta divisor. -/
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

def quart (U : Quartet (surface D J)) (z : (thetaSet D J ord reg).S) : κ D.place.V :=
  U.eval (sectionData D J) (row D J ord z.val)

theorem quart_mem (U : Quartet (surface D J)) : quart D J ord reg U ∈ spaceFour D J ord reg :=
  ⟨⟨_,four_mem D J ord U.a U.b U.c U.d U.balance⟩,rfl⟩

theorem quart_double (t : A J) (z : (thetaSet D J ord reg).S) :
    quart D J ord reg (Quartet.double (representative D J t)) z = sec D J ord reg t z ^ 2 :=
  Quartet.double_eval _ _ _

include reg in
theorem quart_power (x : A J) :
    ∃ w : κ D.place.V, w ≠ 0 ∧ ∀ U : Quartet (surface D J),
      (U.push (frobSim J D.choice)).eval (sectionData D J) (row D J ord (F J x)) =
        w * U.eval (sectionData D J) (row D J ord x) ^ p := by
  let N := sectionData D J
  let S := frobSim J D.choice
  obtain ⟨m,c,hc,e⟩ := frobenius_values D J
  obtain ⟨z,h1,h2⟩ := match_rows D J ord reg hc (m := m) e x
  obtain ⟨u,hu,eu⟩ := Quartet.congr_row N (frame D J) h1
  obtain ⟨v,hv,ev⟩ := Quartet.congr_row N (frame D J) h2
  obtain ⟨w,hw,ew⟩ := Quartet.power S N hc (m := m) e z
  refine ⟨u*w*v^p,mul_ne_zero (mul_ne_zero hu hw) (pow_ne_zero _ hv),fun U => ?_⟩
  unfold row
  rw [eu,ew,ev,mul_pow]
  ring

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.quart_power
