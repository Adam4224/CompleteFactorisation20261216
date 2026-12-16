module

public import BitGenusCMOperators

@[expose] public section

/-! Half-period translations on functions of the rational lifts. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}

open Normalized
variable {O : ValuationSubring ℂ}

def hpoint (L : Periods M) (m : M) : Q L :=
  ⟨half (L.ι m),L.rational_half (L.rational_period _)⟩

def move (L : Periods M) (O : ValuationSubring ℂ) (m : M) : Module.End (κ O) (Q L → κ O) where
  toFun F x := red O (phase (L.ι m) x.val) * F (x - L.hpoint m)
  map_add' F G := by ext; simp [mul_add]
  map_smul' a F := by ext; simp [mul_left_comm]

theorem move_inj (L : Periods M) (O : ValuationSubring ℂ) (m : M) :
    Function.Injective (L.move O m) := by
  intro F G h
  funext x
  let y := x + L.hpoint m
  have e : F (y - L.hpoint m) = G (y - L.hpoint m) :=
    mul_left_cancel₀ (red_ne (val_phase O (L.rational_period m) y.property)) (congrFun h y)
  simpa [y] using e

theorem exchange (a b x : V) :
    phase a x * phase b (x-half a) =
      phase a b * (phase b x * phase a (x-half b)) := by
  have e : phase a b = phase a (half b) * phase a (half b) := by
    rw [← phase_add',twice_half]
  rw [sub_eq_add_neg,sub_eq_add_neg,phase_add',phase_add',phase_neg',phase_neg',e,
    phase_swap (half a) b,phase_half,inv_inv]
  field_simp [phase_ne]

theorem move_comm (L : Periods M) (O : ValuationSubring ℂ) (m n : M) :
    L.move O m * L.move O n =
      red O (phase (L.ι m) (L.ι n)) • (L.move O n * L.move O m) := by
  apply LinearMap.ext
  intro F
  funext x
  simp only [mul_apply_eq_comp,LinearMap.smul_apply,move,LinearMap.coe_mk,
    AddHom.coe_mk,Pi.smul_apply,smul_eq_mul]
  have e (m n : M) : O.valuation (phase (L.ι n) (x - L.hpoint m : Q L).val) = 1 :=
    val_phase _ (L.rational_period _) (x - L.hpoint m : Q L).property
  rw [sub_right_comm x,← mul_assoc,← mul_assoc (red O (phase (L.ι n) x.val)),← mul_assoc]
  apply congrArg (· * F (x - L.hpoint n - L.hpoint m))
  have eq := congrArg (red O) (exchange (L.ι m) (L.ι n) x.val)
  have u (m : M) := val_phase O (L.rational_period m) x.property
  have v (m n : M) : O.valuation (phase (L.ι n) (x.val-half (L.ι m))) = 1 := e m n
  rw [red_mul (u _).le (v _ _).le,red_mul (val_phase O (L.rational_period m)
      (L.rational_period n)).le (by rw [map_mul,u,v,mul_one]),red_mul (u _).le (v _ _).le] at eq
  exact eq

theorem phase_test (L : Periods M) (i : Fin 4) (t : Characteristic) :
    phase (L.ι (L.rep (L.code (L.test i)))) (L.ι (L.rep t)) = sign (t i) := by
  obtain ⟨b,hb⟩ := L.code_eq.mp (L.code_rep (L.code (L.test i)))
  rw [hb,map_add,map_add,phase_add,phase_swap (L.ι (L.rep t)) (_+_),phase_even,
    inv_one,mul_one,phase_period,test,LinearEquiv.apply_symm_apply,← sign_int]
  change sign (L.code (L.rep t) i) = _
  rw [L.code_rep]

theorem phase_separate (L : Periods M) (h₂ : O.valuation 2 = 1)
    (t u : Characteristic) (ne : t ≠ u) :
    ∃ v : Characteristic, red O (phase (L.ι (L.rep v)) (L.ι (L.rep t))) ≠
      red O (phase (L.ι (L.rep v)) (L.ι (L.rep u))) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  refine ⟨L.code (L.test i),?_⟩
  rw [phase_test,phase_test]
  have neg : red O (-1) = -1 := by
    exact (reduce (-1 : O)).trans (by rw [map_neg,map_one])
  have h : (1:κ O) ≠ -1 := by
    intro he
    exact (val_two_iff O).mp h₂ (by rw [one_add_one_eq_two.symm,← eq_neg_iff_add_eq_zero]; exact he)
  have cases₂ : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases cases₂ (t i) with e|e <;> rcases cases₂ (u i) with a|a <;>
    simp [e,a,sign,neg,h,Ne.symm h] at hi ⊢

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.move_comm
