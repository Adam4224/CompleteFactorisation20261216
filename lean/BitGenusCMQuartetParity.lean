module

public import BitGenusCMQuartetDescent
public import BitGenusThetaExtraTests

@[expose] public section

/-! Sections through five branch points are anti-invariant. -/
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
open BitGenusThetaSections BitGenusCurveDescent
variable (B : Line p (Closure p) (curve D J ord reg))

include B in
theorem sec_available (z : (thetaSet D J ord reg).S) : ∃ i, sec D J ord reg i z ≠ 0 := by
  let q := ordinate D J ord reg B
  obtain ⟨u,_,hu⟩ := Set.infinite_univ.exists_notMem_finite (Set.finite_singleton (q z))
  obtain ⟨v,_,hv⟩ := Set.infinite_univ.exists_notMem_finite
    (show ({q z,u} : Set (Option (Closure p))).Finite by simp)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hu hv
  obtain ⟨i,h⟩ := chord_for D J ord reg B v u hv.2
  exact ⟨i,fun e => ((h z).mp e).elim (Ne.symm hv.1) (Ne.symm hu)⟩

include B in
theorem quart_flip (U : Quartet (surface D J)) (z : (thetaSet D J ord reg).S) :
    quart D J ord reg U ((thetaSet D J ord reg).flip z) =
      flipScale D J ord reg z ^ 2 * quart D J ord reg U.rev z := by
  let N := sectionData D J
  let T := thetaSet D J ord reg
  obtain ⟨c,_,law⟩ := Quartet.congr_row N (frame D J) (row_flip D J ord reg z)
  have eq (V : Quartet (surface D J)) : quart D J ord reg V (T.flip z) =
      c * quart D J ord reg V.rev z := by
    unfold quart
    rw [law,Quartet.rev_eval]
  obtain ⟨i,hi⟩ := sec_available D J ord reg B z
  let u := representative D J i
  have e := law (Quartet.double u)
  have neg (w : Q (surface D J)) : N.pair u (-w) = N.pair u w := by
    rw [N.pair_comm u (-w),N.pair_comm u w]
    exact N.K_neg _ _
  rw [Quartet.double_eval,Quartet.double_eval,neg] at e
  change sec D J ord reg i (T.flip z) ^ 2 = c * sec D J ord reg i z ^ 2 at e
  have ef : sec D J ord reg i (T.flip z) = flipScale D J ord reg z * sec D J ord reg i z :=
    (sec_flip D J ord reg z).choose_spec.2 i
  rw [ef,mul_pow] at e
  rw [mul_right_cancel₀ (pow_ne_zero _ hi) e]
  exact eq U

theorem quart_odd (x : Fin 5 → (thetaSet D J ord reg).S)
    (inj : Function.Injective (ordinate D J ord reg B ∘ x))
    (fix : ∀ i, (thetaSet D J ord reg).flip (x i) = x i)
    (U : Quartet (surface D J)) (hz : ∀ i, quart D J ord reg U (x i) = 0) :
    quart D J ord reg U.rev = -quart D J ord reg U := by
  let Q := quart D J ord reg
  have h (z) : Q U.rev ((thetaSet D J ord reg).flip z) = flipScale D J ord reg z ^ 2 * Q U z := by
    have rev : U.rev.rev = U := by simp [Quartet.rev]
    simpa only [rev] using quart_flip D J ord reg B U.rev z
  have m : Q U.rev + Q U ∈ evenFour D J ord reg := by
    refine ⟨(spaceFour D J ord reg).add_mem (quart_mem D J ord reg _) (quart_mem D J ord reg _),?_⟩
    intro z
    have t : Q U ((thetaSet D J ord reg).flip z) =
        flipScale D J ord reg z ^ 2 * Q U.rev z := quart_flip D J ord reg B U z
    rw [Pi.add_apply,h,t,Pi.add_apply,mul_add,add_comm]
  apply eq_neg_of_add_eq_zero_left
  refine (net D J ord reg B).five x inj m ?_
  intro i
  have e := h (x i)
  rw [fix,show Q U (x i) = 0 from hz i,mul_zero] at e
  exact (congrArg₂ (· + ·) e (hz i)).trans (add_zero _)

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.quart_odd
