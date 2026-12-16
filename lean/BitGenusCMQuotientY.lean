module

public import BitGenusCMNodalUnique

@[expose] public section

/-! Cancelling the common multiplier gives the two transformation
laws for the quotient by the square of a rational secant. -/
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
variable {r : (thetaSet D J ord reg).Branch}
variable (E : (thetaSet D J ord reg).BranchOrder r)

def quotientY (U : Quartet (surface D J)) (t : A J) (z : (thetaSet D J ord reg).S) :=
  quart D J ord reg U z / sec D J ord reg t z ^ 2

include E in
theorem quotient_flip {u : (thetaSet D J ord reg).S} {U : Quartet (surface D J)}
    (hu : Through D J ord reg B u U) (t : A J) (z : (thetaSet D J ord reg).S) :
    quotientY D J ord reg U t ((thetaSet D J ord reg).flip z) =
      -quotientY D J ord reg U t z := by
  have odd := quart_odd D J ord reg B E.x (branch_inj D J ord reg B E)
    (fun i => (E.a i).property) U (fun i => (hu _).mpr (.inl (E.a i).property))
  have h : sec D J ord reg t ((thetaSet D J ord reg).flip z) =
      flipScale D J ord reg z * sec D J ord reg t z := (sec_flip D J ord reg z).choose_spec.2 t
  have ne : flipScale D J ord reg z ≠ 0 := (sec_flip D J ord reg z).choose_spec.1
  unfold quotientY
  rw [quart_flip D J ord reg B,odd,Pi.neg_apply,h,mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero _ ne),neg_div]

omit [Fact p.Prime] in
private theorem divide_power {K : Type} [Field K] {a b c d w k l : K}
    (hw : w ≠ 0) (h : k*a = w*b^p) (e : l*c = w*d^p) :
    (k/l) * (a/c) = (b/d)^p := by
  rw [div_mul_div_comm,h,e,mul_div_mul_left _ _ hw,div_pow]

include E in
theorem quotient_power {u : (thetaSet D J ord reg).S} (nu : (thetaSet D J ord reg).flip u ≠ u)
    (fu : (curve D J ord reg).F u = u)
    {U : Quartet (surface D J)} (hu : Through D J ord reg B u U) {t : A J} (ft : F J t = t) :
    ∃ c : κ D.place.V, ∀ z : (thetaSet D J ord reg).S, c * quotientY D J ord reg U t ((curve D J ord reg).F z) =
      quotientY D J ord reg U t z ^ p := by
  let N := sectionData D J
  let S := frobSim J D.choice
  let C := curve D J ord reg
  obtain ⟨k,hk⟩ := through_unique D J ord reg B E nu hu (through_push D J ord reg B fu hu)
  let v := representative D J t
  have e : (surface D J).proj (S.act v).val = (surface D J).proj v.val := by
    rw [rep_act,ft,rep_proj]
  obtain ⟨d,_,law⟩ := N.pair_congr (prime_two D) e
  refine ⟨k / d^2,fun z => ?_⟩
  obtain ⟨w,hw,pow⟩ := quart_power D J ord reg z.val
  apply divide_power hw
  · exact (hk (C.F z)).symm.trans (pow U)
  have eq := pow (Quartet.double v)
  rw [Quartet.push_double,Quartet.double_eval,Quartet.double_eval,law,mul_pow] at eq
  exact eq

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.quotient_power
