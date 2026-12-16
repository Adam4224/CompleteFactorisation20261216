module

public import LPPWeilFieldModel
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section

/-! Astra 6.2. The actual real quadratic trace algebra and the
nonsquare relative norm of every regular LPP quartic. -/
noncomputable section
namespace LPPTraceField
open Polynomial LPPQuadraticOrder LPPWeilBox LPPWeilIrreducible
open scoped Polynomial
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

abbrev TracePolynomial (a b : ℤ) : ℚ[X] := equation (a:ℚ) (b:ℚ)

abbrev TraceOrder (a b : ℤ) := Order (a:ℚ) (b:ℚ)

def trGen (a b : ℤ) : TraceOrder a b := gen (a:ℚ) (b:ℚ)

theorem traceIrreducible {a b : ℤ} (regular : ¬∃d : ℤ,d^2=deltaOne a b) :
    Irreducible (TracePolynomial a b) := by
  have monic : (TracePolynomial a b).Monic := equationMonic _ _
  have degree : (TracePolynomial a b).natDegree=2 := equationDegree _ _
  refine (monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [degree])
    (by rw [degree]; decide)).mpr ?_
  apply Multiset.eq_zero_of_forall_notMem
  intro r root
  have h := (Polynomial.mem_roots monic.ne_zero).mp root
  simp only [IsRoot,TracePolynomial,equation,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C] at h
  have square : (2*r-(a:ℚ))^2=(deltaOne a b:ℚ) := by
    simp only [deltaOne,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat]
    linear_combination 4*h
  exact regular (rationalSquareInteger square)

theorem finrankTrace (a b : ℤ) : Module.finrank ℚ (TraceOrder a b)=2 := by
  rw [Module.finrank_eq_card_basis (basis (a:ℚ) (b:ℚ)),Fintype.card_fin]

def extensionDiscriminant (p : ℕ) (a b : ℤ) : TraceOrder a b :=
  (trGen a b)^2 - 4*algebraMap ℚ (TraceOrder a b) (p:ℚ)

theorem actualRelativeNorm (p : ℕ) (a b : ℤ) :
    Algebra.norm ℚ (extensionDiscriminant p a b)=(deltaTwo p a b:ℚ) := by
  let m := algebraMap ℚ (TraceOrder a b)
  have e : extensionDiscriminant p a b=m (-(b:ℚ)-4*p)+m (a:ℚ)*trGen a b := by
    dsimp only [extensionDiscriminant,trGen,m]
    rw [genSq]
    simp only [map_mul,map_sub,map_neg,map_ofNat]
    ring
  rw [e]
  change Algebra.norm ℚ (algebraMap ℚ (TraceOrder a b) (-(b:ℚ)-4*p)+
    algebraMap ℚ (TraceOrder a b) (a:ℚ)*gen (a:ℚ) (b:ℚ))=_
  rw [normAffine]
  push_cast [deltaTwo]
  ring

private theorem normConst (a b : ℤ) (r : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ (TraceOrder a b) r)=r^2 := by
  simpa only [map_zero,zero_mul,mul_zero,zero_pow (show (2:ℕ)≠0 by decide),add_zero]
    using (normAffine (a:ℚ) (b:ℚ) r 0)

theorem noRationalSquareClass {p : ℕ} {a b : ℤ}
    (regular : ¬∃d : ℤ,d^2=deltaTwo p a b) (r : ℚ) (v : TraceOrder a b) :
    extensionDiscriminant p a b≠algebraMap ℚ (TraceOrder a b) r*v^2 := by
  intro e
  have norm := congrArg (Algebra.norm ℚ) e
  rw [actualRelativeNorm,map_mul,map_pow,normConst] at norm
  have sq : (r*Algebra.norm ℚ v)^2=(deltaTwo p a b:ℚ) := by rw [mul_pow,←norm]
  exact regular (rationalSquareInteger sq)

end LPPTraceField
#print axioms LPPTraceField.traceIrreducible
#print axioms LPPTraceField.actualRelativeNorm
#print axioms LPPTraceField.noRationalSquareClass
