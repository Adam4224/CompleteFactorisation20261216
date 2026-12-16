module

public import AuxiliaryExecutedHeight
public import MainExecutedCoefficientSupport
public import OriginalFiniteCoefficientLaw

@[expose] public section

/-! Astra 6.2. The actual auxiliary Gaussian fair-bit tape has exactly
the coefficient support used by the numerical guards. -/
noncomputable section
namespace AuxiliaryPhysicalTapeSupport
open FifthIncoming MainExecutedCoefficientSupport AuxiliaryPrintedScales
open FiniteExpectation FiniteGaussianCost
open scoped Classical
set_option maxRecDepth 11000
set_option maxHeartbeats 1800000

theorem ofReads (N : ℕ) (xs : List (Option ℤ))
    (bound : ∀z∈xs,Allowed (radius (noise N) N.size) z) :
    AuxiliaryExecutedHeight.Supported N xs := by
  intro i
  unfold drawCoordinate
  cases e : xs[i]? with
  | none => simp
  | some z =>
    have hz := bound z (List.mem_of_getElem? e)
    cases z with
    | none => simp
    | some a => exact hz

theorem original (N m : ℕ) (f g : List (Option ℤ)→ℝ)
    (agree : ∀xs,xs.length=m → AuxiliaryExecutedHeight.Supported N xs → f xs=g xs) :
    DyadicCoefficientDraw.tape (noise N) N.size m f=DyadicCoefficientDraw.tape (noise N) N.size m g :=
  vectorOnSupport (Nat.pow_pos (by decide)) m f g
    (fun xs len inside=>agree xs len (ofReads N xs inside))

theorem outOfSupport {N : ℕ} (positive : 0<N) (m : ℕ) :
    DyadicCoefficientDraw.tape (noise N) N.size m
      (fun xs=>if AuxiliaryExecutedHeight.Supported N xs then (0:ℝ) else 1)=0 := by
  rw [original N m _ (fun _=>0) (fun xs _ hi=>if_pos hi)]
  have hp : 0<noise N := Nat.pow_pos (by decide)
  have hj : 0<N.size := Nat.size_pos.mpr positive
  rw [←OriginalFiniteCoefficientLaw.original (noise N) N.size hp hj m]
  exact Law.mean_const _ 0

end AuxiliaryPhysicalTapeSupport
#print axioms AuxiliaryPhysicalTapeSupport.original
#print axioms AuxiliaryPhysicalTapeSupport.outOfSupport
