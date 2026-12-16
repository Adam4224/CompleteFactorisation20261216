module

public import MainRoutedOwnNative

@[expose] public section

/-! Astra 6.2. Ordinary residual and finite tape parameters of the first three
printed source windows. -/
noncomputable section
namespace MainRoutedOwnPair
open Filter Real Finset FifthWindowCase FifthIncoming IntegerInputScales
open MainRoutedSchedule hiding radius
open MainInternalRational MainInternalPhysicalEndpoint
open MainRoutedOwnPoint MainRoutedOwnNative OriginalMainCalibration
open OriginalMainLocalCount (FixedBase)
open FifthOwnRationalPopulation (fieldHeight workScale)
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid CoefficientCellLaw
open PhysicalPointTest OriginalUniformCellGeometry
open scoped Classical Topology BigOperators

set_option maxRecDepth 14000
set_option maxHeartbeats 9000000

def request (N : ℕ) (win : Fin 5) : Request (levelBits N (route win+1)) := .ordinary

def exceptionCoefficient (N : ℕ) : ℝ :=
  let U := (2*(N.size:ℝ)+3)*(5*(D N)^(300000:ℝ)+1)+1
  8*(U^2+2)+1

def residual (N n : ℕ) (win : Fin 5) (Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (v : ℕ×ℕ) (a : Fin (n+2)→ℤ) : ℝ :=
  OriginalMainRootedResidual.residual N (step Q r v) (request N win) (radius N Q r v)
    (FifthOwnFieldCount.fieldValue n Q r f v a)

theorem ref_eq (N : ℕ) (win : Fin 5) (Q r : ℕ) (v : ℕ×ℕ) :
    ref (request N win) ⌊radius N Q r v⌋₊ (step Q r v)=density N win Q r v := by
  simp only [request,ref,FixedContentBand.dens,PhysicalSmoothProjection.density,density,childCeiling,
    Nat.cast_one,div_one]

theorem read_eq (N : ℕ) (win : Fin 5) (m : ℕ) :
    (test (request N win)).read m=ScalarPopulations.ordinary (childCeiling N win) m := rfl

theorem scalarTapeDebt :
    ∀ᶠ N : ℕ in atTop,
    2*exp (-((N.size:ℝ)^10))≤exp (-H N)*exp (-H N)*(D N)^(-8*IntegerInputScales.B N) := by
  filter_upwards [IntegerInputScales.geometry,IntegerInputScales.schedule 2,
    FifthOwnSeparated.coefficientPrices,InputDegreeScale.sizeTop.eventually_ge_atTop 2000] with
      N geo sched coeff big
  have j : 2000≤(N.size:ℝ) := Nat.cast_le.mpr big
  have j2 : (N.size:ℝ)^2≤(N.size:ℝ)^10 :=
    pow_le_pow_right₀ (by linarith only [j]) (by decide)
  have L1 : 1≤L N := by linarith only [sched.2.1]
  have HL : (L N)^16≤H N := sched.2.2.2.2.2.2.1
  have p : (L N)^5≤(L N)^16 := pow_le_pow_right₀ L1 (by decide)
  have lH : H N≤N.size := coeff.2.2.2.1
  have log2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  rw [←exp_log (by norm_num : (0:ℝ)<2),rpow_def_of_pos (zero_lt_one.trans_le geo.1),
    ←exp_add,←exp_add,←exp_add,exp_le_exp]
  nlinarith only [j,j2,HL,p,lH,log2,sq_nonneg ((N.size:ℝ)-2),
    sched.2.2.2.2.2.2.2.1,show (D N).log*(-8*IntegerInputScales.B N)=
      -(8*IntegerInputScales.B N*log (D N)) by ring]


end MainRoutedOwnPair
#print axioms MainRoutedOwnPair.scalarTapeDebt
