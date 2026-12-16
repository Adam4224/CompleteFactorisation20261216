module

public import BitYCertifiedGaussian
public import BitYAffinePrice
public import BitYScale

@[expose] public section

/-! One rational prefix and one full Gaussian vector per field. The sum
over all scheduled fields has rate zero. Caller argument visits, guard
and initial form are charged separately. -/
namespace BitYGaussian
open BitXCode BitYCost BitYFeasible BitYSeed
open BitSeedSelection.IntegerSchedule
open BitNumericalSetupCursor (mainScale auxScale)
open BitYBackend (Rate)
set_option maxRecDepth 22000
set_option maxHeartbeats 3200000
noncomputable section

def pool (k N : ℕ) :=
  price (mainScale k N) N.size (mainDegree N)+8+
    N.size*(price (auxScale N) N.size (auxiliaryDegree k N)+8)

theorem pool_small (k : ℕ) : Small Nat.size (pool k) := by
  have a := (mainScaleCost (.const k) natural).width
  have b := (auxScaleCost natural).width
  have d := degree_small natural (fun _ => 83) (fun _ => 100)
  have t := degree_small natural (fun _ => 3*auxiliaryDigit k) (fun _ => 2*baseDenominator k)
  have x := polynomial (σ:=mainScale k) (j:=Nat.size) (d:=mainDegree) a Small.scale d
  have y := polynomial (σ:=auxScale) (j:=Nat.size) (d:=auxiliaryDegree k) b Small.scale t
  exact (x.add (.const 8)).add (Small.scale.mul (y.add (.const 8)))

def readers (k N : ℕ) := BitYAffine.pool k N + pool k N

theorem readers_rate (X : ℕ → Type) (k : ℕ) :
    Rate (X:=X) 0 (fun N _ => readers k N) := by
  obtain ⟨m,h⟩ := pool_small k
  exact (BitYAffine.pool_rate X k).add
    (((Rate.bits.add (.c 2)).pow m).mono (Filter.Eventually.of_forall fun N _ => h N))

end
end BitYGaussian
#print axioms BitYGaussian.readers_rate
