module

public import BitYPacketCalls
public import BitYPreTrialPrice

@[expose] public section

/-! Fixed exponents for both installed packets on the source schedules. -/
namespace BitYReaders
open BitXCode BitYCost BitYSeedBuild BitYSparseCode BitYFeasible
open BitXCode (index)
open BitYSetup.Field.Guard (pass failed factor)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000
open BitYBaseCalls (Coefficients)
open BitYSeed (unary_count binary_count fast_mainHeight fast_mainScale fast_auxiliaryHeight fast_auxScale)
open BitSeedSelection.IntegerSchedule (mainHeight auxiliaryHeight mainDegree auxiliaryDegree)
open BitNumericalSetupCursor (mainScale auxScale)
open BitYArithmetic (primeCode)

open BitYSeed (natural mainScaleCost auxScaleCost mainSize auxSize degree_small)

theorem pow_small (p : ℕ) :
    Small Nat.size (fun n => BitYArithmetic.powCost n.size p) := by
  have x := (Small.const 1).max ((Small.scale (w:=Nat.size)).pow p).bits
  exact ((Small.const p.size).mul (BitYPre.pow_step_small x)).add (.const 18)

theorem price_small {n M σ : ℕ → ℕ}
    (d : Small Nat.size n) (m : Small Nat.size fun i => (M i).size)
    (s : Small Nat.size fun i => (σ i).size) :
    Small Nat.size (fun i => price i (n i) (M i) (σ i)) := by
  let C := Small.const (w:=Nat.size)
  have a := (((pow_small 3).add (pow_small 2)).add (BitYAffine.small (M:=M) m)).add (C 100)
  have b := d.add (C 2)
  have v := BitYGaussian.polynomial (σ:=σ) (j:=Nat.size) s Small.scale b
  have f := (v.add ((C 15).mul b.bits)).add (C 300)
  have h := ((((Small.scale.add d).add m).add s).add (C 2)).pow exponent
  exact ((a.add f).add h).add (C 2000)

theorem primary_small (k : ℕ) :
    Small Nat.size (fun i => mainPrice k i (mainDegree i-2)) := by
  have d : Small Nat.size mainDegree := degree_small natural (fun _ => 83) (fun _ => 100)
  have a := price_small (n:=fun i => mainDegree i-2) (M:=mainHeight) (σ:=mainScale k)
    (d.mono (fun i => Nat.sub_le _ _)) (mainSize natural).width (mainScaleCost (.const k) natural).width
  let C := Small.const (w:=Nat.size)
  exact (((a.add ((C 38).mul Small.scale)).add
    ((Small.scale.add (C 2)).pow (BitYSeed.exp fast_mainHeight))).add
    ((((C k).add Small.scale).add (C 2)).pow (BitYSeed.exp fast_mainScale))).add (C 300)

theorem secondary_small (k : ℕ) :
    Small Nat.size (fun i => auxiliaryPrice k i (auxiliaryDegree k i-2)) := by
  have d : Small Nat.size (auxiliaryDegree k) := degree_small natural
    (fun _ => 3*BitSeedSelection.IntegerSchedule.auxiliaryDigit k)
    (fun _ => 2*BitSeedSelection.IntegerSchedule.baseDenominator k)
  have a := price_small (n:=fun i => auxiliaryDegree k i-2) (M:=auxiliaryHeight k) (σ:=auxScale)
    (d.mono (fun i => Nat.sub_le _ _)) (auxSize (.const k) (.const k) natural).width
    (auxScaleCost natural).width
  let C := Small.const (w:=Nat.size)
  exact (((a.add ((C 38).mul Small.scale)).add
    ((Small.scale.add (C 2)).pow (BitYSeed.exp fast_auxScale))).add
    ((((C k).add Small.scale).add (C 2)).pow (BitYSeed.exp fast_auxiliaryHeight))).add (C 300)

end
end BitYReaders
#print axioms BitYReaders.primary_small
#print axioms BitYReaders.secondary_small
