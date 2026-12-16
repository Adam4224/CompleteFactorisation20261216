module

public import LateOpenedProbeMask
public import LateOpenedEpoch

@[expose] public section

/-! Astra 6.2. The good return of the actual probe sampler has the
proper-factor mass of the physical opened limiting tuple. -/
noncomputable section
namespace LateOpenedProbePayoff
open Filter Finset NativeProbeRejectionTable
open LateOpenedEpoch (factorMass Tuple)
open KalaiPhysicalPrivateRow (physicalEventMass)
open scoped Classical BigOperators Topology
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 200000

abbrev rateFloor := LateOpenedProbeMask.rateFloor
abbrev netFloor := LateOpenedProbeMask.netFloor

private theorem mass_nonneg {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
    (A : Tuple k (u*v) n m) : 0≤factorMass A := by
  unfold factorMass
  apply sum_nonneg
  intro b _
  apply mul_nonneg (LatePrivateArray.weight_nonneg A.source b)
  apply sum_nonneg
  intro z _
  apply mul_nonneg (PublicReachedCoinLaw.weight_nonneg z)
  unfold physicalEventMass
  apply sum_nonneg
  intro ends _
  split
  · exact MainPrivateJointSign.array_nonneg _ _
  · exact le_refl _

section Local
variable {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)] (D : Data k (u*v) n m)

def Data.toTuple (forms : List (FieldIncidences.Form (m+2))) (ret : D.auxResult=.row forms)
    (out : D.Probes) (good : LateUniformProbeFamily.Good D.P out) : Tuple k (u*v) n m where
  toData := D
  auxForms := forms
  auxOK := ret
  probes := out
  safe := good

def Data.rowMass : LateOpenedProbeMask.RowMass D :=
  fun forms ret out good=>factorMass (D.toTuple forms ret out good)

abbrev payoff := LateOpenedProbeMask.payoff D D.rowMass
abbrev mean := LateOpenedProbeMask.mean D D.rowMass
abbrev ProbePrice := LateOpenedProbeMask.ProbePrice D

def TupleRate : Prop :=
  ∀forms (ret : D.auxResult=.row forms) (out : D.Probes) (good : LateUniformProbeFamily.Good D.P out),
    (D.toTuple forms ret out good).covers → rateFloor (u*v)≤factorMass (D.toTuple forms ret out good)

private theorem row_nonnegative : LateOpenedProbeMask.Positive D D.rowMass := by
  intro forms ret out good
  exact mass_nonneg (D.toTuple forms ret out good)

theorem nonnegative (t : D.Coins) : 0≤payoff D t :=
  LateOpenedProbeMask.nonnegative D D.rowMass (row_nonnegative D) t

theorem mean_nonnegative : 0≤mean D :=
  LateOpenedProbeMask.mean_nonnegative D D.rowMass (row_nonnegative D)

theorem rowGood {forms : List (FieldIncidences.Form (m+2))} (ret : D.auxResult=.row forms)
    (t : D.Coins) (out : D.Probes) (good : LateUniformProbeFamily.Good D.P out)
    (born : LateUniformProbeFamily.run D.P t=some out) :
    payoff D t=factorMass (D.toTuple forms ret out good) :=
  LateOpenedProbeMask.rowGood D D.rowMass ret t out good born

theorem rowBad {forms : List (FieldIncidences.Form (m+2))} (ret : D.auxResult=.row forms)
    (t : D.Coins) (bad : Bad (LateUniformProbeFamily.Good D.P) (LateUniformProbeFamily.run D.P t)) :
    payoff D t=0 :=
  LateOpenedProbeMask.rowBad D D.rowMass ret t bad

theorem factorMean (d : ℕ) (proper : 1<d ∧ d<u*v ∧ d∣u*v)
    (ret : D.auxResult=.factor d proper) : mean D=1 :=
  LateOpenedProbeMask.factorMean D D.rowMass d proper ret

theorem failedMean (ret : D.auxResult=.failed) : mean D=0 :=
  LateOpenedProbeMask.failedMean D D.rowMass ret

/-- The separating predicate defines a certified lower contribution.
The actual sampler only has to produce its literal optional table. -/
theorem lowerCertificate (t : D.Coins) (actual : ℝ) (nonneg : 0≤actual)
    (early : ∀(d : ℕ) (proper : 1<d ∧ d<u*v ∧ d∣u*v),D.auxResult=.factor d proper → 1≤actual)
    (later : ∀forms (ret : D.auxResult=.row forms) (out : D.Probes)
      (good : LateUniformProbeFamily.Good D.P out),LateUniformProbeFamily.run D.P t=some out →
      factorMass (D.toTuple forms ret out good)≤actual) : payoff D t≤actual :=
  LateOpenedProbeMask.lowerCertificate D D.rowMass t actual nonneg early later

theorem usableFloor (use : D.usable) (price : ProbePrice D) (rate : TupleRate D) :
    netFloor (u*v)≤mean D := by
  refine LateOpenedProbeMask.usableFloor D D.rowMass (row_nonnegative D) use price ?_
  intro forms ret out good cover
  exact rate forms ret out good cover

end Local
theorem onPhysicalFields {k : ℕ} (indexed : 15≤k) {c : ℝ} (cp : 0<c)
    (source : PhysicalProbeSourceLaw.Sources c) :
    ∀ᶠ N : ℕ in atTop,∀(u v : ℕ) [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],u*v=N →
    ∀n m : ℕ,n+2=FifthWindowCase.mainDegree (u*v) → m+2=LateAuxiliarySchedule.fieldDegree k (u*v) →
    ∀ D : Data k (u*v) n m,D.usable → TupleRate D → netFloor (u*v)≤mean D := by
  filter_upwards [LateUniformPhysicalProbes.actual cp source indexed] with N bound
  intro u v hu hv nz e n m nd md D usable rate
  subst N
  exact usableFloor D usable
    (bound n m nd md D.main D.auxSeed D.large D.positiveBits D.env D.auxEnv D.z D.aux) rate

end LateOpenedProbePayoff
set_option linter.hashCommand false in
#print axioms LateOpenedProbePayoff.usableFloor
set_option linter.hashCommand false in
#print axioms LateOpenedProbePayoff.lowerCertificate


set_option linter.hashCommand false in
#print axioms LateOpenedProbePayoff.onPhysicalFields
