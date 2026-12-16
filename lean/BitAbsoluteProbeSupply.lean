module

public import Batteries.Tactic.OpenPrivate
public import ProbeTowerAbsolutePool
public import LateOpenedProbePayoff
import all NativeProbeLiteralTable

@[expose] public section

/-! Astra 6.2. Absolute endpoint estimates for the exact late uniform-width
probe books on the initialized main and auxiliary fields. -/
noncomputable section
namespace BitAbsoluteProbeSupply

open Filter Finset Real NativeInitializedField NativeMixedLedger
open LateAuxiliarySchedule FifthIncoming FifthWindowCase
open FifthIncomingNormalization (M)
open NativeLateMainJointLaw (Tape)
open LateOpenedFieldColumns (Seed)
open LateOpenedFamilyBudget (proposals fromMain fromAux AuxDraw)
open LateUniformProbeFamily (width)
open NativeProbeRejectionTable (Bad assemble)
open PrivateVirtualUniform (prob)
open private price_each from NativeProbeLiteralTable
open scoped Classical Topology BigOperators
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 200000

def pointRate {N n : ℕ} (P : Proposal N n) : ℝ :=
  1/(128*(N.size+1):ℝ)+(NativeProbeIdealField.count P:ℝ)*Real.exp (-(15/32)*(N.size:ℝ)^2)+
    (NativeProbeIdealField.count P:ℝ)*(NativeProbeIdealField.cap P (width N):ℝ)*
      NativeProbeLiteralField.failure N (n+2)

abbrev PointPrice {N n : ℕ} (P : Proposal N n) : Prop :=
  prob (fun t : NativeProbeLiteralField.Tape P (width N)=>
    Bad (NativeProbeIdealField.Good P (width N)) (NativeProbeLiteralField.run P (width N) t))≤pointRate P

theorem pointPrice {N n : ℕ} (P : Proposal N n) {c : ℝ} (cp : 0<c)
    {β : Option ProbeExceptionalMass.Zero} (a : ProbeAbsoluteField.Source P (width N) c β) : PointPrice P := by
  exact (NativeProbeLiteralField.close_to_ideal P (width N)).trans
    (add_le_add_left (ProbeAbsoluteField.bad_price P (width N) cp a) _)

section Family
variable {N k : ℕ} {n : FieldSlot k→ℕ} (P : (i : FieldSlot k)→Proposal N (n i))

theorem fail_sum (points : ∀i,PointPrice (P i)) :
    prob (fun t : LateUniformProbeFamily.Tape P=>Bad (LateUniformProbeFamily.Good P)
      (LateUniformProbeFamily.run P t))≤∑i,pointRate (P i) := by
  let A := LateUniformProbeFamily.FieldTape P
  let S := fun i=>NativeProbeIdealField.Tuple (P i) (width N)
  let draw := fun i=>NativeProbeLiteralField.run (P i) (width N)
  let yes := fun i=>NativeProbeIdealField.Good (P i) (width N)
  letI (i : FieldSlot k) : Fintype (A i) := LateUniformProbeFamily.fieldFinite P i
  haveI (i : FieldSlot k) : Nonempty (A i) := NativeProbeLiteralField.tape_live (P i) (width N)
  have sum := price_each (J:=FieldSlot k) (A:=A) (S:=S) draw yes (fun i=>pointRate (P i)) points
  have eq : prob (fun t : LateUniformProbeFamily.Tape P=>Bad (LateUniformProbeFamily.Good P)
      (LateUniformProbeFamily.run P t)) =
      @prob (∀i,A i) (@Pi.instFintype (FieldSlot k) A (fun i j=>Classical.propDecidable (i=j)) _ (fun _=>inferInstance))
      (fun t=>Bad (fun out : ∀i,S i=>∀j,yes j (out j)) (assemble (fun j=>draw j (t j)))) :=
    NativeProbeFiniteCoupling.sameProb _ _ _ _ (fun _=>Iff.rfl)
  rw [eq]
  exact sum

theorem finitePrice (points : ∀i,PointPrice (P i))
    (large : 2048≤N.size) (slots : k≤N.size) (degrees : ∀i,2*(n i+2)≤N.size)
    (coeff : ∀i t,((P i).form t).natAbs≤N) :
    prob (fun t : LateUniformProbeFamily.Tape P=>Bad (LateUniformProbeFamily.Good P)
      (LateUniformProbeFamily.run P t))≤1/64 := by
  have big : 64≤N.size := by omega
  have count (i : FieldSlot k) : NativeProbeIdealField.count (P i)≤N.size^8 :=
    PhysicalProbeSourceLaw.singleCap (P i) big (degrees i) (coeff i)
  have degree (i : FieldSlot k) : n i+2≤N.size := by have h := degrees i; omega
  have precision (i : FieldSlot k) : NativeProbeParameters.precision (P i) (width N)≤N.size^10 :=
    (PhysicalProbePrecisionBound.precisionBound (P i) (width N) big (degrees i) (coeff i) le_rfl).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have size : Fintype.card (FieldSlot k)≤N.size+1 := by
    simp only [FieldSlot,Fintype.card_option,Fintype.card_fin]
    exact Nat.add_le_add_right slots _
  apply (fail_sum P points).trans
  have ls := NativeProbeFailureArithmetic.total (fun i=>n i+2) (fun i=>NativeProbeParameters.precision (P i) (width N))
    (fun i=>NativeProbeIdealField.count (P i)) large size degree precision count
  simpa only [pointRate,NativeProbeLiteralField.failure,NativeProbeLiteralField.cycles,
    NativeProbeLiteralProposalLaw.debit,NativeProbeFailureArithmetic.x,Nat.cast_pow] using ls

end Family

theorem points {c : ℝ} (cp : 0<c) (src : ProbeTowerAbsolutePool.Sources c) :
    ∀ᶠ N : ℕ in atTop,∀ {n : ℕ} (P : Proposal N n),Odd (n+2)→PointPrice P := by
  filter_upwards [src,ProbeTowerAbsolutePool.eventuallyWide c] with N endpoint wide
  intro n P odd
  obtain ⟨β,a⟩ := endpoint P (width N) odd (wide P (width N))
  exact pointPrice P cp (β:=β) a

/-- The exact late geometry, including the uniform height for the probe
window, lifts per-proposal bounds to the initialized field tuple. -/
theorem actual {c : ℝ} (cp : 0<c) (src : ProbeTowerAbsolutePool.Sources c) {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀n m : ℕ,n+2=mainDegree N → m+2=fieldDegree k N →
    ∀(S : Seed N n (M N)) (T : Seed N m (fieldHeight k N))
    (large : 64≤N.size) (jp : 0<N.size) (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N))
    (z : {z : Tape // z∈(NativeLateMainJointLaw.law k N (M N) (n+2) large env).support})
    (v : Fin N.size→AuxDraw k N m jp pool),
    let native := proposals (fromMain S large env z) (fun i=>fromAux T jp pool (v i))
    prob (fun t : LateUniformProbeFamily.Tape native=>
      Bad (LateUniformProbeFamily.Good native) (LateUniformProbeFamily.run native t))≤1/64 := by
  have late' : 12≤k := by omega
  filter_upwards [LateOpenedFieldColumns.main late,LateOpenedFieldColumns.auxiliaryRaw late',
    NativeProbeActualMetadata.degree_half_eventually (by norm_num : (0:ℝ)≤83/100),
    NativeProbeActualMetadata.degree_half_eventually (LateAuxiliaryExecutionArithmetic.auxDegree late').1.le,
    points cp src,InputDegreeScale.sizeTop.eventually_ge_atTop 2048]
    with N hm ha dm da point big
  intro n m dn du S T large jp env pool z v native
  have odd (i : FieldSlot N.size) : Odd (LateOpenedFamilyBudget.levels n m i+2) := by
    cases i with
    | none => change Odd (n+2); rw [dn]; exact (ActualFieldDegree.rounding _).1
    | some i => change Odd (m+2); rw [du]; exact (ActualFieldDegree.rounding _).1
  apply finitePrice native (fun i=>point (native i) (odd i)) big le_rfl
  · intro i
    cases i with
    | none => change 2*(n+2)≤N.size; rw [dn]; exact dm
    | some i => change 2*(m+2)≤N.size; rw [du]; exact da
  · intro i t
    cases i with
    | none => exact hm n dn S large env z.val z.property t
    | some i => exact ha m du T jp pool (v i).val (v i).property t

open LateOpenedProbePayoff (Data TupleRate netFloor mean)

/-- The returned fields, rather than the all-polynomial source family,
provide the precise conditional tape bound used in the stopped payoff. -/
theorem onPhysicalFields {k : ℕ} (late : 15≤k) {c : ℝ} (cp : 0<c) (src : ProbeTowerAbsolutePool.Sources c) :
    ∀ᶠ N : ℕ in atTop,∀n m : ℕ,n+2=mainDegree N → m+2=fieldDegree k N →
    ∀ [NeZero N] (D : Data k N n m), LateOpenedProbeMask.ProbePrice D := by
  filter_upwards [actual cp src late] with N bound
  intro n m nd md nz D
  exact bound n m nd md D.main D.auxSeed D.large D.positiveBits D.env D.auxEnv D.z D.aux

theorem payoff {k : ℕ} (late : 15≤k) {c : ℝ} (cp : 0<c) (src : ProbeTowerAbsolutePool.Sources c) :
    ∀ᶠ N : ℕ in atTop,∀(u v : ℕ) [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],u*v=N →
    ∀n m : ℕ,n+2=mainDegree (u*v) → m+2=fieldDegree k (u*v) →
    ∀ D : Data k (u*v) n m,D.usable → TupleRate D → netFloor (u*v)≤mean D := by
  filter_upwards [onPhysicalFields late cp src] with N bound
  intro u v hu hv nz e n m nd md D usable rate
  subst N
  exact LateOpenedProbePayoff.usableFloor D usable (bound n m nd md D) rate

end BitAbsoluteProbeSupply
set_option linter.hashCommand false in
#print axioms BitAbsoluteProbeSupply.pointPrice
set_option linter.hashCommand false in
#print axioms BitAbsoluteProbeSupply.finitePrice
set_option linter.hashCommand false in
#print axioms BitAbsoluteProbeSupply.onPhysicalFields
set_option linter.hashCommand false in
#print axioms BitAbsoluteProbeSupply.payoff
