module

public import LateUniformProbeFamily

@[expose] public section

/-! Astra 6.2. The exact original late physical field tuple supplies the
single uniform-width literal probe book at the printed failure price. -/
noncomputable section
namespace LateUniformPhysicalProbes
open Filter Finset NativeInitializedField NativeMixedLedger
open LateAuxiliarySchedule FifthIncoming FifthWindowCase
open FifthIncomingNormalization (M)
open NativeLateMainJointLaw (Tape)
open LateOpenedFieldColumns (Seed)
open LateOpenedFamilyBudget (proposals fromMain fromAux AuxDraw)
open LateUniformProbeFamily (width finitePrice)
open NativeProbeRejectionTable (Bad)
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option synthInstance.maxSize 5000

theorem actual {c : ℝ} (cp : 0<c) (src : PhysicalProbeSourceLaw.Sources c) {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀n m : ℕ,n+2=mainDegree N → m+2=fieldDegree k N →
    ∀(S : Seed N n (M N)) (T : Seed N m (fieldHeight k N))
    (large : 64≤N.size) (jp : 0<N.size) (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N))
    (z : {z : Tape // z∈(NativeLateMainJointLaw.law k N (M N) (n+2) large env).support})
    (v : Fin N.size→AuxDraw k N m jp pool),
    let native:=proposals (fromMain S large env z) (fun i=>fromAux T jp pool (v i))
    PrivateVirtualUniform.prob (fun t : LateUniformProbeFamily.Tape native=>
      Bad (LateUniformProbeFamily.Good native) (LateUniformProbeFamily.run native t))≤1/64 := by
  have late' : 12≤k := by omega
  filter_upwards [LateOpenedFieldColumns.main late,LateOpenedFieldColumns.auxiliaryRaw late',
    NativeProbeActualMetadata.degree_half_eventually (by norm_num : (0:ℝ)≤83/100),
    NativeProbeActualMetadata.degree_half_eventually (LateAuxiliaryExecutionArithmetic.auxDegree late').1.le,
    NativeProbePrintedBudget.eventuallyWide c,InputDegreeScale.sizeTop.eventually_ge_atTop 2048]
    with N hm ha dm da wide big
  intro n m dn du S T large jp env pool z v native
  have odd (i : FieldSlot N.size) : Odd (LateOpenedFamilyBudget.levels n m i+2) := by
    cases i with
    | none => change Odd (n+2); rw [dn]; exact (ActualFieldDegree.rounding _).1
    | some i => change Odd (m+2); rw [du]; exact (ActualFieldDegree.rounding _).1
  have setup (i : FieldSlot N.size) : ∃β,NativeProbeIdealField.Analytic (native i) (width N) c β := by
    have room :=  wide (native i) (width N)
    obtain ⟨β,stark,lo⟩:=src (native i) (width N) (odd i) room
    exact ⟨β,⟨odd i,room,stark,lo⟩⟩
  choose β analytic using setup
  apply finitePrice native cp analytic big le_rfl
  · intro i
    cases i with
    | none => change 2*(n+2)≤N.size; rw [dn]; exact dm
    | some i => change 2*(m+2)≤N.size; rw [du]; exact da
  · intro i t
    cases i with
    | none => exact hm n dn S large env z.val z.property t
    | some i => exact ha m du T jp pool (v i).val (v i).property t

end LateUniformPhysicalProbes
set_option linter.hashCommand false in
#print axioms LateUniformPhysicalProbes.actual
