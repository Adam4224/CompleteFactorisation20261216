module

public import BitYSparseAuxiliary

@[expose] public section

/-! Weighted cost of building and solving the mounted sparse request
on the actual capture and pivot transcript, without external traffic
or word-volume assumptions. -/
namespace BitYSparse
open Filter Real IntegerInputScales
open LateOpenedProbePayoff (Data)
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers numbers)
open BitPublicFinalCursor (Raw)
open BitPublicPivotDebit (SourceForm)
open BitPublicSparseReserve (pack markWidthWith)
open NativePhysicalPrepared (Returned)
open LateAuxiliarySchedule (base fieldDegree)
open FifthWindowCase (mainDegree)
open BitSparseResidentLayout (addressWidth reachedFrame)
open BitPublicPaidTerminal (numericalRows)
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

theorem estimate {k : ℕ} (late : 15≤k) {η : ℝ} (hp : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (n m : ℕ), n+2=mainDegree N → m+2=fieldDegree k N →
    ∀ (D : Data k N n m) (out : D.Probes) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
      (a : FieldSlot N.size→ProbeNumbers)
      (known : ∀i,a i=numbers (D.P i) (LateUniformProbeFamily.width N))
      (form : SourceForm D) (log : Returned (Raw (k:=k) (N:=N))) (ws : PivotData D) (tail : List Bool),
    Entered D rh grh a form log ws tail →
    let F := BitPublicResidentField.family D out a known
    let q := BitFlagMountedCall.build 0 F (numericalRows k N log) (pack D ws)
    let j := markWidthWith k N n m a
    let A := addressWidth (reachedFrame q.1.2 j)
    ((q.2+(A+1)*(BitSparsePaidMounted.solve q.1.2 j tail).work:ℕ):ℝ) ≤ exp ((2*base k+η)*H N) := by
  filter_upwards [entered_rate late hp (Small.main.add (Small.aux k)),
    private_price late,auxiliary_price late] with N rate priv aux
  intro inst n m dn dm D out rh grh a known form log ws tail seen
  refine rate n m dn dm D out rh grh a known form log ws tail seen ?_ ?_
  · intro p prime le x y word hit
    exact (priv D rh grh a p prime le x y word hit).trans (Nat.le_add_right _ _)
  · intro p pos i x y word hit
    exact (aux D rh grh a form p pos i x y word hit).trans (Nat.add_le_add_right (Nat.le_add_left _ _) _)

end BitYSparse
set_option linter.hashCommand false in
#print axioms BitYSparse.estimate
