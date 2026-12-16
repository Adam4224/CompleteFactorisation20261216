module

public import LateUniformPhysicalProbes
public import LateAuxiliaryRoutedPool
import all FifthIncomingDebit
import all OriginalPhysicalSetupCoverage
import all OriginalPhysicalSetupPool

@[expose] public section

/-! Astra 6.2. Use the unchanged auxiliary draws and the accepted main
proposal to prepare the probes consumed by the late retained ledger. -/
noncomputable section
namespace LateUniformOpenedProbes
open Filter Finset Real NativeInitializedField NativeMixedLedger
open LateAuxiliarySchedule FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization (M)
open LateOpenedFieldColumns (Seed)
open LateOpenedFamilyBudget (proposals fromMain fromAux AuxDraw)
open LateUniformProbeFamily (width)
open NativeLateMainJointLaw (Tape)
open OriginalAuxiliaryPool (FieldDraw)
open OriginalPhysicalSetupPool (auxRun physical)
open MainInternalChildLoop (Outcome)
open scoped Classical Topology
open private auxReturned from OriginalPhysicalSetupPool
open private indexedWitness from OriginalPhysicalSetupCoverage
open private decoded from FifthIncomingDebit
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 7900000
set_option synthInstance.maxSize 4096

abbrev trip (z : Tape) : FieldDraw := (z.1.1,z.1.2,z.2)

def auxiliaryDraws {k N m s : ℕ} {jp : 0<N.size} {pool : 0<envSize (fieldHeight k N)}
    (v : Fin s→AuxDraw k N m jp pool) : List FieldDraw := List.ofFn (fun i=>trip (v i).val)

theorem auxAccepted {k N m s : ℕ} [NeZero N] (T : Seed N m (fieldHeight k N))
    (jp : 0<N.size) (pool : 0<envSize (fieldHeight k N))
    (v : Fin s→AuxDraw k N m jp pool) (Fs : List (FieldIncidences.Form (m+2)))
    (ret : auxRun (physical (N:=N) T.base.form) (auxiliaryDraws v)=.row Fs) (i : Fin s) :
    let P:=fromAux T jp pool (v i)
    ∃f,PhysicalFieldSetup.run (N:=N) P.Q P.r P.base P.tape=.row f := by
  have all:=auxReturned (physical (N:=N) T.base.form) (auxiliaryDraws v) Fs ret
  have inside : trip (v i).val∈auxiliaryDraws v := List.mem_ofFn.mpr ⟨i,rfl⟩
  obtain ⟨f,_,ok⟩:=indexedWitness all inside
  exact ⟨f,ok⟩

theorem complete {k N m s : ℕ} [NeZero N] (T : Seed N m (fieldHeight k N))
    (jp : 0<N.size) (pool : 0<envSize (fieldHeight k N))
    (v : Fin s→AuxDraw k N m jp pool) (Fs : List (FieldIncidences.Form (m+2)))
    (ret : auxRun (physical (N:=N) T.base.form) (auxiliaryDraws v)=.row Fs) (i : Fin s) :
    (v i).val.2=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (m+2) (v i).val.2) := by
  let P:=fromAux T jp pool (v i)
  obtain ⟨f,use⟩:=LateUniformOpenedProbes.auxAccepted T jp pool v Fs ret i
  have support := (mem_sigma.mp (v i).property).2
  have len := (LateInternalNormArguments.vectorSupport (Nat.pow_pos (by decide)) jp (m+2) (v i).val.2 support).1
  exact (decoded len).mp (PhysicalFieldSetup.returned P.Q P.r P.base P.tape f use).complete

theorem guards {k N n m s : ℕ} [NeZero N] (S : Seed N n (M N)) (T : Seed N m (fieldHeight k N))
    (large : 64≤N.size) (jp : 0<N.size) (env : 0<envSize (M N)) (pool : 0<envSize (fieldHeight k N))
    (z : {z : Tape // z∈(NativeLateMainJointLaw.law k N (M N) (n+2) large env).support})
    (v : Fin s→AuxDraw k N m jp pool) {Fm : FieldIncidences.Form (n+2)} {Fs : List (FieldIncidences.Form (m+2))}
    (main : physical (N:=N) S.base.form (trip z.val)=.row Fm)
    (aux : auxRun (physical (N:=N) T.base.form) (auxiliaryDraws v)=.row Fs)
    (out : LateUniformProbeFamily.Tuple (proposals (fromMain S large env z) (fun i=>fromAux T jp pool (v i)))) :
    NativeMixedPrepared.Family.Guards (LateUniformProbeFamily.family _ out) := by
  refine LateUniformProbeFamily.guards _ out ?_
  intro i
  cases i with
  | none=> exact ⟨Fm,main⟩
  | some i=> exact auxAccepted T jp pool v Fs aux i

theorem book : ∀ᶠ N : ℕ in atTop,∀k : ℕ,∀ (ns : FieldSlot k→ℕ)
    (P : (i : FieldSlot k)→Proposal N (ns i)) (out : LateUniformProbeFamily.Tuple P),
    Nonempty (NativeMixedPrepared.Family.ProbeBook (LateUniformProbeFamily.family P out)) := by
  filter_upwards [PhysicalPrintedProbeWidths.widths] with N geo
  intro k ns P out
  exact ⟨LateUniformProbeFamily.book P out geo⟩

end LateUniformOpenedProbes
set_option linter.hashCommand false in
#print axioms LateUniformOpenedProbes.guards
set_option linter.hashCommand false in
#print axioms LateUniformOpenedProbes.complete
