module

public import PhysicalReturnedSlots
public import NativeProbeCheckedFamily
import all OriginalPhysicalSetupCoverage

@[expose] public section

/-! Astra 6.2. Construct the main-field context from its actual returned
integer form and its native bad-prime integer, and carry the physical
guard witnesses of every returned field into probe initialization. -/
noncomputable section
namespace PhysicalReturnedMain
open PhysicalNativeSetup NativeInitializedField NativeProbePhysicalSlots
open NativeProbeCheckedFamily PhysicalReturnedSlots
open FifthIncoming FifthIncomingPublic FifthWindowCase MainTopRecursiveInterface
open FifthIncomingNormalization (M)
open OriginalAuxiliaryPool OriginalPhysicalSetupPool
open OriginalPhysicalSetupSelected (Seeds)
open AuxiliaryPrintedScales AuxiliaryPrintedProfile
open MainParentChildIncidences (tapeForm)
open OriginalMainLocalCount (fieldForm)
open PrivateAddressedSlots FieldIncidences MainInternalChildLoop
open scoped Classical BigOperators
open private indexedWitness from OriginalPhysicalSetupCoverage
set_option maxRecDepth 22000
set_option maxHeartbeats 3700000
variable {N n m : ℕ} [NeZero N]

def mainSupport (N n : ℕ) (a : FieldDraw) := a.1∈fieldPrimes (M N) ∧ a.2.1∈offsets (M N) ∧
  MainExecutedNormHeight.Supported N a.2.2 ∧ a.2.2.length=n+2

def context (S : Seeds N n m) (deg : n+2=mainDegree N) (a : FieldDraw) (reserve : ℚ) : Context N :=
  let A:=asInternal deg S.mainMonic S.mainIrreducible S.mainDegree S.mainBase
  let f:=tapeForm a.1 a.2.1 (fieldForm A a.1 a.2.1) a.2.2
  ⟨n,A,a.1,a.2.1,a.2.2,NativeSylvester.bad n (NativeSampledPolynomial.ofForm f) 1,reserve⟩

theorem original_form (S : Seeds N n m) (deg : n+2=mainDegree N) (a : FieldDraw) (reserve : ℚ)
    (supp : mainSupport N n a) :
    fieldForm (context S deg a reserve).fieldData a.1 a.2.1=S.mainBase.form a.1 a.2.1 := by
  rw [OriginalMainLocalCount.fieldForm_at _ supp.1 supp.2.1]
  rfl

theorem admissible (S : Seeds N n m) (deg : n+2=mainDegree N) (a : FieldDraw) (reserve : ℚ)
    (supp : mainSupport N n a) {f : Form (n+2)} (done : physical (N:=N) S.mainBase.form a=.row f) :
    PhysicalRetainedLedger.admissible (context S deg a reserve) := by
  have v:=PhysicalFieldSetup.returned a.1 a.2.1 _ a.2.2 _ done
  let X:=context S deg a reserve
  let F:=NativePhysicalPrepared.proposal X supp.1 supp.2.1
  exact ⟨supp.1,supp.2.1,v.qUnit,supp.2.2.2,v.complete,NativeSylvesterGood.lead_dvd F 1⟩

theorem main_return (S : Seeds N n m) (deg : n+2=mainDegree N) (a : FieldDraw) (reserve : ℚ)
    (supp : mainSupport N n a) {f : Form (n+2)} (done : physical (N:=N) S.mainBase.form a=.row f) :
    NativeProbeCheckedFamily.mainSetup (context S deg a reserve) := by
  refine ⟨f,?_⟩
  change PhysicalFieldSetup.run (N:=N) a.1 a.2.1 (fieldForm (context S deg a reserve).fieldData a.1 a.2.1) a.2.2=_
  rw [original_form S deg a reserve supp]
  exact done

theorem bad (S : Seeds N n m) (deg : n+2=mainDegree N) (a : FieldDraw) (reserve : ℚ)
    (xm : PhysicalRetainedLedger.admissible (context S deg a reserve)) :
    (context S deg a reserve).bad=NativeProbeParameters.bad (PhysicalNativeSetup.main (context S deg a reserve) xm) := rfl

theorem aux_returns (S : Seeds N n m) (deg : m+2=ActualFieldDegree.degree d N) (a : FieldDraw)
    (as : List FieldDraw) {f : Form (n+2)} {fs : List (Form (m+2))}
    (support : ∀x∈as,auxSupport N m x)
    (ran : execute (physical (N:=N) S.mainBase.form) (physical (N:=N) S.auxBase.form) a as=.row (f,fs)) :
    NativeProbeCheckedFamily.auxSetup (poolFrom S deg a as support ran) := by
  intro i
  have all:=(OriginalPhysicalSetupPool.returned _ _ _ _ _ _ ran).2
  have mem : as.get i∈as := List.mem_iff_get.mpr ⟨i,rfl⟩
  obtain ⟨v,_,good⟩:=indexedWitness all mem
  exact ⟨v,good⟩

end PhysicalReturnedMain
