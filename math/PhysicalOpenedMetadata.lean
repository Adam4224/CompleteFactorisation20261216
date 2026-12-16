module

public import PhysicalOpenedEpoch
public import NativeProbeActualMetadata

@[expose] public section

/-! Astra 6.2. On the sampler's continued output, the metadata budget
of the actual field family follows from its printed probe counts. -/
noncomputable section
namespace PhysicalOpenedMetadata
open Filter PhysicalOpenedEpoch PhysicalReturnedMain PhysicalReturnedSlots
open NativeProbeCheckedFamily NativeMixedLedger NativeInitializedField
open AuxiliaryPrintedScales AuxiliaryPrintedProfile ActualFieldDegree
open OriginalAuxiliaryPool OriginalPhysicalSetupPool PhysicalNativeSetup
open OriginalPhysicalSetupSelected (Seeds)
open FifthWindowCase FifthIncomingPublic FifthIncoming PhysicalColumnAllowance
open MainParentChildIncidences (tapeForm)
open FieldIncidences (Form)
open scoped Classical Topology
set_option maxRecDepth 21000
set_option maxHeartbeats 4500000

def Counts {N k : ℕ} (F : Family N k) := ∀j,F.probeCount j=NativeProbePrintedBudget.printedCount
  N.size (F.level j+2) (NativeProbeParameters.H (F.proposal j))

theorem support : ∀ᶠ N : ℕ in atTop,∀ [NeZero N],∀ (n m : ℕ) (S : Seeds N n m)
    (dn : n+2=mainDegree N) (dm : m+2=degree d N) (a : FieldDraw) (as : List FieldDraw)
    (su : mainSupport N n a) (sa : ∀x∈as,auxSupport N m x)
    {f : Form (n+2)} {fs : List (Form (m+2))}
    (ran : execute (physical (N:=N) S.mainBase.form) (physical (N:=N) S.auxBase.form) a as=.row (f,fs)),
    as.length=N.size → ∀ reserve : ℚ,
    ∀ p : Probes (initializedPool (P S dm a as sa ran)) (X S dn a reserve) (xm S dn a as su ran reserve),
    let Fam:=F S dn dm a as su sa ran reserve p
    (∀i : FieldSlot (P S dm a as sa ran).k,2*(Fam.level i+2)≤N.size) ∧
      ∀i t,((Fam.proposal i).form t).natAbs≤N := by
  filter_upwards [PhysicalFieldSetupCoefficients.main,PhysicalFieldSetupCoefficients.auxiliary,
    NativeProbeActualMetadata.degree_half_eventually (by norm_num : (0:ℝ)≤83/100),
    NativeProbeActualMetadata.degree_half_eventually constants.1.le,InputDegreeScale.sizeTop.eventually_ge_atTop 64]
    with N mainHeight auxHeight mainSize auxSize _big
  intro it n m S dn dm a as su sa f fs ran _len reserve p Fam
  let pool:=P S dm a as sa ran
  have half (i : FieldSlot pool.k) : 2*(Fam.level i+2)≤N.size := by
    cases i with
    | none => change 2*(n+2)≤N.size;rw [dn];exact mainSize
    | some i => change 2*(m+2)≤N.size;rw [dm];exact auxSize
  have heights (i : FieldSlot pool.k) (t : Fin (Fam.level i+2+1)) : ((Fam.proposal i).form t).natAbs≤N := by
    cases i with
    | none =>
      let v:=PhysicalFieldSetup.returned a.1 a.2.1 _ a.2.2 _ (mainRun S a as ran)
      change (tapeForm a.1 a.2.1 (OriginalMainLocalCount.fieldForm (X S dn a reserve).fieldData a.1 a.2.1) a.2.2 t).natAbs≤N
      rw [original_form S dn a reserve su]
      exact (mainHeight dn S.mainBase a.1 su.1 a.2.1 su.2.1 a.2.2 su.2.2.2 v.complete su.2.2.1 t).le
    | some i =>
      let v:=as.get i
      have mem : v∈as := List.mem_iff_get.mpr ⟨i,rfl⟩
      have ht:=sa v mem
      obtain ⟨out,done⟩:=aux_returns S dm a as sa ran i
      have fields := PhysicalFieldSetup.returned v.1 v.2.1 (S.auxBase.form v.1 v.2.1) v.2.2 out done
      change (tapeForm v.1 v.2.1 (S.auxBase.form v.1 v.2.1) v.2.2 t).natAbs≤N
      exact (auxHeight dm S.auxBase v.1 ht.1 v.2.1 ht.2.1 v.2.2 ht.2.2.2 fields.complete ht.2.2.1 t).le
  exact ⟨half,heights⟩

theorem actual : ∀ᶠ N : ℕ in atTop,∀ [NeZero N],∀ (n m : ℕ) (S : Seeds N n m)
    (dn : n+2=mainDegree N) (dm : m+2=degree d N) (a : FieldDraw) (as : List FieldDraw)
    (su : mainSupport N n a) (sa : ∀x∈as,auxSupport N m x)
    {f : Form (n+2)} {fs : List (Form (m+2))}
    (ran : execute (physical (N:=N) S.mainBase.form) (physical (N:=N) S.auxBase.form) a as=.row (f,fs)),
    as.length=N.size → ∀ reserve : ℚ,
    ∀ p : Probes (initializedPool (P S dm a as sa ran)) (X S dn a reserve) (xm S dn a as su ran reserve),
    let Fam:=F S dn dm a as su sa ran reserve p
    Counts Fam → metadata Fam≤N.size^10 := by
  filter_upwards [support,InputDegreeScale.sizeTop.eventually_ge_atTop 64] with N geo big
  intro it n m S dn dm a as su sa f fs ran len reserve p Fam count
  let pool:=P S dm a as sa ran
  have slotCount : pool.k≤N.size := len.le
  obtain ⟨half,heights⟩:=geo n m S dn dm a as su sa ran len reserve p
  exact NativeProbeActualMetadata.actual_from_height Fam big slotCount half heights
    (familyBad pool (X S dn a reserve) (xm S dn a as su ran reserve) p (PhysicalReturnedMain.bad S dn a reserve _) ) count
end PhysicalOpenedMetadata
#print axioms PhysicalOpenedMetadata.actual
