module

public import PhysicalFieldsSupply
public import NativeProbePhysicalSlots
import all OriginalPhysicalSetupCoverage

@[expose] public section

/-! Astra 6.2. Convert the tuple returned by the actual field guards to
the ordered slots of the pivot executor. Each slot keeps exactly its
original prime, offset, coefficients and centered binary polynomial. -/
noncomputable section
namespace PhysicalReturnedSlots
open Finset Filter Real PhysicalNativeSetup PhysicalPivotCoverage
open FifthIncoming FifthIncomingPublic FifthWindowCase
open AuxiliaryPrintedProfile AuxiliaryPrintedFieldSupply AuxiliaryPrintedScales
open OriginalAuxiliaryPool OriginalPhysicalSetupPool OriginalPhysicalSetupCoverage
open OriginalPhysicalSetupSelected (Seeds)
open MainInternalChildLoop (Outcome)
open FieldIncidences (Form)
open PhysicalFieldSetup (ValidField)
open NativeProbePhysicalSlots (initialized initialized_admitted initialized_clean)
open scoped Classical BigOperators
open private indexedWitness from OriginalPhysicalSetupCoverage
set_option maxHeartbeats 3500000
set_option maxRecDepth 19000
variable {N n m : ℕ} [NeZero N]

def auxSupport (N m : ℕ) (x : FieldDraw) := x.1∈fieldPrimes (height d N) ∧
  x.2.1∈offsets (height d N) ∧ AuxiliaryExecutedHeight.Supported N x.2.2 ∧ x.2.2.length=m+2

def rawSlot (S : Seeds N n m) (x : FieldDraw) : Slot N m S.auxBinary :=
  ⟨S.auxBase,x.1,x.2.1,x.2.2,0⟩

def slot (S : Seeds N n m) (x : FieldDraw) := initialized (rawSlot S x)

theorem admitted (S : Seeds N n m) (x : FieldDraw) (support : auxSupport N m x)
    {v : Form (m+2)} (ran : physical (N:=N) S.auxBase.form x=.row v) :
    (slot S x).admitted := by
  have f:=PhysicalFieldSetup.returned x.1 x.2.1 (S.auxBase.form x.1 x.2.1) x.2.2 v ran
  exact initialized_admitted _ ⟨support.1,support.2.1,f.qUnit,support.2.2.1,support.2.2.2,f.complete,dvd_zero _⟩
    S.auxMonic S.auxIrreducible S.auxDegree

theorem returned_admitted (S : Seeds N n m) (a : FieldDraw)
    (as : List FieldDraw) {f : Form (n+2)} {fs : List (Form (m+2))}
    (support : ∀x∈as,auxSupport N m x)
    (ran : execute (physical (N:=N) S.mainBase.form) (physical (N:=N) S.auxBase.form) a as=.row (f,fs))
    (i : Fin as.length) : (slot S (as.get i)).admitted := by
  have member : as.get i∈as := List.mem_iff_get.mpr ⟨i,rfl⟩
  have all:= (OriginalPhysicalSetupPool.returned _ _ _ _ _ _ ran).2
  obtain ⟨v,_,ok⟩:=indexedWitness all member
  exact admitted S _ (support _ member) ok

def poolFrom (S : Seeds N n m) (deg : m+2=ActualFieldDegree.degree d N) (a : FieldDraw)
    (as : List FieldDraw) {f : Form (n+2)} {fs : List (Form (m+2))}
    (support : ∀x∈as,auxSupport N m x)
    (ran : execute (physical (N:=N) S.mainBase.form) (physical (N:=N) S.auxBase.form) a as=.row (f,fs)) :
    Pool N where
  m:=m
  degree:=deg
  binary:=S.auxBinary
  monic:=S.auxMonic
  irreducible:=S.auxIrreducible
  binaryDegree:=S.auxDegree
  k:=as.length
  slot i:=slot S (as.get i)
  admitted i:=returned_admitted S a as support ran i

theorem covers (S : Seeds N n m) (deg : m+2=ActualFieldDegree.degree d N) (a : FieldDraw)
    (as : List FieldDraw) {f : Form (n+2)} {fs : List (Form (m+2))}
    (support : ∀x∈as,auxSupport N m x)
    (ran : execute (physical (N:=N) S.mainBase.form) (physical (N:=N) S.auxBase.form) a as=.row (f,fs))
    (consumer : ¬missing N S.auxBase.form as) :
    (poolFrom S deg a as support ran).covers := by
  intro q pr _ top
  have eligible : q∈OriginalAuxiliaryCoverage.allowed N :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.one_le,(firstCap N) ▸ top⟩,pr⟩
  have found : ∃x∈as,¬OriginalAuxiliaryCoverage.bad N S.auxBase.form q x := by
    by_contra! fail
    exact consumer ⟨q,eligible,fail⟩
  obtain ⟨x,hx,clean⟩:=found
  obtain ⟨i,hit⟩:=List.mem_iff_get.mp hx
  refine ⟨i,?_⟩
  change (initialized (rawSlot S (as.get i))).clean q
  rw [initialized_clean,hit]
  exact clean

end PhysicalReturnedSlots
