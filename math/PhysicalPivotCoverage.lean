module

public import PhysicalPivotRows
public import RetainedPivotBudget
public import AuxiliaryExecutedOriginal
import all FifthIncomingDebit

@[expose] public section

/-! Astra 6.2. The native auxiliary search on a supported covering
field tuple. Every pivot address comes from the retained main log.
No child-success premise is imposed on any recursive request. -/
noncomputable section
namespace PhysicalPivotCoverage
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open MainParentChildIncidences (tapeForm)
open AuxiliaryPrintedProfile AuxiliaryPrintedScales
open AuxiliaryPrintedFieldSupply AuxiliaryExecutedFrame AuxiliaryExecutedTree
open PhysicalPivotPool RetainedPivotQueue MainPrivateStoppedDriver MainPrivateScreenScan
open MainInternalDepthFirst (budgetScale)
open CantorPointCountFibres
open PrivateAddressedSlots KalaiClassLaw KalaiCompositeRow KalaiCompositeHalving
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open scoped Classical Topology
open private decoded from FifthIncomingDebit
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4096

structure Slot (N n : ℕ) (b : Polynomial (ZMod 2)) where
  base : BaseFamily N n (height d N) b
  Q : ℕ
  r : ℕ
  xs : List (Option ℤ)
  bad : ℤ

variable {N n : ℕ} {b : Polynomial (ZMod 2)}
def Slot.data (s : Slot N n b) : FieldData :=
  ⟨n+2,s.Q,s.r,tapeForm s.Q s.r (s.base.form s.Q s.r) s.xs,s.bad⟩

def Slot.admitted (s : Slot N n b) : Prop :=
  s.Q∈fieldPrimes (height d N) ∧ s.r∈offsets (height d N) ∧ IsUnit (s.Q:ZMod N) ∧
    AuxiliaryExecutedHeight.Supported N s.xs ∧ s.xs.length=n+2 ∧ none∉s.xs ∧
    s.data.form (Fin.last s.data.degree)∣s.bad

def Slot.clean (s : Slot N n b) (p : ℕ) : Prop :=
  ¬AuxiliaryCleanSource.failed first N p s.base.form (fun q=>status N s.base.form rest q.val) s.Q s.r s.xs

theorem lower_cutoff (N : ℕ) : baseCap N=2^baseBits N := by
  have val : a=(9614997/10000000:ℝ) := by
    norm_num [a,baseLevel,units,OneNorm.Auxiliary.base,OneNorm.Auxiliary.scale]
  unfold baseCap alphabet AuxiliaryPrintedScales.bits
  rw [val]
  rfl

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (lpp : LPPPointCountFibres) :
    ∀ᶠ N : ℕ in atTop,∀u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)] (_eq : u*v=N),
      MainPrivateGenusLimit.Rough N → ∀X : Context (u*v),PhysicalRetainedLedger.admissible X →
      ∀(m : ℕ) (caps : Caps) (book : ArrayBook X m) (I : Classes u v) (ends : Fin m→Classes u v),
      let L:=recorded m caps (tapes X book) I ends
      ∀n : ℕ,n+2=ActualFieldDegree.degree d N → ∀b₂ : Polynomial (ZMod 2),
      b₂.Monic → Irreducible b₂ → b₂.natDegree=n+2 → ∀ {F : Type} [Fintype F]
      (slots : F→Slot N n b₂) (fields : List F), (∀f∈fields,(slots f).admitted) →
      (∀p : ℕ,p.Prime → baseCap N<p → p≤parentCap first N → ∃f∈fields,(slots f).clean p) →
      let D:=fun f=>(slots f).data
      PrivateVirtualUniform.prob (fun a : Book D N L=>(execute D N fields L a).failedFlag=true)≤exp (-H N) := by
  filter_upwards [AuxiliaryExecutedOriginal.physical rh grh (publishedFibres lpp),
    PhysicalRetainedLedger.all_returns,RetainedPivotBudget.actual,FifthOwnSource.prices] with N sourcePrice live prices cutoff
  intro u v hu hv eq rough X xm m caps book I ends L n deg b₂ mo ir bd F fi slots fields admitted cover D
  have rangeFacts := (live u v eq rough X xm m caps book I ends).2.2
  have budget := prices u v eq rough X xm m caps book I ends
  have divide : ∀q : ℕ,q.Prime → q≤alphabet mainD 1024 N → ¬q∣N :=
    fun q prime bound=>rough q prime (bound.trans cutoff.2.1)
  have scalePos : 0<budgetScale N := by unfold MainInternalDepthFirst.budgetScale; positivity
  apply le_trans (PublicPivotFinishLaw.abort_price (LocalTape D N) (trial D N) fields L scalePos ?_) budget
  intro p needed
  obtain ⟨prime,lo,hi⟩ := rangeFacts p needed
  obtain ⟨f,mem,good⟩ := cover p prime ((lower_cutoff N).symm ▸ lo) hi
  obtain ⟨qOK,rOK,_,sup,len,complete,_⟩ := admitted f mem
  exact ⟨f,mem,sourcePrice n deg divide b₂ mo ir bd (slots f).base (slots f).Q qOK (slots f).r rOK (slots f).xs
    sup ((decoded len).mp complete) p prime ((lower_cutoff N).symm ▸ lo) hi good (slots f).bad⟩
end PhysicalPivotCoverage
