module

public import LateAuxiliaryOrderedPivot
public import LateAuxiliaryPivotQueue
public import RetainedPivotTasks
import all FifthIncomingDebit

@[expose] public section

/-! Astra 6.2. Execute the ordered physical pivot queue at the actual
limiting base, directly from the verified retained rational lists. -/
noncomputable section
namespace LateAuxiliaryRoutedPivot
open Filter Real Finset FifthIncoming FifthIncomingPublic LateAuxiliarySchedule
open LateAuxiliaryExecutedSchedule (firstCap rest)
open LateAuxiliaryExecutionCounts (good)
open LateAuxiliaryRecursiveSearch (status)
open LateAuxiliaryOrderedPivot (Draw LocalTape trial supported)
open LateAuxiliaryPivotQueue (demanded covered)
open MainInternalChildLoop (Outcome)
open MainParentChildIncidences (tapeForm)
open MainInternalDepthFirst (budgetScale)
open KalaiAdaptiveTranscript
open PrivateWordProduct (Records)
open IntegerInputScales
open scoped Classical Topology
open private decoded from FifthIncomingDebit
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 4096

variable {j N n l : ℕ} [NeZero N] {I : Type} [Fintype I] {Obs Res : Type*}

abbrev Book (fields : I→Draw) (L : Log Obs Records Res l) :=
  RetainedPivotTasks.Tape (LocalTape j N fields) (demanded j N L)

def run (fields : I→Draw) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : I→ℤ)
    (indices : List I) (L : Log Obs Records Res l) (bits : Book (j:=j) (N:=N) fields L) :=
  RetainedPivotTasks.run (LocalTape j N fields) (trial (j:=j) (N:=N) fields f bad) indices (demanded j N L) bits
theorem run_price (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : GuardedCantorRecognition.PublishedFibres) {j : ℕ} (late : 12≤j) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],∀n : ℕ,n+2=fieldDegree j N →
    (∀q : ℕ,q.Prime → q≤LateAuxiliaryPoolBudget.upper N → ¬q∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : BaseFamily N n (fieldHeight j N) B₂) (jp : 0<N.size),
    ∀ {I : Type} [Fintype I] (fields : I→Draw) (bad : I→ℤ) (indices : List I),
    (∀i∈indices,supported (fields i) j N n) →
    (∀p : ℕ,p.Prime → baseCut j N<p → p≤LateAuxiliaryPoolBudget.upper N → ∃i∈indices,
      let z:=fields i
      PhysicalAcceptedMoments.accept (N:=N) z.1 z.2.1 (base.form z.1 z.2.1) z.2.2 ∧
        good j N z.1 z.2.1 (first j) (.source p) (base.form z.1 z.2.1) z.2.2
          (status j N base.form jp (rest j)) jp) →
    ∀ {Obs Res : Type*} {l : ℕ} (L : Log Obs Records Res l),
      covered N L →
      PrivateVirtualUniform.prob (fun bits : Book (j:=j) (N:=N) fields L=>
        (run (j:=j) (N:=N) fields base.form bad indices L bits).failedFlag=true)≤exp (-H N) := by
  filter_upwards [LateAuxiliaryExecutedOriginal.physical rh grh lpp late,LateAuxiliaryPoolBudget.both] with N phys budget
  intro nz n deg rough B₂ mon irr bd base jp I fi fields bad indices supports cover Obs Res l L valid
  have positivity : 0<budgetScale N := by unfold budgetScale; positivity
  have cap := LateAuxiliaryPivotQueue.size j N L valid
  refine (RetainedPivotTasks.failPrice (LocalTape j N fields) (trial (j:=j) (N:=N) fields base.form bad)
      positivity indices (demanded j N L) ?_).trans
    ((div_le_div_of_nonneg_right (Nat.cast_le.mpr cap) (Nat.cast_nonneg _)).trans budget.2)
  intro p needed
  obtain ⟨bounds,pp⟩:=mem_filter.mp (LateAuxiliaryPivotQueue.in_range j N L valid p needed)
  obtain ⟨p0,p1⟩:=mem_Ioc.mp bounds
  obtain ⟨i,mem,accept,good⟩:=cover p pp p0 p1
  let z:=fields i
  obtain ⟨hQ,hr,sup,len⟩:=supports i mem
  let old:=PhysicalFieldSetup.returned _ _ _ _ _ accept
  have done := (decoded len).mp old.complete
  refine ⟨i,mem,?_⟩
  have h := phys n deg rough B₂ mon irr bd base jp z.1 hQ z.2.1 hr z.2.2 sup done accept p pp p0
    (p1.trans (firstCap j N).symm.le) good (bad i)
  have setup : PhysicalFieldSetup.run (N:=N) z.1 z.2.1 (base.form z.1 z.2.1) z.2.2=
      .row (tapeForm z.1 z.2.1 (base.form z.1 z.2.1) z.2.2) := accept
  have eq (bits : LocalTape j N fields p i) : trial (j:=j) (N:=N) fields base.form bad p i bits =
      LateAuxiliaryExecutedTree.source j N z.1 z.2.1 p (tapeForm z.1 z.2.1 (base.form z.1 z.2.1) z.2.2) (bad i) bits := by
    unfold trial
    change (match PhysicalFieldSetup.run (N:=N) z.1 z.2.1 (base.form z.1 z.2.1) z.2.2 with
      | .failed => Outcome.failed
      | .factor d hd => Outcome.factor d hd
      | .row F => LateAuxiliaryExecutedTree.source j N z.1 z.2.1 p F (bad i) bits)=_
    rw [setup]
  simp_rw [eq]
  exact h

end LateAuxiliaryRoutedPivot
set_option linter.hashCommand false in
#print axioms LateAuxiliaryRoutedPivot.run_price
