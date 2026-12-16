module

public import LateAuxiliaryPoolBudget
public import PublicPivotFinishLaw
import all FifthIncomingDebit

@[expose] public section

/-! Astra 6.2. An ordered pivot call on an already generated late field
pool uses the real fresh-rank source transaction. A setup factor is
absorbing. Only probability uses a recursively good witness field. -/
noncomputable section
namespace LateAuxiliaryOrderedPivot
open Filter Real Finset FifthIncoming FifthIncomingPublic LateAuxiliarySchedule
open LateAuxiliaryExecutedSchedule (firstCap rest)
open LateAuxiliaryExecutedTree (SourceTape FamilyTape Key pointMode searchDomain)
open LateAuxiliaryExecutionCounts (good)
open LateAuxiliaryRecursiveSearch (status)
open LateAuxiliaryExecutedFrame (FrameTape)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open FifthPrintedStoppedSource (Block)
open PrivateWordProduct (Records)
open MainParentChildIncidences (tapeForm)
open MainInternalDepthFirst (budgetScale)
open KalaiAdaptiveTranscript RetainedPivotQueue FifthOwnRawSearch IntegerInputScales
open scoped Classical Topology
open private decoded from FifthIncomingDebit
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4096

private instance frameLive {j N : ℕ} {R : Row} {D : Finset FieldIncidences.Point} {A : Type} [Nonempty A] :
    Nonempty (FrameTape j N R D A) := by
  letI : Nonempty (Fin (rankSpace D.card)) := ⟨⟨0,Nat.pow_pos (by decide)⟩⟩
  unfold FrameTape RoutedSourceTransaction.SearchTape RoutedSourceTransaction.RankBlock Block
  infer_instance

private instance familyLive (j N Q r : ℕ) : ∀rows,Nonempty (FamilyTape j N Q r rows)
  | [] => ⟨PUnit.unit⟩
  | _::rs => by
    letI := familyLive j N Q r rs
    exact ⟨(Classical.choice inferInstance,fun _=>Classical.choice frameLive)⟩

abbrev Draw := OriginalAuxiliaryPool.FieldDraw

abbrev LocalTape {I : Type} (j N : ℕ) (fields : I→Draw) (p : ℕ) (i : I) :=
  SourceTape j N (fields i).1 (fields i).2.1 p

instance localLive {I : Type} (j N : ℕ) (fields : I→Draw) (p : ℕ) (i : I) :
    Nonempty (LocalTape j N fields p i) := frameLive

variable {j N n : ℕ} [NeZero N] {I : Type} [Fintype I]
variable (fields : I→Draw) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
variable (bad : I→ℤ)

def trial (p : ℕ) (i : I) (bits : LocalTape j N fields p i) : Outcome N Word :=
  let z := fields i
  match PhysicalFieldSetup.run (N:=N) z.1 z.2.1 (f z.1 z.2.1) z.2.2 with
  | .failed => Outcome.failed
  | .factor d hd => Outcome.factor d hd
  | .row F => LateAuxiliaryExecutedTree.source j N z.1 z.2.1 p F (bad i) bits

abbrev Book {Obs Res : Type*} {l : ℕ} (L : Log Obs Records Res l) :=
  RetainedPivotExecution.Tape (N:=N) (LocalTape j N fields) L

def run {Obs Res : Type*} {l : ℕ} (indices : List I) (L : Log Obs Records Res l)
    (bits : Book (j:=j) (N:=N) fields L) :=
  RetainedPivotExecution.run (LocalTape j N fields) (trial (j:=j) (N:=N) fields f bad) indices L bits

def supported (z : Draw) (j N n : ℕ) :=
  z.1∈fieldPrimes (fieldHeight j N) ∧ z.2.1∈offsets (fieldHeight j N) ∧
    AuxiliaryExecutedHeight.Supported N z.2.2 ∧ z.2.2.length=n+2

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
      (∀p∈demanded N L,p.Prime ∧ baseCut j N<p ∧ p≤LateAuxiliaryPoolBudget.upper N) →
      PrivateVirtualUniform.prob (fun bits : Book (j:=j) (N:=N) fields L=>
        (run (j:=j) (N:=N) fields base.form bad indices L bits).failedFlag=true)≤exp (-H N) := by
  filter_upwards [LateAuxiliaryExecutedOriginal.physical rh grh lpp late,LateAuxiliaryPoolBudget.both] with N phys budget
  intro nz n deg rough B₂ mon irr bd base jp I fi fields bad indices supports cover Obs Res l L keys
  have positivity : 0<budgetScale N := by unfold budgetScale; positivity
  have cap : (demanded N L).length≤LateAuxiliaryPoolBudget.upper N := by
    have incl : (demanded N L).toFinset⊆Finset.Icc 1 (LateAuxiliaryPoolBudget.upper N) := by
      intro p hp
      obtain ⟨pp,_,h⟩:=keys p (List.mem_toFinset.mp hp)
      exact mem_Icc.mpr ⟨pp.pos,h⟩
    have h := card_le_card incl
    rw [Nat.card_Icc,List.toFinset_card_of_nodup (unique N L)] at h
    omega
  refine (PublicPivotFinishLaw.abort_price (LocalTape j N fields) (trial (j:=j) (N:=N) fields base.form bad)
      indices L positivity ?_).trans ((div_le_div_of_nonneg_right (Nat.cast_le.mpr cap) (Nat.cast_nonneg _)).trans budget.2)
  intro p needed
  obtain ⟨pp,p0,p1⟩:=keys p needed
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

end LateAuxiliaryOrderedPivot
set_option linter.hashCommand false in
#print axioms LateAuxiliaryOrderedPivot.run_price
