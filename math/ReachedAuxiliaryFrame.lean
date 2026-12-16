module

public import ReachedFloorTrialDraft
public import LateAuxiliaryFloorPool
public import Batteries.Tactic.OpenPrivate
import all LateMainSourceWork

@[expose] public section

/-! Open the actual auxiliary rank, guarded reports and positional children. -/
noncomputable section
namespace ReachedAuxiliaryFrame

open ReachedProductMeanDraft
open FairStoppedSuffix FairStoppedSuffix.Reader
open AuxiliaryExecutedCounters (Calls counted)
open AuxiliaryExecutedFrame (Mode restore)
open MainInternalChildLoop (Outcome Tape ordered)
open MainInternalRequestLoop (Word)
open FifthPrintedGateWiring (Report reject)
open FifthRecursiveSourceTransaction (Result)
open FifthPrintedStoppedSource (rawFromInverse)
open LateAuxiliaryFloorRank (D Block residue)
open LateAuxiliarySchedule (Row baseCut childAt fieldHeight widthAt)
open LateAuxiliaryExecutedFrame (FrameTape)
open LateAuxiliaryRawQuota (inverse)
open RoutedSourceTransaction (algebraicCap candidateCap)
open AuxiliaryExecutedArguments (rational algebraic)
open AuxiliaryExecutedGatePrice (Coins)
open private erase from LateMainSourceWork
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 26000
set_option synthInstance.maxHeartbeats 450000

abbrev Rank (j N : ℕ) (R : Row) (m : Mode) (Q r : ℕ) :=
  Fin (FifthOwnRawSearch.rankSpace (D j N R m Q r).card)

def childRead {N : ℕ} (base : ℕ) (bad : ℤ) (v : ℕ×ℕ)
    (child : ∀ q : ℕ,ZMod q → Reader (Outcome N Word)) (a : Report) :
    Reader (Outcome N (List Word)) :=
  ReachedFloorTrialDraft.childrenReader (fun q => child q (FifthSourceIncidence.pointSlope q v))
    (N.size+1) (ordered base bad a.factors)

def childBook {N : ℕ} {C : Type} (base : ℕ) (bad : ℤ) (v : ℕ×ℕ)
    (child : ∀ q : ℕ,ZMod q → C → Outcome N Word) (a : Report) (t : Tape C (N.size+1)) :=
  (MainInternalChildLoop.run (AuxiliaryExecutedFrame.dispatchChild child v)
    (N.size+1) (ordered base bad a.factors) t ()).2

def atRank (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N : ℕ) (R : Row) (m : Mode) (Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n)
    (bad : ℤ) (child : ∀ q : ℕ,ZMod q → Reader (Outcome N Word))
    (rank : Rank j N R m Q r) : Reader (Result N Unit) :=
  match PhysicalStripRank.decode m.prime (fieldHeight j N) (widthAt j R N)
      Q r (residue Q r m).val rank.val with
  | none => .done ⟨reject,(),.failed⟩
  | some v =>
    let y := baseCut j N
    let Y := childAt j R N
    let a := rational m.tag Q r v
    let b := algebraic m.parent F v
    ReachedFloorTrialDraft.pointReader N m.prime y Y a b v
      (ReachedFloorTrialDraft.rational rh grh N y a) (ReachedFloorTrialDraft.rational rh grh N Y b)
      (childRead y bad v child)

def trial (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N : ℕ) (R : Row) (m : Mode) (Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n)
    (bad : ℤ) (child : ∀ q : ℕ,ZMod q → Reader (Outcome N Word)) : Reader (Result N Unit) :=
  (ReachedStripDigit.read (M:=fieldHeight j N) (V:=widthAt j R N) (Q:=Q) (r:=r) rh grh
    (residue Q r m) (congrArg Finset.card (LateAuxiliaryFloorRank.domain m _ _ Q r).symm)).bind
    (atRank rh grh j N R m Q r F bad child)

theorem trial_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N : ℕ) (R : Row) (m : Mode) (Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    {C : Type} [Fintype C] [Nonempty C]
    (reader : ∀ q : ℕ,ZMod q → Reader (Outcome N Word))
    (book : ∀ q : ℕ,ZMod q → C → Outcome N Word)
    (childLaw : ∀ q s, ∀ pay : Outcome N Word → ℝ, (reader q s).mean pay =
      avg (fun c => pay (book q s c))) (pay : Result N Unit → ℝ) :
    (trial rh grh j N R m Q r F bad reader).mean pay =
      avg (fun t : Block j N R m Q r C => pay (LateAuxiliaryFloorRank.trial j N R m Q r F bad book t)) := by
  letI : Nonempty (Tape C (N.size+1)) := MainInternalRecursiveExecution.tapeNonempty C _
  let y := baseCut j N
  let Y := childAt j R N
  let T := Coins N y × (Coins N Y × Tape C (N.size+1))
  have at_mean (rank : Rank j N R m Q r) :
      (atRank rh grh j N R m Q r F bad reader rank).mean pay = avg (fun t : T =>
        pay (LateAuxiliaryFloorRank.trial j N R m Q r F bad book (rank,t))) := by
    cases h : PhysicalStripRank.decode m.prime (fieldHeight j N) (widthAt j R N)
        Q r (residue Q r m).val rank.val with
    | none => simp only [atRank,LateAuxiliaryFloorRank.trial,h,Option.elim,mean,avg_const]
    | some v =>
      simp only [atRank,LateAuxiliaryFloorRank.trial,h,Option.elim]
      let a := rational m.tag Q r v
      let b := algebraic m.parent F v
      let rb := AuxiliaryExecutedGatePrice.report N y a
      let ab := AuxiliaryExecutedGatePrice.report N Y b
      let cb := childBook y bad v book
      change (ReachedFloorTrialDraft.pointReader N m.prime y Y a b v
        (ReachedFloorTrialDraft.rational rh grh N y a) (ReachedFloorTrialDraft.rational rh grh N Y b)
        (childRead y bad v reader)).mean pay = avg (fun t : T =>
          pay (ReachedFloorTrialDraft.fixed N m.prime y Y a b v (rb t.1) (ab t.2.1)
            (cb (ab t.2.1) t.2.2)))
      exact ReachedFloorTrialDraft.point_mean N m.prime y Y a b v rb ab cb
        (ReachedFloorTrialDraft.rational rh grh N y a) (ReachedFloorTrialDraft.rational rh grh N Y b)
        (childRead y bad v reader)
        (ReachedFloorTrialDraft.rational_mean rh grh N y a)
        (ReachedFloorTrialDraft.rational_mean rh grh N Y b)
        (fun g p => ReachedFloorTrialDraft.children_mean (fun q => reader q (FifthSourceIncidence.pointSlope q v))
          (fun q c => book q (FifthSourceIncidence.pointSlope q v) c)
          (fun q w => childLaw q (FifthSourceIncidence.pointSlope q v) w)
          (N.size+1) (ordered y bad g.factors) p) pay
  erw [trial,mean_bind,ReachedStripDigit.exact_read,SmallFactorFairBlocks.digit_mean]
  change avg (fun rank : Rank j N R m Q r => (atRank rh grh j N R m Q r F bad reader rank).mean pay) = _
  simp_rw [at_mean]
  exact (avg_prod (fun rank (t : T) => pay (LateAuxiliaryFloorRank.trial j N R m Q r F bad book (rank,t)))).symm

def frame (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N : ℕ) (R : Row) (m : Mode) (Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n)
    (bad : ℤ) (child : ∀ q : ℕ,ZMod q → Reader (Outcome N Word)) : Reader (Calls × Outcome N Word) :=
  (ReachedFloorCounterDraft.drive (trial rh grh j N R m Q r F bad child)
    (rawFromInverse (inverse j N) N) (algebraicCap N (inverse j N)) (candidateCap N)).bind
      fun z => .done (z.1,restore m z.2)

def countedBook (j N : ℕ) (R : Row) (m : Mode) (Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n)
    (bad : ℤ) {C : Type} (child : ∀ q : ℕ,ZMod q → C → Outcome N Word)
    (t : FrameTape j N R (D j N R m Q r) C) : Calls × Outcome N Word :=
  let z := counted (fun _ => LateAuxiliaryFloorRank.trial j N R m Q r F bad child)
    (MainInternalFreshTape.toList (rawFromInverse (inverse j N) N) t)
    (algebraicCap N (inverse j N)) (candidateCap N) ()
  (z.1,restore m z.2.2)

theorem frame_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j N : ℕ) (R : Row) (m : Mode) (Q r : ℕ) {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ)
    {C : Type} [Fintype C] [Nonempty C]
    (reader : ∀ q : ℕ,ZMod q → Reader (Outcome N Word))
    (book : ∀ q : ℕ,ZMod q → C → Outcome N Word)
    (childLaw : ∀ q s, ∀ pay : Outcome N Word → ℝ, (reader q s).mean pay =
      avg (fun c => pay (book q s c))) (pay : Calls × Outcome N Word → ℝ) :
    (frame rh grh j N R m Q r F bad reader).mean pay =
      avg (fun t : FrameTape j N R (D j N R m Q r) C => pay (countedBook j N R m Q r F bad book t)) := by
  letI : Nonempty (Rank j N R m Q r) := ⟨⟨0,Nat.pow_pos (by decide)⟩⟩
  letI : Nonempty (Tape C (N.size+1)) := MainInternalRecursiveExecution.tapeNonempty C _
  rw [frame,mean_bind]
  exact ReachedFloorCounterDraft.counted_mean (LateAuxiliaryFloorRank.trial j N R m Q r F bad book)
    (trial rh grh j N R m Q r F bad reader) (trial_mean rh grh j N R m Q r F bad reader book childLaw)
    (rawFromInverse (inverse j N) N) (algebraicCap N (inverse j N)) (candidateCap N)
    (fun z => pay (z.1,restore m z.2))

theorem frame_result (j N : ℕ) (R : Row) (m : Mode) (Q r : ℕ) {n : ℕ}
    (F : FieldIncidences.Form n) (bad : ℤ) {C : Type}
    (book : ∀ q : ℕ,ZMod q → C → Outcome N Word) (t : FrameTape j N R (D j N R m Q r) C) :
    (countedBook j N R m Q r F bad book t).2 = LateAuxiliaryFloorRank.run j N R m Q r F bad book t :=
  congrArg (fun z : Unit×Outcome N Word => restore m z.2)
    (erase (fun _ => LateAuxiliaryFloorRank.trial j N R m Q r F bad book)
      (MainInternalFreshTape.toList (rawFromInverse (inverse j N) N) t)
      (algebraicCap N (inverse j N)) (candidateCap N) ())

end ReachedAuxiliaryFrame

set_option linter.hashCommand false in
#print axioms ReachedAuxiliaryFrame.frame_mean
set_option linter.hashCommand false in
#print axioms ReachedAuxiliaryFrame.frame_result
