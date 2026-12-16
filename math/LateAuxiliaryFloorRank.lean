module

public import LateMainSourceFloor
public import LateAuxiliaryExecutedTree
import all LateInternalFloorTrial
import all LateMainSourceFloor

@[expose] public section

/-! Astra 6.2. Euclidean unranking of the actual auxiliary search. Each
proposal keeps its two reports and child tape. The rank permutation is
fixed before the first proposal, conditional on the field and request. -/
noncomputable section
namespace LateAuxiliaryFloorRank
open Finset FifthIncoming FifthPrintedStoppedSource
open AuxiliaryExecutedFrame (Mode restore)
open LateAuxiliarySchedule LateAuxiliaryExecutedFrame
open LateAuxiliaryRawQuota (inverse)
open AuxiliaryExecutedGatePrice (Coins)
open AuxiliaryExecutedArguments (rational algebraic)
open FifthPrintedGateWiring (reject)
open MainInternalChildLoop (Outcome Tape)
open MainInternalRequestLoop (Word)
open FifthRecursiveSourceTransaction (point search Result)
open private liftTape unpack from LateInternalFloorTrial
open private mapped from LateMainSourceFloor
open scoped Classical
set_option maxHeartbeats 11500000
set_option maxRecDepth 25000

def residue (Q r : ℕ) : (m : Mode)→ZMod m.prime
  | .source p => (r:ZMod p)*(Q:ZMod p)⁻¹
  | .internal _ s => s

theorem domain (m : Mode) (M V Q r : ℕ) :
    m.domain M V Q r=FifthChildRationalPopulation.rawBox m.prime M V Q r (residue Q r m) := by
  cases m <;> rfl

variable (j N : ℕ) (R : Row) (m : Mode) (Q r : ℕ)
abbrev D := m.domain (fieldHeight j N) (widthAt j R N) Q r
abbrev Block (C : Type) := RoutedSourceTransaction.RankBlock (D j N R m Q r)
  (Coins N (baseCut j N)) (Coins N (childAt j R N)) (Tape C (N.size+1))

variable {n : ℕ} (F : FieldIncidences.Form n) (bad : ℤ) {C : Type}
variable (child : (q : ℕ)→ZMod q→C→Outcome N Word)

def trial (bits : Block j N R m Q r C) : Result N Unit :=
  let S := code j N R m Q r (D j N R m Q r) F bad child
  (PhysicalStripRank.decode m.prime (fieldHeight j N) (widthAt j R N) Q r
    (residue Q r m).val bits.1.val).elim ⟨reject,(),.failed⟩ (fun v=>
      point N m.prime (baseCut j N) (childAt j R N) (rational m.tag Q r v) (algebraic m.parent F v)
        v (fun _=>()) (fun _=>S.rational () v bits.2.1)
        (fun _=>S.algebraic () v bits.2.1 bits.2.2.1)
        (fun alg=>S.cont () v bits.2.1 bits.2.2.1 alg bits.2.2.2))

def run (bits : FrameTape j N R (D j N R m Q r) C) : Outcome N Word :=
  restore m (search (fun _=>trial j N R m Q r F bad child)
    (MainInternalFreshTape.toList (rawFromInverse (inverse j N) N) bits)
    (RoutedSourceTransaction.algebraicCap N (inverse j N)) (RoutedSourceTransaction.candidateCap N) ()).2

theorem coupled (pp : 0<m.prime) (hQ : Q∈fieldPrimes (fieldHeight j N))
    (hr : r∈offsets (fieldHeight j N)) (fit : 16≤fieldHeight j N*widthAt j R N) :
    ∃ E : Equiv.Perm (FrameTape j N R (D j N R m Q r) C),∀bits,
      run j N R m Q r F bad child bits =
      LateAuxiliaryExecutedFrame.run j N R m Q r (D j N R m Q r) F bad child (E bits) := by
  have perm : ∃ e : Equiv.Perm (Fin (FifthChildRationalPopulation.rankSpace (D j N R m Q r).card)),
      ∀i,FifthOwnRawSearch.ranks (D j N R m Q r) (e i)=
        PhysicalStripRank.decode m.prime (fieldHeight j N) (widthAt j R N) Q r (residue Q r m).val i.val := by
    unfold D
    rw [domain]
    obtain ⟨e,hh,_⟩ := PhysicalStripRankLaw.permutation (residue Q r m) pp hQ hr (PhysicalStripRank.stripFits fit)
    exact ⟨e,hh⟩
  obtain ⟨e,hh⟩ := perm
  let S := code j N R m Q r (D j N R m Q r) F bad child
  let P : Equiv.Perm (Block j N R m Q r C) := Equiv.prodCongr e (Equiv.refl _)
  let depth := rawFromInverse (inverse j N) N
  have step (h : Unit) (b : Block j N R m Q r C) :
      trial j N R m Q r F bad child b=RoutedSourceTransaction.trial S h (P b) := by
    cases h
    have pe : P b=(e b.1,b.2) := rfl
    unfold trial RoutedSourceTransaction.trial
    simp only [pe,Prod.fst,Prod.snd,hh,S,LateAuxiliaryExecutedFrame.code]
  refine ⟨liftTape P depth,fun bits=>?_⟩
  unfold run LateAuxiliaryExecutedFrame.run RoutedSourceTransaction.run RoutedSourceTransaction.search
  rw [unpack]
  exact congrArg (fun z : Unit×Outcome N Word=>restore m z.2) (mapped P _ _ step _ _ _ ())

end LateAuxiliaryFloorRank
set_option linter.hashCommand false in
#print axioms LateAuxiliaryFloorRank.coupled
