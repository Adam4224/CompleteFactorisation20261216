module

public import RetainedSparseCharge
public import SparseSequentialTrial

@[expose] public section

/-! Astra 6.2. The literal sequential solver uses the same original
mark, scalar blocks, seed and returned binary dependency as the
installed fixed-public-log continuation. -/
noncomputable section
namespace RetainedBitImplementation
open SparseSolverField SparseBitField SparseBitSeed SparseSequentialProducts
open SparsePrintedIteration SparseSequentialBits RetainedMatrixCompact
open KalaiAdaptiveTranscript MainPrivateObservedLedger RamifiedTranslation KalaiCompositeHalving
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000

variable {u v n : ℕ} [Fact (2<u)] [Fact (2<v)]
variable {F B Payload Result Aux : Type*} {K Atom Probe : F→Type*}
  [∀ f,Field (K f)] [∀ f,NumberField (K f)] [∀ f,Fintype (Probe f)]
variable {L : Log (NormRep u v) Payload Result n}
variable (I : Input (N:=u*v) (F:=F) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) (Aux:=Aux) L)
variable (P : Pattern I.binary)

def run (rank : Fin L.retained.length) (t : Seed.Tape (width (Fintype.card I.Rows)) I.Rows I.Columns) : Option (List (ℕ×ZMod 2)) :=
  (SparseBitSeed.search (width (Fintype.card I.Rows)) (SparseBitSeed.candidates (width (Fintype.card I.Rows)))).bind (fun f=>
    SparseSequentialTrial.trial f (Fintype.card I.Rows) (Fintype.card I.Columns)
      (forwardEdges P) (backwardEdges P) (P.rowOrder (I.privateRank rank)).val
      (coordinates (t.1.1 ∘ P.rowOrder.symm)) (coordinates (t.1.2 ∘ P.colOrder.symm))
      (coordinates (t.2.1 ∘ P.rowOrder.symm)) (coordinates (t.2.2 ∘ P.rowOrder.symm)))

theorem exact_run (pos : 0<L.retained.length) (rank : Fin L.retained.length) (t : Seed.Tape (width (Fintype.card I.Rows)) I.Rows I.Columns) :
    run I P rank t = (RetainedLogSolver.solveVector I P (RetainedLogSolver.seed I pos) rank t).map
      (fun x=>coordinates (x ∘ P.rowOrder.symm)) := by
  let s := RetainedLogSolver.seed I pos
  let w := s.tapeCodec I.Rows I.Columns t
  have widthPos : 0<width (Fintype.card I.Rows) := width_pos (Fintype.card_pos_iff.mpr ⟨I.privateRank rank⟩)
  have same : SparseFieldSeedSearch.picked (width (Fintype.card I.Rows)) widthPos=s := rfl
  have initial := (SparseBitSeed.exact_word _ widthPos).trans (congrArg (fun z=>some (seedWord z)) same)
  rw [run,initial,Option.bind_some]
  have data := SparseSequentialTrial.actual_bits s P widthPos (I.privateRank rank) w.1.1 w.1.2 w.2.1 w.2.2
  change _=(P.trialSparse s.basis (I.privateRank rank) w.1.1 w.1.2 w.2.1 w.2.2).map _
  rw [←data]
  have row11 :
      encoded s (w.1.1 ∘ P.rowOrder.symm)=coordinates (t.1.1 ∘ P.rowOrder.symm) := by
    unfold encoded
    apply congrArg coordinates
    funext i
    change s.codec.symm (s.codec (t.1.1 (P.rowOrder.symm i)))=_
    rw [Equiv.symm_apply_apply]
    rfl
  have col12 :
      encoded s (w.1.2 ∘ P.colOrder.symm)=coordinates (t.1.2 ∘ P.colOrder.symm) := by
    unfold encoded
    apply congrArg coordinates
    funext i
    change s.codec.symm (s.codec (t.1.2 (P.colOrder.symm i)))=_
    rw [Equiv.symm_apply_apply]
    rfl
  have row21 :
      encoded s (w.2.1 ∘ P.rowOrder.symm)=coordinates (t.2.1 ∘ P.rowOrder.symm) := by
    unfold encoded
    apply congrArg coordinates
    funext i
    change s.codec.symm (s.codec (t.2.1 (P.rowOrder.symm i)))=_
    rw [Equiv.symm_apply_apply]
    rfl
  have row22 :
      encoded s (w.2.2 ∘ P.rowOrder.symm)=coordinates (t.2.2 ∘ P.rowOrder.symm) := by
    unfold encoded
    apply congrArg coordinates
    funext i
    change s.codec.symm (s.codec (t.2.2 (P.rowOrder.symm i)))=_
    rw [Equiv.symm_apply_apply]
    rfl
  rw [row11,col12,row21,row22]

end RetainedBitImplementation
#print axioms RetainedBitImplementation.exact_run
