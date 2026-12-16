module

public import RetainedPhysicalMark
public import SparseSolverField

@[expose] public section

/-! Astra 6.2. The actual physical log supplies the uniformly marked
private prefix and the compact original matrix. Solver bits are the
four independent polynomial-basis blocks, decoded bijectively. -/
noncomputable section
namespace RetainedMatrixCompact.Input
open Finset PublicDependencyLedger KalaiCompositeRow KalaiAdaptiveTranscript MainPrivateObservedLedger
open SelectedFieldColumns RamifiedTranslation KalaiCompositeHalving
open SparseFiniteSolver SparseSolverField
open scoped Classical BigOperators Matrix

set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]
variable {F B Payload Result Aux : Type*} {K Atom Probe : F → Type*}
  [∀ f,Field (K f)] [∀ f,NumberField (K f)] [∀ f,Fintype (Probe f)]
variable {n : ℕ} {L : Log (NormRep u v) Payload Result n}
variable (I : Input (N:=u*v) (F:=F) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) (Aux:=Aux) L)

structure Ready where
  setup : ∀ f∈I.ledger.fields,Prepared (I.ledger.field f)
  probes : ∀ f∈I.ledger.fields,
    SignedCertificates.Usable (I.ledger.field f).beta (I.ledger.field f).f (I.ledger.field f).A
      (I.ledger.field f).keep (I.ledger.field f).probes
  endpoint : ∀ i ∈ L.retainedIDs,∃ obs : NormRep u v,(i,obs)∈L.observations ∧
    (I.ledger.value (Sum.inl i) : A u v)=obs.norm
  pivot : ∀ i∈I.pivots,(I.ledger.value (Sum.inr i) : A u v)=1

abbrev SolverWidth := width (Fintype.card I.Rows)
abbrev SolverBits := Seed.Tape I.SolverWidth I.Rows I.Columns
abbrev MarkBits := Fin L.retained.length × I.SolverBits

def executeBits (seed : Seed I.SolverWidth) (rank : Fin L.retained.length) (t : I.SolverBits) :
    Option (I.Rows→ZMod 2) :=
  execute I.binary seed.basis (I.privateRank rank) (seed.tapeCodec I.Rows I.Columns t)

theorem bitVector_sound (seed : Seed I.SolverWidth) (rank : Fin L.retained.length) (t : I.SolverBits)
    {x : I.Rows→ZMod 2} (ok : I.executeBits seed rank t=some x) :
    x (I.privateRank rank)=1 ∧ ∀ j,∑ i : I.Rows,x i*I.binary i j=0 := by
  let w := seed.tapeCodec I.Rows I.Columns t
  have h := SparseBinaryKrylov.trial_sound I.binary seed.basis (I.privateRank rank) w.1.1 w.1.2 w.2.1 w.2.2 x ok
  refine ⟨h.1,fun j=>?_⟩
  simpa only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Pi.zero_apply,mul_comm] using congrFun h.2 j

def solveObserved (ready : I.Ready) (seed : Seed I.SolverWidth) (t : I.MarkBits) :
    Option (ObservedOutput (FieldIndex:=F) (Aux:=Aux) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) L) :=
  match e : I.executeBits seed t.1 t.2 with
  | none => none
  | some x =>
    have h := I.bitVector_sound seed t.1 t.2 e
    some (I.output x h.2 _ (I.rank_is_private t.1) h.1 ready.setup ready.probes ready.endpoint ready.pivot)

theorem solveObserved_none (ready : I.Ready) (seed : Seed I.SolverWidth) (t : I.MarkBits) :
    I.solveObserved ready seed t=none ↔ I.executeBits seed t.1 t.2=none := by
  unfold solveObserved
  split
  · rename_i equal
    rw [equal]
    exact ⟨fun _=>rfl,fun _=>rfl⟩
  · rename_i x equal
    apply iff_of_false
    · intro no
      cases no
    · intro no
      cases (equal.symm.trans no)

private theorem event_card_equiv {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) (p : Y→Prop) :
    (events (fun x=>p (e x))).card=(events p).card := by
  have eq : (events (fun x=>p (e x))).map e.toEmbedding=events p := by
    ext y
    simp only [mem_map,mem_events,Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x,yes,rfl⟩
      exact yes
    · intro yes
      exact ⟨e.symm y,by simpa only [Equiv.apply_symm_apply] using yes,e.apply_symm_apply y⟩
  rw [←eq,card_map]

theorem good_rank_budget (seed : Seed I.SolverWidth) (rank : Fin L.retained.length)
    (good : rank ∉ I.infeasibleRanks) :
    (16*Fintype.card I.Rows)*(events (fun t=>I.executeBits seed rank t=none)).card≤Fintype.card I.SolverBits := by
  have feasible : RetainedPivotMarkCore.Feasible I.binary (I.privateRank rank) := by
    by_contra no
    exact good (mem_filter.mpr ⟨mem_univ _,no⟩)
  have large : 64*(Fintype.card I.Rows)^2 ≤ Fintype.card seed.Scalar := by
    rw [seed.cardinality]
    exact width_bound _
  have price := SparseFiniteSolver.printed_price I.binary seed.basis (I.privateRank rank) feasible large
  have pay := event_card_equiv (seed.tapeCodec I.Rows I.Columns) (fun t=>execute I.binary seed.basis (I.privateRank rank) t=none)
  change (events (fun t=>I.executeBits seed rank t=none)).card =
    (failure I.binary seed.basis (I.privateRank rank)).card at pay
  rw [pay,Fintype.card_congr (seed.tapeCodec I.Rows I.Columns)]
  exact price

/-- The returned public plan uses the original compacted rows and
the printed mark and solver tapes. Combined failure is at most
one eighth plus one over sixteen times the compact row count. -/
theorem physical_budget (ready : I.Ready) (seed : Seed I.SolverWidth)
    (high : Finset I.Columns) (pivot : high → I.Rows)
    («public» : ∀ p,∃ j : Aux,I.rowID (pivot p)=Sum.inr j)
    (identity : ∀ p q : high,I.binary (pivot p) q=if p=q then 1 else 0)
    (enough : 8*(Fintype.card I.Columns-high.card) ≤ L.retainedIDs.card) :
    (events (fun t=>I.solveObserved ready seed t=none)).card*(16*Fintype.card I.Rows) ≤
      (2*Fintype.card I.Rows+1)*Fintype.card I.MarkBits := by
  let M := Fintype.card I.Rows
  have rank := I.physical_eighth high pivot «public» (by
    intro p q
    by_cases eq : p=q
    · simpa only [if_pos eq] using identity p q
    · simpa only [if_neg eq] using identity p q) enough
  have first : I.infeasibleRanks.card*(16*M)≤(2*M)*Fintype.card (Fin L.retained.length) := by
    calc
      _ = (2*M)*(8*I.infeasibleRanks.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ rank
  have inner (r : Fin L.retained.length) (good : r∉I.infeasibleRanks) :
      (events (fun t : I.SolverBits=>I.solveObserved ready seed (r,t)=none)).card*(16*M)≤
        1*Fintype.card I.SolverBits := by
    have same : (events (fun t : I.SolverBits=>I.solveObserved ready seed (r,t)=none)) =
      events (fun t=>I.executeBits seed r t=none) := by
        ext t
        simp only [mem_events,solveObserved_none]
    rw [same,one_mul,mul_comm]
    exact I.good_rank_budget seed r good
  exact successive (fun r t=>I.solveObserved ready seed (r,t)=none) I.infeasibleRanks (16*M) (2*M) 1 first inner

end RetainedMatrixCompact.Input
#print axioms RetainedMatrixCompact.Input.solveObserved
#print axioms RetainedMatrixCompact.Input.physical_budget
