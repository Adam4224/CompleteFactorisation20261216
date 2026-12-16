module

public import RetainedPhysicalSolver
public import SparsePrintedIteration
public import SparseFieldSeedSearch
public import MainPrivateRecordedRows
public import KalaiExactCoin

@[expose] public section

/-! Astra 6.2. The printed solver reads a fixed-length mark block,
constructs the binary seed, and executes the sparse pass on the actual
retained private rows and verified pivots. Keep the two success factors. -/
noncomputable section
namespace RetainedMatrixCompact.Input
open Finset PublicDependencyLedger KalaiCompositeRow KalaiAdaptiveTranscript MainPrivateObservedLedger
open KalaiCompositeHalving RamifiedTranslation MainPrivateStoppedDriver
open SparseFiniteSolver SparseSolverField
open scoped Classical BigOperators Matrix
set_option maxHeartbeats 3600000
set_option maxRecDepth 17000

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]
variable {F B Payload Result Aux : Type*} {K Atom Probe : F → Type*}
  [∀ f,Field (K f)] [∀ f,NumberField (K f)] [∀ f,Fintype (Probe f)]
variable {n : ℕ} {L : Log (NormRep u v) Payload Result n}
variable (I : Input (N:=u*v) (F:=F) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) (Aux:=Aux) L)

def seed (pos : 0<L.retained.length) : Seed I.SolverWidth :=
  SparseFieldSeedSearch.picked _ (width_pos (Fintype.card_pos_iff.mpr
    ⟨I.privateRank ⟨0,pos⟩⟩))

def sparseBits (seed : Seed I.SolverWidth) (rank : Fin L.retained.length) (t : I.SolverBits) :
    Option (I.Rows→ZMod 2) :=
  let w := seed.tapeCodec I.Rows I.Columns t
  (SparsePrintedIteration.ofMatrix I.binary).trialSparse seed.basis (I.privateRank rank) w.1.1 w.1.2 w.2.1 w.2.2

theorem sparseBits_eq (seed : Seed I.SolverWidth) (r : Fin L.retained.length) (t : I.SolverBits) :
    I.sparseBits seed r t=I.executeBits seed r t := by
  unfold sparseBits executeBits execute
  rw [SparsePrintedIteration.Pattern.trial_eq]

def sparseObserved (ready : I.Ready) (pos : 0<L.retained.length) (coin : I.MarkBits) :
    Option (ObservedOutput (FieldIndex:=F) (Aux:=Aux) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) L) :=
  let seed := I.seed pos
  match e : I.sparseBits seed coin.1 coin.2 with
  | none => none
  | some x =>
    have h := I.bitVector_sound seed coin.1 coin.2 ((I.sparseBits_eq seed coin.1 coin.2).symm.trans e)
    some (I.output x h.2 _ (I.rank_is_private coin.1) h.1 ready.setup ready.probes ready.endpoint ready.pivot)

theorem sparseObserved_none (ready : I.Ready) (pos : 0<L.retained.length) (coin : I.MarkBits) :
    I.sparseObserved ready pos coin=none ↔ I.executeBits (I.seed pos) coin.1 coin.2=none := by
  have eq := I.sparseBits_eq (I.seed pos) coin.1 coin.2
  unfold sparseObserved
  dsimp only
  split
  · rename_i equal
    rw [←eq,equal]
    exact ⟨fun _=>rfl,fun _=>rfl⟩
  · rename_i x equal
    apply iff_of_false
    · intro no
      cases no
    · intro no
      cases (equal.symm.trans (eq.trans no))

private theorem event_partition {X : Type*} [Fintype X] (f : X→Prop) :
    (events f).card+(events (fun x=>¬f x)).card=Fintype.card X := by
  have separate : Disjoint (events f) (events (fun x=>¬f x)) :=
    disjoint_left.mpr (fun x a b=>(mem_events _ x).mp b ((mem_events _ x).mp a))
  have cover : events f ∪ events (fun x=>¬f x)=(univ : Finset X) := by
    ext x
    simp only [mem_union,mem_events,mem_univ,or_not,iff_true]
  rw [←card_union_of_disjoint separate,cover,card_univ]

private theorem rank_deficit (high : Finset I.Columns) (pivot : high → I.Rows)
    («public» : ∀ p,∃ j : Aux,I.rowID (pivot p)=Sum.inr j)
    (identity : ∀ p q : high,I.binary (pivot p) q=if p=q then 1 else 0) :
    I.infeasibleRanks.card≤Fintype.card I.Columns-high.card := by
  rw [←I.infeasibleRanks.card_map I.privateRank,I.failure_image]
  have core := RetainedPivotMarkCore.bad_card I.binary I.localPrivate high pivot
    (fun p=>I.rank_nonprivate («public» p)) (by
      intro p q
      by_cases eq : p=q
      · simpa only [if_pos eq] using identity p q
      · simpa only [if_neg eq] using identity p q)
  simp only [card_sdiff,inter_univ,card_univ] at core
  exact core

/-- Preserve the exact product of conditional successful marks and
successful sparse solves for the realised public log. -/
theorem sparse_success_product (ready : I.Ready) (pos : 0<L.retained.length)
    (high : Finset I.Columns) (pivot : high → I.Rows)
    («public» : ∀ p,∃ j : Aux,I.rowID (pivot p)=Sum.inr j)
    (identity : ∀ p q : high,I.binary (pivot p) q=if p=q then 1 else 0) :
    (16*Fintype.card I.Rows-1)*
      (L.retainedIDs.card-(Fintype.card I.Columns-high.card))*Fintype.card I.SolverBits ≤
      (16*Fintype.card I.Rows)*(events (fun coin=>I.sparseObserved ready pos coin≠none)).card := by
  let q := 16*Fintype.card I.Rows
  let b := Fintype.card I.SolverBits
  let m := L.retained.length
  let d := Fintype.card I.Columns-high.card
  let bad := I.infeasibleRanks
  let G := (univ : Finset (Fin m)) \ bad
  let won (r : Fin m) := events (fun t : I.SolverBits=>I.sparseObserved ready pos (r,t)≠none)
  have exactID : L.retainedIDs.card=m := by
    rw [Log.retainedIDs,List.toFinset_card_of_nodup I.privateNodup,List.length_map]
  have countBad : bad.card≤d := I.rank_deficit high pivot «public» (by
    intro p r
    by_cases eq : p=r
    · simpa only [if_pos eq] using identity p r
    · simpa only [if_neg eq] using identity p r)
  have cardG : m-d≤G.card := by
    dsimp only [G]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    exact Nat.sub_le_sub_left countBad _
  have qpos : 0<q := Nat.mul_pos (by decide) (Fintype.card_pos_iff.mpr ⟨I.privateRank ⟨0,pos⟩⟩)
  have victory (r : Fin m) (good : r∈G) : (q-1)*b≤q*(won r).card := by
    have possible : r∉I.infeasibleRanks := (mem_sdiff.mp good).2
    let lost := events (fun t=>I.executeBits (I.seed pos) r t=none)
    have budget : q*lost.card≤b := I.good_rank_budget (I.seed pos) r possible
    have split : lost.card+(won r).card=b := by
      have eq : won r=events (fun t=>¬I.executeBits (I.seed pos) r t=none) := by
        ext t
        simpa only [won,mem_events] using not_congr (I.sparseObserved_none ready pos (r,t))
      rw [eq]
      exact event_partition (fun t=>I.executeBits (I.seed pos) r t=none)
    have product := congrArg (fun x=>q*x) split
    change q*(lost.card+(won r).card)=q*b at product
    rw [mul_add] at product
    have add : (q-1)*b+b=q*b := by
      calc
        _ = (q-1)*b+1*b := by rw [one_mul]
        _ = ((q-1)+1)*b := (Nat.add_mul ..).symm
        _ = _ := by rw [Nat.sub_add_cancel qpos]
    omega
  rw [exactID,events_card (fun r t=>I.sparseObserved ready pos (r,t)≠none)]
  change (q-1)*(m-d)*b≤q*(∑ r : Fin m,(won r).card)
  calc
    _ ≤ (q-1)*G.card*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cardG)
    _ = ∑ _r∈G,(q-1)*b := by
      simp only [sum_const,nsmul_eq_mul]
      change (q-1)*G.card*b=G.card*((q-1)*b)
      ac_rfl
    _ ≤ ∑ r∈G,q*(won r).card := sum_le_sum victory
    _ ≤ ∑ r : Fin m,q*(won r).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
    _ = _ := (mul_sum ..).symm

end RetainedMatrixCompact.Input

section Printed
namespace RetainedPrintedSolver

open Finset KalaiClassLaw KalaiCompositeRow KalaiCompositeHalving KalaiAdaptiveTranscript
open RamifiedTranslation MainPrivateStoppedDriver MainPrivateRecordedRows MainPrivateObservedLedger
open RetainedMatrixCompact SparseFiniteSolver
open scoped Classical

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)] {Payload : Type*}
variable {F B Aux : Type*} {K Atom Probe : F → Type*}
  [∀ f,Field (K f)] [∀ f,NumberField (K f)] [∀ f,Fintype (Probe f)]
variable (pages : ℕ) (tapes : PublicTapes u v Payload) (shared : Classes u v)
  (ends : Fin (printedRaw (u*v)) → Classes u v)

abbrev Observed := recorded (printedRaw (u*v)) (printedCaps (u*v) pages) tapes shared ends

def printedMark (rows : (Observed pages tapes shared ends).result=.rows) :
    KalaiExactCoin.Word (Nat.clog 2 (8*pages)) ≃ Fin (Observed pages tapes shared ends).retained.length := by
  let L := Observed pages tapes shared ends
  have count := MainPrivateRecordedRows.row_count (printedCaps (u*v) pages) tapes shared ends rows
  have eq : L.retained.length=L.retainedIDs.card := by
    have nd := (recorded_ids (printedRaw (u*v)) (printedCaps (u*v) pages) tapes shared ends).1
    rw [Log.retainedIDs,List.toFinset_card_of_nodup nd,List.length_map]
  exact (KalaiExactCoin.binaryDecode _).trans (finCongr (count.symm.trans eq.symm))

theorem mark_positive (rows : (Observed pages tapes shared ends).result=.rows) :
    0<(Observed pages tapes shared ends).retained.length := by
  have used := (printedMark pages tapes shared ends rows) ((KalaiExactCoin.binaryDecode _).symm ⟨0,by positivity⟩)
  exact (Nat.zero_le _).trans_lt used.isLt


variable (I : Input (N:=u*v) (F:=F) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe)
  (Aux:=Aux) (Observed pages tapes shared ends))

abbrev RawTape := KalaiExactCoin.Word (Nat.clog 2 (8*pages)) × I.SolverBits

def printedRun (ready : I.Ready) (rows : (Observed pages tapes shared ends).result=.rows)
    (t : RawTape pages tapes shared ends I) :
    Option (ObservedOutput (FieldIndex:=F) (Aux:=Aux) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe)
      (Observed pages tapes shared ends)) :=
  I.sparseObserved ready (mark_positive pages tapes shared ends rows)
    ((printedMark pages tapes shared ends rows) t.1,t.2)

private theorem event_equiv {X Y : Type*} [Fintype X] [Fintype Y] (e : X≃Y) (f : Y→Prop) :
    (events (fun x=>f (e x))).card=(events f).card := by
  have image : (events (fun x=>f (e x))).map e.toEmbedding=events f := by
    ext y
    simp only [mem_map,mem_events,Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x,h,rfl⟩
      exact h
    · intro h
      exact ⟨e.symm y,by simpa only [Equiv.apply_symm_apply] using h,e.apply_symm_apply y⟩
  rw [←image,card_map]

/-- This is the exact pre-mark product bound on the physical fair bits.
The first factor counts independently chosen sparse solver bits and the
second counts feasible marks on the printed completed private prefix. -/
theorem printed_success (ready : I.Ready) (rows : (Observed pages tapes shared ends).result=.rows)
    (high : Finset I.Columns) (pivot : high→I.Rows)
    («public» : ∀ p,∃ j : Aux,I.rowID (pivot p)=Sum.inr j)
    (identity : ∀ p q : high,I.binary (pivot p) q=if p=q then 1 else 0) :
    (16*Fintype.card I.Rows-1)*
      ((printedCaps (u*v) pages).rows-(Fintype.card I.Columns-high.card))*Fintype.card I.SolverBits ≤
      (16*Fintype.card I.Rows)*(events (fun t=>printedRun pages tapes shared ends I ready rows t≠none)).card := by
  let eq := (printedMark pages tapes shared ends rows).prodCongr (Equiv.refl I.SolverBits)
  have card_eq := event_equiv eq (fun z=>I.sparseObserved ready (mark_positive pages tapes shared ends rows) z≠none)
  have count := MainPrivateRecordedRows.row_count (printedCaps (u*v) pages) tapes shared ends rows
  rw [show (events (fun t=>printedRun pages tapes shared ends I ready rows t≠none)).card =
    (events (fun z=>I.sparseObserved ready (mark_positive pages tapes shared ends rows) z≠none)).card from card_eq]
  rw [←count]
  exact I.sparse_success_product ready (mark_positive pages tapes shared ends rows) high pivot «public» (by
    intro p q
    by_cases e : p=q
    · simpa only [if_pos e] using identity p q
    · simpa only [if_neg e] using identity p q)

end RetainedPrintedSolver
end Printed

#print axioms RetainedMatrixCompact.Input.sparse_success_product
#print axioms RetainedPrintedSolver.printedMark
#print axioms RetainedPrintedSolver.printed_success
