module

public import RetainedSolverProbability

@[expose] public section

/-! Astra 6.2. Run the indexed sparse solver on a fixed public log.
The retained-length witness is used solely to type the fixed fair
mark word, with no access to unobserved endpoints or pre-quota tapes. -/
noncomputable section
namespace RetainedLogSolver
open Finset RetainedMatrixCompact SparseFiniteSolver SparseSolverField
open KalaiAdaptiveTranscript MainPrivateObservedLedger KalaiCompositeHalving RamifiedTranslation
open MainPrivateStoppedDriver MainPrivateRecordedRows KalaiCompositeRow
open scoped Classical BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

variable {u v n : ℕ} [Fact (2<u)] [Fact (2<v)]
variable {F B Payload Result Aux : Type*} {K Atom Probe : F→Type*}
  [∀ f,Field (K f)] [∀ f,NumberField (K f)] [∀ f,Fintype (Probe f)]
variable {L : Log (NormRep u v) Payload Result n}
variable (I : Input (N:=u*v) (F:=F) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) (Aux:=Aux) L)

def mark (pages : ℕ) (lengthEq : L.retained.length=2^Nat.clog 2 (8*pages)) :
    KalaiExactCoin.Word (Nat.clog 2 (8*pages)) ≃ Fin L.retained.length :=
  (KalaiExactCoin.binaryDecode _).trans (finCongr lengthEq.symm)

def seed (pos : 0<L.retained.length) : Seed I.SolverWidth :=
  SparseFieldSeedSearch.picked _ (width_pos (Fintype.card_pos_iff.mpr
    ⟨I.privateRank ⟨0,pos⟩⟩))

def solveVector (P : SparsePrintedIteration.Pattern I.binary) (s : Seed I.SolverWidth)
    (rank : Fin L.retained.length) (t : I.SolverBits) :
    Option (I.Rows→ZMod 2) :=
  let w := s.tapeCodec I.Rows I.Columns t
  P.trialSparse s.basis (I.privateRank rank) w.1.1 w.1.2 w.2.1 w.2.2

theorem solveVector_eq (P : SparsePrintedIteration.Pattern I.binary) (s : Seed I.SolverWidth)
    (rank : Fin L.retained.length) (t : I.SolverBits) :
    solveVector I P s rank t=I.executeBits s rank t := by
  unfold solveVector Input.executeBits execute
  rw [SparsePrintedIteration.Pattern.trial_eq]

def returned (ready : I.Ready) (P : SparsePrintedIteration.Pattern I.binary)
    (pos : 0<L.retained.length) (rank : Fin L.retained.length) (bits : I.SolverBits) :
    Option (ObservedOutput (FieldIndex:=F) (Aux:=Aux) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) L) :=
  match e : solveVector I P (seed I pos) rank bits with
  | none => none
  | some x =>
    have cert := I.bitVector_sound (seed I pos) rank bits ((solveVector_eq I P (seed I pos) rank bits).symm.trans e)
    some (I.output x cert.2 _ (I.rank_is_private rank) cert.1 ready.setup ready.probes ready.endpoint ready.pivot)

theorem returned_none (ready : I.Ready) (P : SparsePrintedIteration.Pattern I.binary)
    (pos : 0<L.retained.length) (rank : Fin L.retained.length) (t : I.SolverBits) :
    returned I ready P pos rank t=none ↔ I.sparseObserved ready pos (rank,t)=none := by
  have same := solveVector_eq I P (seed I pos) rank t
  have check := I.sparseObserved_none ready pos (rank,t)
  change I.sparseObserved ready pos (rank,t)=none ↔ I.executeBits (seed I pos) rank t=none at check
  rw [check,←same]
  unfold returned
  split
  · rename_i e
    rw [e]
    exact ⟨fun _=>rfl,fun _=>rfl⟩
  · rename_i x e
    apply iff_of_false
    · intro impossible
      cases impossible
    · intro impossible
      cases (e.symm.trans impossible)

abbrev Coins (pages : ℕ) := KalaiExactCoin.Word (Nat.clog 2 (8*pages)) × I.SolverBits

theorem posLength {pages : ℕ} (lengthEq : L.retained.length=2^Nat.clog 2 (8*pages)) :
    0<L.retained.length := by rw [lengthEq]; positivity

def run (ready : I.Ready) (P : SparsePrintedIteration.Pattern I.binary) (pages : ℕ)
    (lengthEq : L.retained.length=2^Nat.clog 2 (8*pages)) (t : Coins I pages) :
    Option (ObservedOutput (FieldIndex:=F) (Aux:=Aux) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) L) :=
  returned I ready P (posLength lengthEq) (mark pages lengthEq t.1) t.2

private theorem event_equiv {X Y : Type*} [Fintype X] [Fintype Y] (e : X≃Y) (p : Y→Prop) :
    (events (fun t=>p (e t))).card=(events p).card := by
  have eq : (events (fun t=>p (e t))).map e.toEmbedding=events p := by
    ext y
    simp only [mem_map,mem_events,Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x,h,rfl⟩
      exact h
    · intro h
      exact ⟨e.symm y,by simpa only [Equiv.apply_symm_apply] using h,e.apply_symm_apply y⟩
  rw [←eq,card_map]

theorem success_product (ready : I.Ready) (P : SparsePrintedIteration.Pattern I.binary) (pages : ℕ)
    (lengthEq : L.retained.length=2^Nat.clog 2 (8*pages))
    (high : Finset I.Columns) (pivot : high→I.Rows)
    («public» : ∀ p,∃ j : Aux,I.rowID (pivot p)=Sum.inr j)
    (identity : ∀ p q : high,I.binary (pivot p) q=if p=q then 1 else 0) :
    (16*Fintype.card I.Rows-1)*(L.retained.length-(Fintype.card I.Columns-high.card))*
        Fintype.card I.SolverBits ≤
      (16*Fintype.card I.Rows)*(events (fun t=>run I ready P pages lengthEq t≠none)).card := by
  let pos := posLength lengthEq
  let e : Coins I pages≃I.MarkBits := (mark pages lengthEq).prodCongr (Equiv.refl I.SolverBits)
  have eq : (events (fun t=>run I ready P pages lengthEq t≠none)) =
      events (fun t=>I.sparseObserved ready pos (e t)≠none) := by
    ext t
    simp only [mem_events]
    exact not_congr (returned_none I ready P pos (mark pages lengthEq t.1) t.2)
  rw [eq,event_equiv e (fun t=>I.sparseObserved ready pos t≠none)]
  have len : L.retainedIDs.card=L.retained.length := by
    rw [Log.retainedIDs,List.toFinset_card_of_nodup I.privateNodup,List.length_map]
  have changeLeft := congrArg (fun m : ℕ=>(16*Fintype.card I.Rows-1)*
    (m-(Fintype.card I.Columns-high.card))*Fintype.card I.SolverBits) len.symm
  refine changeLeft.le.trans (I.sparse_success_product ready pos high pivot «public» ?_)
  intro p q
  by_cases e : p=q
  · simpa only [if_pos e] using identity p q
  · simpa only [if_neg e] using identity p q

theorem success_fraction (ready : I.Ready) (P : SparsePrintedIteration.Pattern I.binary) (pages : ℕ)
    (lengthEq : L.retained.length=2^Nat.clog 2 (8*pages))
    (high : Finset I.Columns) (pivot : high→I.Rows)
    («public» : ∀ p,∃ j : Aux,I.rowID (pivot p)=Sum.inr j)
    (identity : ∀ p q : high,I.binary (pivot p) q=if p=q then 1 else 0)
    (room : 8*(Fintype.card I.Columns-high.card) ≤ L.retained.length) :
    (105/128:ℝ)≤PrivateVirtualUniform.prob (fun t : Coins I pages=>run I ready P pages lengthEq t≠none) := by
  let q := 16*Fintype.card I.Rows
  let m := L.retained.length
  let d := Fintype.card I.Columns-high.card
  let b := Fintype.card I.SolverBits
  let all := Fintype.card (Coins I pages)
  let wins := events (fun t : Coins I pages=>run I ready P pages lengthEq t≠none)
  have qLower : 16≤q :=
    Nat.mul_le_mul_left 16 (Fintype.card_pos_iff.mpr ⟨I.privateRank ⟨0,posLength lengthEq⟩⟩)
  have mLower : 7*m≤8*(m-d) := by change 8*d≤m at room; omega
  have pay : (q-1)*(m-d)*b≤q*wins.card :=
    success_product I ready P pages lengthEq high pivot «public» (by
      intro i j
      by_cases eq : i=j
      · simpa only [if_pos eq] using identity i j
      · simpa only [if_neg eq] using identity i j)
  have allEq : all=m*b := by
    change Fintype.card (KalaiExactCoin.Word (Nat.clog 2 (8*pages))×I.SolverBits)=m*b
    rw [Fintype.card_prod,KalaiExactCoin.word_card,←lengthEq]
  have exact : 105*all≤128*wins.card := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<q)
    calc
      q*(105*all) = (15*q)*(7*m)*b := by rw [allEq]; ring
      _ ≤ (16*(q-1))*(8*(m-d))*b :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) mLower)
      _ = 128*((q-1)*(m-d)*b) := by ring
      _ ≤ 128*(q*wins.card) := Nat.mul_le_mul_left _ pay
      _ = _ := by ring
  have rawPos : 0<all := by
    apply Fintype.card_pos_iff.mpr
    refine ⟨(KalaiExactCoin.binaryDecode _).symm ⟨0,by positivity⟩,?_⟩
    exact ((fun _ _=>0,fun _ _=>0),(fun _ _=>0,fun _ _=>0))
  rw [PrivateVirtualUniform.prob_card]
  change (105/128:ℝ) ≤ (wins.card:ℝ)/(all:ℝ)
  apply (le_div_iff₀ (Nat.cast_pos.mpr rawPos)).mpr
  have priced : (105:ℝ)*(all:ℝ)≤128*(wins.card:ℝ) := by exact_mod_cast exact
  linarith only [priced]

theorem reached_length (pages : ℕ) (tapes : PublicTapes u v Payload)
    (shared : Classes u v) (ends : Fin (printedRaw (u*v))→Classes u v)
    (reached : (recorded _ (printedCaps (u*v) pages) tapes shared ends).result=.rows) :
    (recorded _ (printedCaps (u*v) pages) tapes shared ends).retained.length=2^Nat.clog 2 (8*pages) := by
  have h := MainPrivateRecordedRows.row_count (printedCaps (u*v) pages) tapes shared ends reached
  rw [Log.retainedIDs,List.toFinset_card_of_nodup (recorded_ids _ _ tapes shared ends).1,List.length_map] at h
  exact h

end RetainedLogSolver
#print axioms RetainedLogSolver.success_product
#print axioms RetainedLogSolver.success_fraction
#print axioms RetainedLogSolver.reached_length
