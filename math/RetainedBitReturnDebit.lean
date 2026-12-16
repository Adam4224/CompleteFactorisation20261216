module

public import RetainedBitImplementation
public import SparseBitCharges

@[expose] public section

/-! Astra 6.2. Joint native return law and checked arithmetic charges.
The arithmetic counts and the exact word law describe the same run.
The sequential bit-step simulation is an additional machine statement. -/
noncomputable section
namespace RetainedBitReturnDebit
open SparseSolverField RetainedMatrixCompact SparsePrintedIteration
open KalaiAdaptiveTranscript MainPrivateObservedLedger RamifiedTranslation KalaiCompositeHalving
open scoped Classical
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000

variable {u v n : ℕ} [Fact (2<u)] [Fact (2<v)]
variable {F B Payload Result Aux : Type*} {K Atom Probe : F→Type*}
  [∀ f,Field (K f)] [∀ f,NumberField (K f)] [∀ f,Fintype (Probe f)]
variable {L : Log (NormRep u v) Payload Result n}
variable (I : Input (N:=u*v) (F:=F) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) (Aux:=Aux) L)
variable (P : Pattern I.binary)

def publicBits (pages : ℕ) (len : L.retained.length=2^Nat.clog 2 (8*pages))
    (t : RetainedLogSolver.Coins I pages) : Option (List (ℕ×ZMod 2)) :=
  RetainedBitImplementation.run I P (RetainedLogSolver.mark pages len t.1) t.2

theorem same_return (ready : I.Ready) (pages : ℕ) (len : L.retained.length=2^Nat.clog 2 (8*pages))
    (t : RetainedLogSolver.Coins I pages) :
    publicBits I P pages len t ≠ none ↔ RetainedLogSolver.run I ready P pages len t≠none := by
  have pos : 0<L.retained.length := by rw [len]; positivity
  let rank := RetainedLogSolver.mark pages len t.1
  have bit := RetainedBitImplementation.exact_run I P pos rank t.2
  change RetainedBitImplementation.run I P rank t.2 ≠ none ↔ _
  rw [bit]
  change _ ↔ RetainedLogSolver.returned I ready P pos rank t.2 ≠ none
  have h := RetainedLogSolver.returned_none I ready P pos rank t.2
  have check := I.sparseObserved_none ready pos (rank,t.2)
  change I.sparseObserved ready pos (rank,t.2)=none ↔
    I.executeBits (RetainedLogSolver.seed I pos) rank t.2=none at check
  apply not_congr
  rw [h,check,←RetainedLogSolver.solveVector_eq I P]
  cases RetainedLogSolver.solveVector I P (RetainedLogSolver.seed I pos) rank t.2 <;> simp

theorem same_law (ready : I.Ready) (pages : ℕ) (len : L.retained.length=2^Nat.clog 2 (8*pages)) :
    PrivateVirtualUniform.prob (fun t : RetainedLogSolver.Coins I pages=>publicBits I P pages len t≠none)=
      PrivateVirtualUniform.prob (fun t : RetainedLogSolver.Coins I pages=>
        RetainedLogSolver.run I ready P pages len t≠none) := by
  apply congrArg PrivateVirtualUniform.prob
  funext t
  exact propext (same_return I P ready pages len t)

theorem actual_return_and_slots (ready : I.Ready) (pages : ℕ)
    (len : L.retained.length=2^Nat.clog 2 (8*pages)) :
    let M := Fintype.card I.Rows
    let S := RetainedSparseCharge.nnz P
    PrivateVirtualUniform.prob (fun t : RetainedLogSolver.Coins I pages=>publicBits I P pages len t≠none) =
      PrivateVirtualUniform.prob (fun t : RetainedLogSolver.Coins I pages=>
        RetainedLogSolver.run I ready P pages len t≠none) ∧
    (SparseBitSeed.candidates (width M)).length<128*M^2 ∧
    ∀ evalFuel≤M,RetainedSparseCharge.scalarSlots M (Fintype.card I.Columns) S evalFuel≤13*M*S+11*M^2 := by
  have pos : 0<L.retained.length := by rw [len]; positivity
  have Mpos : 0<Fintype.card I.Rows := Fintype.card_pos_iff.mpr ⟨I.privateRank ⟨0,pos⟩⟩
  exact ⟨same_law I P ready pages len,SparseBitCharges.candidate_slots _ Mpos,
    fun evalFuel h=>RetainedSparseCharge.physical_slots I P Mpos evalFuel h⟩

theorem rows (pages : ℕ) (len : L.retained.length=2^Nat.clog 2 (8*pages)) :
    Fintype.card I.Rows=2^Nat.clog 2 (8*pages)+I.pivots.length := by
  change Fintype.card (Fin (rowList L I.pivots).length)=_
  simp only [Fintype.card_fin,rowList,List.length_append,List.length_map,len]

theorem rows_upper (pages : ℕ) (pos : 0<pages)
    (len : L.retained.length=2^Nat.clog 2 (8*pages)) :
    Fintype.card I.Rows<16*pages+I.pivots.length := by
  rw [rows I pages len]
  have bd := (KalaiExactCoin.block_bounds (8*pages) (by omega)).2
  change 2^Nat.clog 2 (8*pages)<2*(8*pages) at bd
  omega

theorem bit_tape_count (pages : ℕ) :
    Fintype.card (RetainedLogSolver.Coins I pages) =
      2^(Nat.clog 2 (8*pages)+(width (Fintype.card I.Rows))*
        (3*Fintype.card I.Rows+Fintype.card I.Columns)) := by
  let M := Fintype.card I.Rows
  let C := Fintype.card I.Columns
  let k := width M
  have block : Fintype.card (Seed.Bits k)=2^k := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  have exact :
      Fintype.card (Seed.Tape k I.Rows I.Columns) =
        ((2^k)^M*(2^k)^C)*((2^k)^M*(2^k)^M) := by
    unfold Seed.Tape
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod]
    simp only [Fintype.card_fun,block,M,C]
  change Fintype.card (KalaiExactCoin.Word (Nat.clog 2 (8*pages))×Seed.Tape k I.Rows I.Columns)=_
  rw [Fintype.card_prod,KalaiExactCoin.word_card,exact]
  simp only [←pow_mul,←pow_add]
  congr 1
  dsimp only [k,M,C]
  ring
end RetainedBitReturnDebit
#print axioms RetainedBitReturnDebit.actual_return_and_slots
