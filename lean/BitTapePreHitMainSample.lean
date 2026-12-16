module

public import BitTapePreHitMainCore
public import BitTapePickFinish

@[expose] public section

/-! A paid positive reply fixes the marked row and the sparse
trial at the first successful field seed on that exact packet. -/
noncomputable section
namespace BitTape.PreHit.Main.Exact
open BitYBackend (Call Final)
open BitSparseCoreMounted (run solvePacket field load load_decode)
open SparseSupportTranspose (Table)
open SparseSolverField (width Seed)
open BitSparseLiveReserve (Mounted)
open BitSparseIndexed (tabulate get_tabulate)
open BitSparseCost (front back canonical)
open BitTape.Pick.Live (pattern actual Proper)
open KalaiExactCoin (encode Word readWord value)
open LiteralSparsePacket (write packet)
open SparsePrintedIteration (Pattern)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 80000
variable {k N m n j : ℕ} {w tail : List Bool} {marks : List (ℕ×ZMod 2)}

open SparseFieldSeedSearch (picked)
open BitTape.Law (seeds)

variable {R C : Type} [Fintype R] [Fintype C] {A : Matrix R C (ZMod 2)}
def first (i : R) := picked _ (Pipeline.positive i)

theorem solve (P : Pattern A) (b : Word j)
    (t : Law.Input (Fintype.card R) (Fintype.card C) (width (Fintype.card R)))
    (h : solvePacket (front P) (back P) (packet (b,t.2))=some marks) :
    ∃ i : R, (P.rowOrder i).val=value j b ∧
      (canonical (first i) P i (seeds (first i) P t)).reply=some marks := by
  unfold solvePacket at h
  split at h
  next fit =>
    let row : Fin (Fintype.card R) := ⟨value j b,fit⟩
    let i := P.rowOrder.symm row
    have eq : P.rowOrder i=row := P.rowOrder.apply_symm_apply _
    refine ⟨i,by rw [eq],?_⟩
    rw [field,SparseBitSeed.exact_word _ (Pipeline.positive i),Option.bind_some,
      BitSparseCorePrice.trial_decode] at h
    simp only [packet,load_decode] at h
    have hd := Law.d_table (first i) P t
    have he := Law.e_table (first i) P t
    have hv := Law.v_table (first i) P t
    have hu := Law.u_table (first i) P t
    unfold Sparse.rowInput at hd hv hu
    unfold Sparse.colInput at he
    rw [canonical,hd,he,hv,hu,eq]
    exact h
  next => cases h

theorem sample (x : Call k N) (hit : Stage.Paid x j tail) :
    ∃ (b : Word j) (i : Fin x.rows) (t : Pick.Finish.packet x),
      x.tail=encode j b ++ write t ++ tail ∧ i.val=value j b ∧
      (canonical (first i) (actual x) i (seeds (first i) (actual x) t)).reply=some x.payload := by
  obtain ⟨b,t,word,paid⟩ := split_packet (replay x hit)
  obtain ⟨i,mark,reply⟩ := solve (actual x) b t paid
  exact ⟨b,i,t,word,mark,reply⟩

end BitTape.PreHit.Main.Exact
#print axioms BitTape.PreHit.Main.Exact.sample
