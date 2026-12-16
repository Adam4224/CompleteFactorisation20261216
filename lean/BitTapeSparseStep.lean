module

public import BitTapeSparseLayout
public import BitTapeScaleMathCache
public import BitTapeReduceHead

@[expose] public section

/-! Exact prepared products on binary payloads and one scaled Krylov step.
The edge streams and scalar mask blocks are prepared outside the step. -/
namespace BitTape.Sparse
open SparseSequentialJoin SparseSequentialProducts
open SparseSupportTranspose (Table)
open SparseRecoveryCodec (Code)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
open BitSparseIndexed (keyed multiply scale advance scale_value)
open BitTape.ScaleMath (applyBlocks blocks applyBlocks_scaleTape)
variable {m n k w : ℕ}

theorem squash_payloads (xs : List (ℕ × Code k)) :
    Reduce.squash (payloads encode xs) = payloads encode (combine xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change Reduce.insert (a.1,encode a.2) (Reduce.squash (payloads encode xs)) = _
    rw [ih,combine]
    cases combine xs with
    | nil => rfl
    | cons b bs =>
      by_cases e : a.1=b.1
      · simp only [payloads,List.map_cons,Reduce.insert,Reduce.plus,e,ite_true,encode_add]
      · simp only [payloads,List.map_cons,Reduce.insert,e,ite_false]

def productRows (w k m : ℕ) (es : List (ℕ × ℕ)) (xs : List Row) : List Row :=
  let contributions := merge (es.length+xs.length) es xs ++
    (List.range m).map (fun i => (i,List.replicate k false))
  Reduce.squash (radix w contributions)

theorem productRows_eq (support : Table m (List (Fin n))) (v : Table n (Code k))
    (fit : m ≤ 2^w) :
    productRows w k m (sortedEdges (edges support.get)) (payloads encode (keyed v)) =
      payloads encode (keyed (multiply support v).1) := by
  dsimp only [productRows]
  rw [merge_payloads,← zeros_payload,←payloads_append,←payloads_radix,squash_payloads]
  exact congrArg (payloads encode) (combine_radix support v fit)

def stepRows (w k m n : ℕ) (fw bw : List (ℕ × ℕ))
    (dm em : List (List (List Bool))) (x : List Row) : List Row :=
  let b := productRows w k n bw x
  let a := productRows w k m fw (applyBlocks em b)
  applyBlocks dm a

theorem stepRows_eq (s : Seed k)
    (fw : Table m (List (Fin n))) (bw : Table n (List (Fin m)))
    (d : Table m (Code k)) (e : Table n (Code k)) (x : Table m (Code k))
    (hm : m ≤ 2^w) (hn : n ≤ 2^w) :
    stepRows w k m n (sortedEdges (edges fw.get)) (sortedEdges (edges bw.get))
      (blocks (seedWord s) (keyed d)) (blocks (seedWord s) (keyed e))
      (payloads encode (keyed x)) =
        payloads encode (keyed (advance (seedWord s) fw bw d e x).1) := by
  dsimp only [stepRows]
  rw [productRows_eq bw x hn,applyBlocks_scaleTape,←scale_value,productRows_eq _ _ hm,
    applyBlocks_scaleTape,←scale_value]
  rfl

end BitTape.Sparse
#print axioms BitTape.Sparse.squash_payloads
#print axioms BitTape.Sparse.stepRows_eq
