module

public import BitTapeTrialJoin

@[expose] public section

/-! Clear all generated tapes, including the masks, answer scratch,
advanced vector and supplied scalar packet. Keep the field, original
edge data, status and answer. -/
namespace BitTape.Trial
open SparseSupportTranspose (Table columns)
open SparseRecoveryCodec (Code)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
open SparseSequentialProducts (edges)
open BitTape.Pass (weight vector zeroRows)
open BitTape.Site (Layout initial finalLayout)
set_option maxHeartbeats 6800000
set_option maxRecDepth 34000
set_option synthInstance.maxSize 100000
variable {m n k w : ℕ}

def retain : Stack → Bool
  | .inl .literal | .inr .edge | .inr .status | .inr .ans => true
  | _ => false

def program := compute.seq (Sweep.program retain)
def room (m n w k : ℕ) := 10*(m+n+1)*(w+k+3)
def price (b m n w k : ℕ) := 2*ticks b m n w k + room m n w k + 2

def output (f edge : L) (w : ℕ) (z : Solve.Answer) :=
  bank {literal := f} {edge, status := [.bit z.isSome], ans := Validate.binary w z}

variable (s : Seed k) (a : Table m (List (Fin n))) (i : Fin m)
variable (d : Table m (Code k)) (e : Table n (Code k)) (x u : Table m (Code k))

theorem initial_bound (j : Stack) (h : retain j = false) :
    (input s a i d e x u w j).length ≤ room m n w k := by
  rcases j with j|j <;> cases j <;> try contradiction
  all_goals
    simp only [input,loaded,initial,Site.raw,Site.marked,Site.base,Site.source,bank,Site.bank,live,
      Sample.counter,Dot.blank,Lookup.support_length,zeroRows,Sparse.zeros_length,Column.length_source,
      BitSparseIndexed.keyed_length,vector,Sparse.output_length,ScaleRun.maskRow,List.length_append,
      bits,List.length_map,Sparse.length_encode,List.length_replicate,List.length_nil,List.length_cons]
  all_goals unfold room; ring_nf; omega

theorem run (kp : 0<k) (hm : m≤2^w) (hn : n≤2^w) (nd : ∀ j,(a.get j).Nodup) :
    program.Exec (input s a i d e x u w)
      (output (Field.literal (seedWord s)) (matrix a w) w (reply s a i d e x u))
      (price (weight a) m n w k) := by
  apply (compute_run s a i d e x u kp hm hn nd).sweep retain (initial_bound s a i d e x u)
  funext j; rcases j with j|j <;> cases j <;> rfl

theorem halts (kp : 0<k) (hm : m≤2^w) (hn : n≤2^w) (nd : ∀ j,(a.get j).Nodup) :
    program.Paid (input s a i d e x u w)
      (output (Field.literal (seedWord s)) (matrix a w) w (reply s a i d e x u))
      (2*price (weight a) m n w k) :=
  (run s a i d e x u kp hm hn nd).paid

end BitTape.Trial
#print axioms BitTape.Trial.halts
