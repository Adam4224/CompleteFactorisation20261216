module

public import BitTapePass
public import BitTapeSparseStep

@[expose] public section

/-! A uniform physical sparse product, with both inputs and the
empty-row template restored. The operation includes all seven
tape heads. No fresh bits or caller-supplied timing bounds. -/
namespace BitTape.Pass
open SparseSequentialJoin SparseSequentialProducts
open SparseSupportTranspose (Table)
open SparseRecoveryCodec (Code)
open BitSparseIndexed (keyed keyed_length multiply)
open BitTape.Sparse
set_option maxRecDepth 22000
set_option maxHeartbeats 4800000
variable {m n k w : ℕ}

def edgeTape (w : ℕ) (a : Table m (List (Fin n))) :=
  Merge.support w (sortedEdges (edges a.get))

def vector (w : ℕ) (v : Table n (Code k)) := output w (payloads encode (keyed v))

def zeroRows (w k m : ℕ) := input w (payloads encode (zeros (V:=Code k) m))

def weight (a : Table m (List (Fin n))) := (edges a.get).length

def price (e m n w k : ℕ) := 40*(e+m+n+1)*(w+k+3)^2

theorem fits_price (e m n w k : ℕ) :
    firstFee e n (e*(w+k+3)) (m*(w+k+3)) w k + 1 +
      lastFee w ((e+m)*(w+k+3)) ((e+m)*(w+k+3)) (e+m) ≤ price e m n w k := by
  unfold firstFee lastFee price
  ring_nf
  omega

variable (a : Table m (List (Fin n))) (v : Table n (Code k))

theorem fits (hm : m ≤ 2^w) :
    Reduce.Fit w k (radix w (payloads encode (contributions a v))) := by
  rw [←payloads_radix]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact ⟨sorted_fit a v hm y hy,length_encode _⟩

theorem run (hm : m ≤ 2^w) (hn : n ≤ 2^w) :
    Runs rule start (store (edgeTape w a) (vector w v) (zeroRows w k m) [])
      done (store (edgeTape w a) (vector w v) (zeroRows w k m) (vector w (multiply a v).1))
      (price (weight a) m n w k) := by
  have g := generate (input w (payloads encode (zeros (V:=Code k) m))) (edge_fit a hn) (keyed_fit v hn)
  dsimp only at g
  rw [input_contributions a v w,merge_payloads a v,input_stream_length,zeros_length,
    length_payloads,keyed_length] at g
  have c := gather (edgeTape w a) (vector w v) (zeroRows w k m)
    (payloads encode (contributions a v)) (fits a v hm)
  rw [sorted_length,contributions_length,length_radix,length_payloads,length_contributions,
    ←payloads_radix,squash_payloads,combine_radix a v hm] at c
  have proof := g.follow produced c
  apply proof.mono
  simp only [sortedEdges,List.length_mergeSort]
  exact fits_price _ _ _ _ _

theorem halts (hm : m ≤ 2^w) (hn : n ≤ 2^w) (p : ℕ) (r : Stream) :
    (compile rule done).Halts r
      (enter start (store (edgeTape w a) (vector w v) (zeroRows w k m) []) p)
      (enter done (store (edgeTape w a) (vector w v) (zeroRows w k m)
        (vector w (multiply a v).1)) p)
      (2*price (weight a) m n w k) :=
  (run a v hm hn).halts stopped p r

end BitTape.Pass
#print axioms BitTape.Pass.run
#print axioms BitTape.Pass.halts
