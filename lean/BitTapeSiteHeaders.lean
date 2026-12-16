module

public import BitTapeSite

@[expose] public section

/-! The input streams specify raw row-major edges, unary dimensions,
width templates, three diagonal sources, a literal field word and a
keyed initial vector. The supports and zero rows are built here. -/
namespace BitTape.Site
open SparseSupportTranspose (Table columns)
open SparseSequentialProducts (edges)
open BitTape.Pass (edgeTape zeroRows weight)
set_option maxHeartbeats 5000000
set_option maxRecDepth 26000
set_option synthInstance.maxSize 4096

structure Supply where
  ds : L
  es : L
  us : L
  f : L
  x : L
  zero : L
  count : L

def base (b : Supply) : Layout :=
  {dRaw := b.ds, eRaw := b.es, uRaw := b.us, literal := b.f, vector := b.x, zero := b.zero, count := b.count}

def marked (v : Layout) (w k m n : ℕ) : Layout :=
  {v with
    fwZero := List.replicate m .mark
    bwZero := List.replicate n .mark
    a := bits (List.replicate w false)
    b := bits (List.replicate k false)
    c := bits (List.replicate w false)
    middle := bits (List.replicate k false)}

def raw (b : Supply) (w k m n : ℕ) (es : List (ℕ×ℕ)) :=
  marked {base b with fwEdge := Orient.raw w es} w k m n

def blanked (b : Supply) (w k m n : ℕ) (fw bw : L) : Layout :=
  {base b with fwEdge := fw, bwEdge := bw, fwZero := zeroRows w k m, bwZero := zeroRows w k n}

def twoZeros := chain (rowZero.wire Zero.rule) .done (colZero.wire Zero.rule) .start
def headers := chain (orient.wire Orient.rule) Orient.done twoZeros (.inl .start)
def headStart : Orient.PC ⊕ Zero.PC ⊕ Zero.PC := .inl Orient.start
def headDone : Orient.PC ⊕ Zero.PC ⊕ Zero.PC := .inr (.inr .done)

theorem headers_stop : Stopped headers headDone :=
  chain_stopped _ _ _ (chain_stopped _ _ _ (colZero.stopped Zero.stopped))

theorem zeros (b : Supply) (w k m n : ℕ) (fw bw : L) :
    Runs twoZeros (.inl .start) (bank (marked {base b with fwEdge := fw, bwEdge := bw} w k m n))
      (.inr .done) (bank (blanked b w k m n fw bw))
      (Zero.price w k m+1+Zero.price w k n) := by
  let mid : Layout := {blanked b w k m n fw bw with
    bwZero := List.replicate n .mark
    c := bits (List.replicate w false)
    middle := bits (List.replicate k false)}
  have h := (Zero.runs w k m).wire rowZero (bank mid)
  have j := (Zero.runs w k n).wire colZero (bank mid)
  rw [Zero.initial,rowZero_bank,rowZero_bank,Zero.rows,←Sparse.zeros_payload] at h
  rw [Zero.initial,colZero_bank,colZero_bank,Zero.rows,←Sparse.zeros_payload] at j
  exact h.follow (rowZero.stopped Zero.stopped) j

def headerFee (i w k m n : ℕ) :=
  Orient.price w i+1+(Zero.price w k m+1+Zero.price w k n)

variable {m n : ℕ}

theorem header_run (b : Supply) (w k : ℕ) (a : Table m (List (Fin n)))
    (hm : m ≤ 2^w) (hn : n ≤ 2^w) (nd : ∀ i,(a.get i).Nodup) :
    Runs headers headStart (bank (raw b w k m n (edges a.get))) headDone
      (bank (blanked b w k m n (edgeTape w a) (edgeTape w (columns a.get))))
      (headerFee (weight a) w k m n) := by
  have h := (Orient.run w a hn hm nd).wire orient (bank (marked (base b) w k m n))
  rw [orient_bank,orient_bank] at h
  exact h.follow (orient.stopped Orient.stopped)
    (zeros b w k m n (edgeTape w a) (edgeTape w (columns a.get)))

end BitTape.Site
#print axioms BitTape.Site.header_run
