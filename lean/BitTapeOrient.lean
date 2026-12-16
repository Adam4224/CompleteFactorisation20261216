module

public import BitTapeOrientFiber
public import BitTapeOrientSwap
public import BitTapeSparseLayout
public import BitTapeRadix
public import BitTapePorts
public import BitTapeChain
public import BitTapeCompile

@[expose] public section

/-! Both support orientations in one uniform four-tape computation.
After the first radix sort, swapping the coordinates gives the exact
column-table enumeration before the second sort. -/
namespace BitTape.Orient
set_option autoImplicit false
set_option maxRecDepth 4096

open SparseSequentialJoin (sortedEdges)
open SparseSequentialProducts (edges)
open SparseSupportTranspose (Table columns)
variable {m n : ℕ}

def rowPort : Ports StableRadix.Stack Stack where
  slot
    | .src => .src
    | .zero => .back
    | .one => .scratch
  owner
    | .src => some .src
    | .back => some .zero
    | .scratch => some .one
    | .dest => none
  own := by intro i; cases i <;> rfl
  unique := by intro i j; cases i <;> cases j <;> exact fun h=>by first | rfl | cases h

def columnPort : Ports StableRadix.Stack Stack where
  slot
    | .src => .dest
    | .zero => .back
    | .one => .scratch
  owner
    | .src => none
    | .back => some .zero
    | .scratch => some .one
    | .dest => some .src
  own := by intro i; cases i <;> rfl
  unique := by intro i j; cases i <;> cases j <;> exact fun h=>by first | rfl | cases h

theorem row_put (s d : List Cell) :
    rowPort.put (setup [] d) (StableRadix.store s [] []) = setup s d := by
  funext i
  cases i <;> rfl

theorem column_put (s d : List Cell) :
    columnPort.put (setup s []) (StableRadix.store d [] []) = setup s d := by
  funext i
  cases i <;> rfl

abbrev PC := StableRadix.PC ⊕ Swap.PC ⊕ StableRadix.PC

def start : PC := .inl .start
def done : PC := .inr (.inr .done)

def rule : Rule Stack Cell PC :=
  chain (rowPort.wire StableRadix.rule) .done
    (chain Swap.rule .done (columnPort.wire StableRadix.rule) .start) (.inl .start)

theorem stopped : Stopped rule done :=
  chain_stopped _ _ _ (chain_stopped _ _ _ (columnPort.stopped StableRadix.stopped))

def sortPrice (w q : ℕ) := w*(3*(q*(w+w+3))+3)+1
def price (w q : ℕ) := 2*sortPrice w q+q*(7*w+11)+5

theorem sort_run (w : ℕ) (s : Table m (List (Fin n))) (fit : n ≤ 2^w) :
    Runs StableRadix.rule .start (StableRadix.store (raw w (edges s.get)) [] [])
      .done (StableRadix.store (Merge.support w (sortedEdges (edges s.get))) [] [])
      (sortPrice w (edges s.get).length) := by
  have t := StableRadix.runs_sharp w (Sparse.payloads (fun j=>low j w) (edges s.get))
  have len : (input w (Sparse.payloads (fun j=>low j w) (edges s.get))).length =
      (edges s.get).length * (w+w+3) := Sparse.edge_length 0 w (edges s.get)
  rw [Sparse.prepare_payloads s fit,len] at t
  exact t

theorem run (w : ℕ) (s : Table m (List (Fin n))) (hn : n ≤ 2^w) (hm : m ≤ 2^w)
    (nd : ∀ i,(s.get i).Nodup) :
    Runs rule start (setup (raw w (edges s.get)) [])
      done (setup (Merge.support w (sortedEdges (edges s.get)))
        (Merge.support w (sortedEdges (edges (columns s.get).get))))
      (price w (edges s.get).length) := by
  let es := sortedEdges (edges s.get)
  have first := (sort_run w s hn).wire rowPort (setup [] [])
  rw [row_put,row_put] at first
  have swap := Swap.run w (sortedEdges (edges s.get))
  have eq : (sortedEdges (edges s.get)).length=(edges s.get).length := by
    unfold sortedEdges
    rw [List.length_mergeSort]
  rw [swapped s hn nd,eq] at swap
  have last := (sort_run w (columns s.get) hm).wire columnPort (setup (Merge.support w es) [])
  have len := congrArg List.length (swapped s hn nd).symm
  rw [List.length_map,eq] at len
  rw [column_put,column_put,len] at last
  have both := first.follow (rowPort.stopped StableRadix.stopped) (swap.follow Swap.stopped last)
  exact both.mono (by unfold price; omega)

theorem halts (w : ℕ) (s : Table m (List (Fin n))) (hn : n ≤ 2^w) (hm : m ≤ 2^w)
    (nd : ∀ i,(s.get i).Nodup) (p : ℕ) (r : Stream) :
    (compile rule done).Halts r
      (enter start (setup (raw w (edges s.get)) []) p)
      (enter done (setup (Merge.support w (sortedEdges (edges s.get)))
        (Merge.support w (sortedEdges (edges (columns s.get).get)))) p)
      (2*price w (edges s.get).length) :=
  (run w s hn hm nd).halts stopped p r

end BitTape.Orient
#print axioms BitTape.Orient.run
#print axioms BitTape.Orient.halts
