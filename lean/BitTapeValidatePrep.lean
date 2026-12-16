module

public import BitTapeValidateQuery
public import BitTapeValidateCalls
public import BitTapeZero

@[expose] public section

/-! Only the unary row count and low-first distinguished index are
loaded. The query construction supplies both of Zero's templates. -/
namespace BitTape.Validate.Prep

abbrev Stack := Option Query.Stack
abbrev PC := Query.PC ⊕ Zero.PC

def bank (count : List Cell) (q : Store Query.Stack Cell) : Store Stack Cell
  | none => count
  | some i => q i

def initial (w n i : ℕ) : Store Stack Cell :=
  bank (List.replicate n .mark) (Query.store (bits (low i w)) [] [] [] [])

def prepared (w n i : ℕ) : Store Stack Cell :=
  bank (Pass.zeroRows w 1 n) (Query.store [] (Merge.support w [(i,0)]) [] [] [])

def queryPort : Ports Query.Stack Stack where
  slot := some
  owner := id
  own _ := rfl
  unique _ _ h := h.symm

def zeroPort : Ports Zero.Stack Stack where
  slot
    | .src => none
    | .counter => some .counter
    | .payload => some .payload
    | .scratch => some .scratch
    | .reverseOut => some .index
  owner
    | none => some .src
    | some .counter => some .counter
    | some .payload => some .payload
    | some .scratch => some .scratch
    | some .index => some .reverseOut
    | some .query => none
  own := by intro i; cases i <;> rfl
  unique := by
    rintro (_|i) j h
    · cases j <;> first | rfl | cases h
    · cases i <;> cases j <;> first | rfl | cases h

private theorem query_place (count : List Cell) (q : Store Query.Stack Cell) :
    queryPort.put (bank count (Query.store [] [] [] [] [])) q = bank count q := by
  funext i; cases i <;> rfl

private theorem zero_place (query count n p s a : List Cell) :
    zeroPort.put (bank [] (Query.store [] query [] [] [])) (Zero.store count n p s a) =
      bank count (Query.store a query n p s) := by
  funext i
  rcases i with _ | i
  · rfl
  · cases i <;> rfl

def start : PC := .inl .start
def done : PC := .inr .done

def rule : Rule Stack Cell PC := chain (queryPort.wire Query.rule) .done (zeroPort.wire Zero.rule) .start

theorem stopped : Stopped rule done := chain_stopped _ _ _ (zeroPort.stopped Zero.stopped)

def price (w n : ℕ) := 3*w+5+Zero.price w 1 n

theorem request_eq (w i : ℕ) : Query.request (low i w) = Merge.support w [(i,0)] := by
  have len : (low i w).length = w := by simp [low]
  have rev : (bits (low i w)).reverse = bits (high i w) := by simp [bits,high]
  rw [Query.request,len,rev,Query.zeros_bits,←Zero.low_zero]
  simp [Merge.support,output,block,stage,pack,BitTape.digits,bits]

theorem runs (w n i : ℕ) : Runs rule start (initial w n i) done (prepared w n i) (price w n) := by
  let q := Merge.support w [(i,0)]
  have query := Query.runs (low i w)
  have len : (low i w).length = w := by simp [low]
  rw [len,request_eq,Query.zeros_bits] at query
  have first := query.wire queryPort (bank (List.replicate n .mark) (Query.store [] [] [] [] []))
  rw [query_place,query_place] at first
  have second := (Zero.runs w 1 n).wire zeroPort (bank [] (Query.store [] q [] [] []))
  simp only [Zero.initial,zero_place] at second
  have shape : input w (Zero.rows 1 n) = Pass.zeroRows w 1 n := by
    rw [Pass.zeroRows,Sparse.zeros_payload]
    rfl
  rw [shape] at second
  exact first.follow (queryPort.stopped Query.stopped) second

theorem halts (w n i cursor : ℕ) (stream : Stream) :
    (compile rule done).Halts stream (enter start (initial w n i) cursor)
      (enter done (prepared w n i) cursor) (2*price w n) :=
  (runs w n i).halts stopped cursor stream

end BitTape.Validate.Prep
#print axioms BitTape.Validate.Prep.halts
