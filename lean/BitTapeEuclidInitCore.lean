module

public import BitTapeEuclidFrame

@[expose] public section

/-! Construct both Euclidean inputs from the chronological scalar
stream itself. The first word provides the width for the two unit
coefficients. Each observation adds one zero to the first remainder.
Each pair adds one marker to the stopping threshold. -/
namespace BitTape.Euclid.Init
open BitTape.Sparse (encode)
open BitTape.Field (word poly)
open SparseRecoveryCodec (Code PolyTape oneCode)
open BitTape.ScaleRun (maskRow)
open BitTape.Degree (tally)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
inductive Stack where
  | src | x | y | b | m | temp
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.src,.x,.y,.b,.m,.temp},by intro i; cases i <;> simp⟩

inductive PC where
  | start | first | scan | restore | ready (odd : Bool) | read (odd : Bool) | push (odd : Bool) | done
  deriving Fintype, DecidableEq

def bank {α : Type} (a x y b m t : α) : Stack → α
  | .src => a
  | .x => x
  | .y => y
  | .b => b
  | .m => m
  | .temp => t

def idle : Stack → Cmd Cell := fun _ => .stay
def both (c : Cell) : Stack → Cmd Cell := bank .stay (.push c) .stay (.push c) .stay .stay

def rule : Rule Stack Cell PC
  | .start,_ => (.first,both .last)
  | .first,h =>
    match h .src with
    | none => (.done,idle)
    | some c => (.scan,bank .pop .stay .stay .stay .stay (.push c))
  | .scan,h =>
    match h .src with
    | some (.bit d) => (.scan,bank .pop (.push (.bit false)) .stay (.push (.bit false)) .stay
        (.push (.bit d)))
    | _ => (.restore,both (.bit true))
  | .restore,h =>
    match h .temp with
    | none => (.ready false,idle)
    | some c => (.restore,bank (.push c) .stay .stay .stay .stay .pop)
  | .ready p,h =>
    match h .src with
    | none => (.done,idle)
    | some _ => (.read p,bank .stay (.push .last) .stay .stay .stay .stay)
  | .read p,h =>
    match h .src with
    | some (.bit d) => (.read p,bank .pop (.push (.bit false)) .stay .stay .stay (.push (.bit d)))
    | _ => (.push (!p),bank .pop .stay .stay .stay (if p then .push .mark else .stay) (.push .last))
  | .push p,h =>
    match h .temp with
    | none => (.ready p,idle)
    | some c => (.push p,bank .stay .stay (.push c) .stay .stay .pop)
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule .done := fun _ => rfl
abbrev Run := Runs rule

def zeros (n : ℕ) : L := bits (List.replicate n false)

theorem zero_succ (n : ℕ) : zeros (n+1) = zeros n ++ [.bit false] := by
  simp [zeros,bits,List.replicate_succ']

theorem unit_word (k : ℕ) :
    word (oneCode (k+1)) = .bit true :: (zeros k ++ [.last]) := by
  have e : encode (oneCode (k+1)) = true :: List.replicate k false := by
    unfold encode oneCode SparseBitField.toBlock
    rw [List.ofFn_succ]
    have h : (fun i : Fin k => decide (([1] : SparseBitPolynomial.Word).getD i.succ.val 0 ≠ 0)) =
        fun _ => false := by
      funext i
      simp [List.getD]
    rw [h]
    simp [List.getD]
  simp [word,maskRow,e,zeros,bits]

theorem scan (xs : List Bool) (s v t : L) :
    Run .scan (bank (bits xs ++ .last::s) v [] v [] t)
      .restore (bank (.last::s) (.bit true::(zeros xs.length ++ v)) []
        (.bit true::(zeros xs.length ++ v)) [] ((bits xs).reverse ++ t)) (xs.length+1) := by
  induction xs generalizing v t with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons d xs ih =>
    have h : Run .scan (bank (bits (d::xs) ++ .last::s) v [] v [] t)
        .scan (bank (bits xs ++ .last::s) (.bit false::v) [] (.bit false::v) [] (.bit d::t)) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [List.length_cons,zero_succ,List.reverse_cons,bits,List.map_cons,
      List.append_assoc,List.singleton_append,Nat.one_add] using h.trans (ih _ _)

theorem restore (s v t : L) :
    Run .restore (bank s v [] v [] t) (.ready false)
      (bank (t.reverse ++ s) v [] v [] []) (t.length+1) := by
  induction t generalizing s with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c t ih =>
    have h : Run .restore (bank s v [] v [] (c::t)) .restore (bank (c::s) v [] v [] t) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      Nat.one_add] using h.trans (ih _)

end BitTape.Euclid.Init
#print axioms BitTape.Euclid.Init.unit_word
