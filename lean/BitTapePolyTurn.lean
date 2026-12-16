module

public import BitTapeFieldCore

@[expose] public section

/-! Horner iteration extracts one coefficient from the reversed
left input. Its length supplies exactly the zero bits for the shift.
No global field-width counter is read. -/
namespace BitTape.PolyTimes
open SparseRecoveryCodec (Code PolyTape plus times scale)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
open BitTape.Field (literal poly word)
set_option autoImplicit false
set_option maxRecDepth 28000
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 5600000
variable {k : ℕ}

abbrev L := List Cell
namespace Turn

inductive Stack where
  | queue | coeff | sum | scaled | newSum | tmp
  deriving DecidableEq, Repr

instance : Fintype Stack :=
  ⟨{.queue,.coeff,.sum,.scaled,.newSum,.tmp},by intro i; cases i <;> simp⟩

def bank {α : Type} (q c a b y t : α) : Stack → α
  | .queue => q
  | .coeff => c
  | .sum => a
  | .scaled => b
  | .newSum => y
  | .tmp => t

def setup (q c a b y : L) : Store Stack Cell := bank q c a b y []

inductive PC where
  | start | bits | flip | clearC | clearA | clearB | save | restore | done
  deriving DecidableEq, Repr

instance : Fintype PC :=
  ⟨{.start,.bits,.flip,.clearC,.clearA,.clearB,.save,.restore,.done},
    by intro i; cases i <;> simp⟩

def idle : Stack → Cmd Cell := fun _=>.stay

def rule : Rule Stack Cell PC
  | .start,_ => (.bits,bank .stay .stay (.push .last) .stay .stay .stay)
  | .bits,h =>
    match h .queue with
    | some .last => (.flip,bank .pop .stay .stay .stay .stay (.push .last))
    | some c => (.bits,bank .pop .stay (.push (.bit false)) .stay .stay (.push c))
    | none => (.done,idle)
  | .flip,h =>
    match h .tmp with
    | some c => (.flip,bank .stay (.push c) .stay .stay .stay .pop)
    | none => (.done,idle)
  | .clearC,h =>
    match h .coeff with
    | some _ => (.clearC,bank .stay .pop .stay .stay .stay .stay)
    | none => (.clearA,idle)
  | .clearA,h =>
    match h .sum with
    | some _ => (.clearA,bank .stay .stay .pop .stay .stay .stay)
    | none => (.clearB,idle)
  | .clearB,h =>
    match h .scaled with
    | some _ => (.clearB,bank .stay .stay .stay .pop .stay .stay)
    | none => (.save,idle)
  | .save,h =>
    match h .newSum with
    | some c => (.save,bank .stay .stay .stay .stay .pop (.push c))
    | none => (.restore,idle)
  | .restore,h =>
    match h .tmp with
    | some c => (.restore,bank .stay .stay (.push c) .stay .stay .pop)
    | none => (.done,idle)
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule .done := fun _=>rfl

theorem read_bits (u : List Bool) (q a t : L) :
    Runs rule .bits (bank (ScaleRun.maskRow u++q) [] a [] [] t)
      .flip (bank q [] (bits (List.replicate u.length false)++a) [] []
        ((ScaleRun.maskRow u).reverse++t)) (u.length+1) := by
  induction u generalizing a t with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons d u ih =>
    have h := ih (.bit false::a) (.bit d::t)
    rw [List.length_cons,List.replicate_succ',bits,List.map_append,List.map_singleton]
    simp only [ScaleRun.mask_cons,List.cons_append,List.reverse_cons,List.append_assoc]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem flip (q c a t : L) :
    Runs rule .flip (bank q c a [] [] t) .done (setup q (t.reverse++c) a [] []) (t.length+1) := by
  induction t generalizing c with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons d t ih =>
    have h := ih (d::c)
    simp only [List.length_cons,List.cons_append,List.reverse_cons,List.append_assoc]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem extract (u : Code k) (q a : L) :
    Runs rule .start (setup (word u++q) [] a [] [])
      .done (setup q (word u) (word (0 : Code k)++a) [] []) (2*k+4) := by
  have f : Runs rule .start (setup (word u++q) [] a [] [])
      .bits (bank (word u++q) [] (.last::a) [] [] []) 1 :=
    .one rfl (by intro i; cases i <;> rfl)
  have h := read_bits (Sparse.encode u) q (.last::a) []
  rw [List.append_nil,Sparse.length_encode] at h
  have t := flip q [] (bits (List.replicate k false)++ .last::a) (word u).reverse
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,BitTape.Field.word_length] at t
  have eq : word (0 : Code k)++a=bits (List.replicate k false)++ .last::a := by
    simp [word,ScaleRun.maskRow]
  rw [eq]
  exact ((f.trans h).trans t).mono (by omega)

end Turn
end BitTape.PolyTimes
#print axioms BitTape.PolyTimes.Turn.extract
