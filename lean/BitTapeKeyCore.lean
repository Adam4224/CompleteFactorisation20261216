module

public import BitTapePassProduct
public import BitTapeFieldCore
public import BitTapeZeroBits

@[expose] public section

/-! Index an ascending sequence of keyless field coefficients. The
width template doubles as the internal little-endian counter. -/
namespace BitTape.Key
open BitTape.Field (poly word)
open SparseRecoveryCodec (Code PolyTape)
open SparseSupportTranspose (Table)
open Sparse (encode payloads)
open ScaleRun (maskRow)
open BitSparseIndexed (tabulate keyed)
open Pass (vector)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000
variable {n k : ℕ}

abbrev L := List Cell

inductive Stack where
  | key | src | dst | tmp | saved | rev
  deriving DecidableEq

instance : Fintype Stack := ⟨{.key,.src,.dst,.tmp,.saved,.rev},by intro i;cases i <;> simp⟩

def bank {α : Type} (q x y t a b : α) : Stack → α
  | .key => q
  | .src => x
  | .dst => y
  | .tmp => t
  | .saved => a
  | .rev => b

def setup (q x y : L) : Store Stack Cell := bank q x y [] [] []

inductive PC where
  | test | take | emit | payload | bump (c : Bool) | reset | clear | restore | output | done
  deriving DecidableEq, Fintype

def start := PC.test
def done := PC.done
def idle : Stack → Cmd Cell := fun _=>.stay

def rule : Rule Stack Cell PC
  | .test,h =>
    match h .src with
    | none => (.clear,idle)
    | some _ => (.take,bank .stay .stay .stay .stay .stay (.push .mark))
  | .take,h =>
    match h .key with
    | some c => (.take,bank .pop .stay .stay (.push c) .stay .stay)
    | none => (.emit,idle)
  | .emit,h =>
    match h .tmp with
    | some c => (.emit,bank (.push c) .stay .stay .pop .stay (.push c))
    | none => (.payload,bank .stay .stay .stay .stay .stay (.push .sep))
  | .payload,h =>
    match h .src with
    | some .last => (.bump true,bank .stay .pop .stay .stay (.push .last) (.push .last))
    | some c => (.payload,bank .stay .pop .stay .stay (.push c) (.push c))
    | none => (.done,idle)
  | .bump carry,h =>
    match h .key with
    | some (.bit b) => (.bump (b && carry),bank .pop .stay .stay (.push (.bit (b != carry))) .stay .stay)
    | _ => (.reset,idle)
  | .reset,h =>
    match h .tmp with
    | some c => (.reset,bank (.push c) .stay .stay .pop .stay .stay)
    | none => (.test,idle)
  | .clear,h =>
    match h .key with
    | some _ => (.clear,bank .pop .stay .stay .stay .stay .stay)
    | none => (.restore,idle)
  | .restore,h =>
    match h .saved with
    | some c => (.restore,bank .stay (.push c) .stay .stay .pop .stay)
    | none => (.output,idle)
  | .output,h =>
    match h .rev with
    | some c => (.output,bank .stay .stay (.push c) .stay .stay .pop)
    | none => (.done,idle)
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule done := fun _=>rfl

theorem take (q x t a b : L) :
    Runs rule .take (bank q x [] t a b) .emit (bank [] x [] (q.reverse++t) a b) (q.length+1) := by
  induction q generalizing t with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons d q ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (d::t))).mono (by omega)

theorem emit (q x t a b : L) :
    Runs rule .emit (bank q x [] t a b) .payload
      (bank (t.reverse++q) x [] [] a (.sep::(t.reverse++b))) (t.length+1) := by
  induction t generalizing q b with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons d t ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (d::q) (d::b))).mono (by omega)

theorem payload (v : List Bool) (q x a b : L) :
    Runs rule .payload (bank q (maskRow v++x) [] [] a b) (.bump true)
      (bank q x [] [] ((maskRow v).reverse++a) ((maskRow v).reverse++b)) (v.length+1) := by
  induction v generalizing a b with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons d v ih =>
    simp only [List.length_cons,ScaleRun.mask_cons,List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (.bit d::a) (.bit d::b))).mono (by omega)

theorem bump (c : Bool) (v : List Bool) (x t a b : L) :
    Runs rule (.bump c) (bank (bits v) x [] t a b) .reset
      (bank [] x [] ((bits (Zero.bump c v)).reverse++t) a b) (v.length+1) := by
  induction v generalizing c t with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons d v ih =>
    simp only [List.length_cons,Zero.bump,bits,List.map_cons,List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans
      (ih (d && c) (.bit (d != c)::t))).mono (by omega)

theorem reset (q x t a b : L) :
    Runs rule .reset (bank q x [] t a b) .test (bank (t.reverse++q) x [] [] a b) (t.length+1) := by
  induction t generalizing q with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons d t ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (d::q))).mono (by omega)

end BitTape.Key
#print axioms BitTape.Key.bump
