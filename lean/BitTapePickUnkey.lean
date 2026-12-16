module

public import BitTapePickCore
public import BitTapeTickets

@[expose] public section

/-! Move sorted high-first numeric headers to the unkeyed low-first
ID tape. The empty payload of each radix record is discarded. -/
namespace BitTape.Pick
open ScaleRun (maskRow)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 16384
variable {X : Type}
open Tickets (plain plain_cons)
def records (ids : List ℕ) : List Row := ids.map (fun i=>(i,[]))

namespace Unkey

inductive Stack where
  | src | tmp | buffer
  deriving DecidableEq
instance : Fintype Stack := ⟨{.src,.tmp,.buffer},by intro i;cases i <;> simp⟩

def bank {α : Type} (x t o : α) : Stack → α
  | .src => x
  | .tmp => t
  | .buffer => o

inductive PC where
  | seek | take | skip | flush | send | done
  deriving DecidableEq
instance : Fintype PC := ⟨{.seek,.take,.skip,.flush,.send,.done},by intro i;cases i <;> simp⟩

def idle : Stack → Cmd Cell := fun _=>.stay

def rule : Rule Stack Cell PC
  | .seek,h =>
    match h .src with
    | some _ => (.take,bank .pop .stay .stay)
    | none => (.send,idle)
  | .take,h =>
    match h .src with
    | some (.bit b) => (.take,bank .pop (.push (.bit b)) .stay)
    | _ => (.skip,bank .pop .stay .stay)
  | .skip,_ => (.flush,bank .pop .stay .stay)
  | .flush,h =>
    match h .tmp with
    | some c => (.flush,bank .stay .pop (.push c))
    | none => (.seek,bank .stay .stay (.push .last))
  | .send,h =>
    match h .buffer with
    | some c => (.send,bank (.push c) .stay .pop)
    | none => (.done,idle)
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule .done := fun _=>rfl

theorem take (z : List Bool) (x t o : L) :
    Runs rule .take (bank (bits z++ .sep::.last::x) t o)
      .skip (bank (.last::x) ((bits z).reverse++t) o) (z.length+1) := by
  induction z generalizing t with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons b z ih =>
    simp only [bits,List.map_cons,List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (.bit b::t))).mono (by omega)

theorem flush (x t o : L) :
    Runs rule .flush (bank x t o) .seek (bank x [] (.last::(t.reverse++o))) (t.length+1) := by
  induction t generalizing o with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c t ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::o))).mono (by omega)

theorem one (w i : ℕ) (x o : L) :
    Runs rule .seek (bank (ready w (i,[])++x) [] o)
      .seek (bank x [] ((maskRow (low i w)).reverse++o)) (2*w+4) := by
  have h : Runs rule .seek (bank (ready w (i,[])++x) [] o)
      .take (bank (bits (high i w)++ .sep::.last::x) [] o) 1 := by
    simp only [ready,stage,pack,digits,bits,List.map_nil,List.nil_append,
      List.cons_append,List.append_assoc]
    exact .one rfl (by intro j;cases j <;> rfl)
  have g := take (high i w) x [] o
  rw [List.append_nil,show (bits (high i w)).reverse=bits (low i w) by simp [bits,high]] at g
  have z : Runs rule .skip (bank (.last::x) (bits (low i w)) o)
      .flush (bank x (bits (low i w)) o) 1 := .one rfl (by intro j;cases j <;> rfl)
  rw [show (maskRow (low i w)).reverse++o=.last::((bits (low i w)).reverse++o) by
    simp [maskRow,List.reverse_append]]
  exact (((h.trans g).trans z).trans (flush _ _ _)).mono (by simp [bits,high,low];omega)

theorem walk (w : ℕ) (ids : List ℕ) (o : L) :
    Runs rule .seek (bank (output w (records ids)) [] o)
      .send (bank [] [] ((plain w ids).reverse++o)) (ids.length*(2*w+4)+1) := by
  induction ids generalizing o with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact .one rfl (by intro i;cases i <;> rfl)
  | cons i ids ih =>
    rw [show output w (records (i::ids))=ready w (i,[])++output w (records ids) from rfl,
      plain_cons,List.reverse_append,List.append_assoc,List.length_cons]
    exact ((one w i _ o).trans (ih _)).mono (by ring_nf;omega)

theorem send (x o : L) :
    Runs rule .send (bank x [] o) .done (bank (o.reverse++x) [] []) (o.length+1) := by
  induction o generalizing x with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c o ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::x))).mono (by omega)

def price (W q : ℕ) := q*(3*W+5)+2

theorem run (W : ℕ) (ids : List ℕ) :
    Runs rule .seek (bank (output W (records ids)) [] [])
      .done (bank (plain W ids) [] []) (price W ids.length) := by
  have h := walk W ids []
  have g := send [] (plain W ids).reverse
  rw [List.append_nil] at h
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,Tickets.plain_len] at g
  exact (h.trans g).mono (by unfold price;ring_nf;omega)

end Unkey
end BitTape.Pick
#print axioms BitTape.Pick.Unkey.run
