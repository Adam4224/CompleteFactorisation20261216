module

public import BitTapeChronoSelect

@[expose] public section

/-! Remove the ticket headers from replies in restored request order.
Each payload remains terminated and is returned on the original tape. -/
namespace BitTape.Chrono
open Tickets (plain template)
open Lookup (requests TableFit)
open SparseSequentialJoin (attach Ordered)
open PrivateChronologicalScalars (select)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {V : Type} {w b : ℕ} {ids : List ℕ} {xs : List (ℕ × V)}

def flat (vs : List Row) := vs.flatMap (fun p=>ScaleRun.maskRow p.2)

namespace Strip

def bank {α : Type} (x t : α) : Bool → α
  | false => x
  | true => t

inductive PC where
  | seek | send | restore | done
  deriving DecidableEq

instance : Fintype PC := ⟨{.seek,.send,.restore,.done},by intro i;cases i <;> simp⟩

def rule : Rule Bool Cell PC
  | .seek,h =>
    match h false with
    | some .sep => (.send,bank .pop .stay)
    | some _ => (.seek,bank .pop .stay)
    | none => (.restore,bank .stay .stay)
  | .send,h =>
    match h false with
    | some .last => (.seek,bank .pop (.push .last))
    | some c => (.send,bank .pop (.push c))
    | none => (.done,bank .stay .stay)
  | .restore,h =>
    match h true with
    | some c => (.restore,bank (.push c) .pop)
    | none => (.done,bank .stay .stay)
  | .done,_ => (.done,bank .stay .stay)

theorem stopped : Stopped rule .done := by
  intro h
  exact Prod.ext rfl (funext fun i=>by cases i <;> rfl)

theorem seek (z : List Bool) (x t : L) :
    Runs rule .seek (bank (bits z++ .sep::x) t) .send (bank x t) (z.length+1) := by
  induction z with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons b z ih =>
    rw [List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans ih).mono (by omega)

theorem send (z : List Bool) (x t : L) :
    Runs rule .send (bank (ScaleRun.maskRow z++x) t)
      .seek (bank x ((ScaleRun.maskRow z).reverse++t)) (z.length+1) := by
  induction z generalizing t with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons b z ih =>
    simp only [ScaleRun.mask_cons,List.length_cons,List.reverse_cons,List.cons_append,List.append_assoc]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (.bit b::t))).mono (by omega)

theorem row (w : ℕ) (v : Row) (x t : L) :
    Runs rule .seek (bank (ready w v++x) t)
      .seek (bank x ((ScaleRun.maskRow v.2).reverse++t)) (ready w v).length := by
  obtain ⟨i,z⟩ := v
  have a := seek (high i w) (ScaleRun.maskRow z++x) t
  have h : Runs rule .seek (bank (ready w (i,z)++x) t)
      .seek (bank (bits (high i w)++ .sep::(ScaleRun.maskRow z++x)) t) 1 := by
    simp only [Merge.ready_eq,Merge.head,Merge.key,Merge.tailBits,ScaleRun.maskRow,
      List.cons_append,List.append_assoc]
    exact .one rfl (by intro j;cases j <;> rfl)
  exact ((h.trans a).trans (send z x t)).mono (by simp [ready,high,low];omega)

theorem scan (w : ℕ) (vs : List Row) (t : L) :
    Runs rule .seek (bank (output w vs) t) .restore (bank [] ((flat vs).reverse++t))
      ((output w vs).length+1) := by
  induction vs generalizing t with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons v vs ih =>
    rw [show output w (v::vs)=ready w v++output w vs from rfl,List.length_append,
      show flat (v::vs)=ScaleRun.maskRow v.2++flat vs from rfl,List.reverse_append,List.append_assoc]
    exact ((row w v _ t).trans (ih _)).mono (by omega)

theorem restore (x t : L) :
    Runs rule .restore (bank x t) .done (bank (t.reverse++x) []) (t.length+1) := by
  induction t generalizing x with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c t ih =>
    simp only [List.length_cons,List.reverse_cons,List.cons_append,List.append_assoc]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::x))).mono (by omega)

theorem length (w : ℕ) (vs : List Row) : (flat vs).length ≤ (output w vs).length := by
  induction vs with
  | nil => exact le_rfl
  | cons v vs ih =>
    rw [show output w (v::vs)=ready w v++output w vs from rfl,List.length_append,
      show flat (v::vs)=ScaleRun.maskRow v.2++flat vs from rfl,List.length_append]
    simp only [ready,length_stage,ScaleRun.maskRow,bits,List.length_append,List.length_map,
      List.length_singleton]
    omega

theorem run (w : ℕ) (vs : List Row) :
    Runs rule .seek (bank (output w vs) []) .done (bank (flat vs) []) (2*(output w vs).length+2) := by
  have h := scan w vs []
  have g := restore [] (flat vs).reverse
  rw [List.append_nil] at h
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at g
  exact (h.trans g).mono (by have := length w vs; omega)

end Strip
end BitTape.Chrono
#print axioms BitTape.Chrono.Strip.run
