module

public import BitTapePackQueueCommit

@[expose] public section

/-! Restore forward order once, regardless of the number of demands.
A tagged divisor and a failed scan take separate, clean terminal paths. -/
namespace BitTape.Packing.Queue
open BitXCode (T num)
open TreeIO (tape width state)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open ReachedAuxiliaryPivot (Returned)
open BitTape.Compact (bin)
open BitYBackend (Rate Cost)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 56000
variable {N s : ℕ}


def terminal (ctx : T) (y : L) : Returned N s → Store Reg Cell
  | .row rs => place ctx [] ((pivots rs).reverse++y)
  | .failed => mem [] (tape ctx) [] [] [.bit false] [] []
  | .factor d _ => mem [] (tape ctx) (bin d).reverse [] [.last] [] []

def lift (u : Store Port Cell) : Store Reg Cell :=
  mem (u .labels) (u .ctx) (u .pivots) (u .result) (u .ok) [] []

def exportLink : Link Reg Port where
  toSlot
    | .src => some .labels
    | .ctx => some .ctx
    | .digits => some .pivots
    | .rev => some .result
    | .flag => some .ok
    | _ => none
  fromSlot
    | .labels => some .src
    | .ctx => some .ctx
    | .pivots => some .digits
    | .result => some .rev
    | .ok => some .flag
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro i j h;cases i <;> cases h <;> rfl

theorem expose {P : Draw.Block Reg} {n : ℕ} {xs : List Bool} {u v : Store Port Cell}
    (h : P.Exec (lift u) (lift v) xs n) : (exportLink.drawSub P).Exec u v xs n :=
  exportLink.drawRun h (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
    (by intro i e;cases i <;> cases e)

namespace Finish
inductive PC where | beginScan | rows | divisor | done
  deriving DecidableEq
instance : Fintype PC := ⟨{.beginScan,.rows,.divisor,.done},by intro i;cases i <;> simp⟩

def rule : Rule Reg Cell PC
  | .beginScan,v => match v .flag with
    | none => (.rows,mem .stay .stay .stay .stay (.push (.bit true)) .stay .stay)
    | some .last => (.divisor,mem .stay .stay .stay .stay .pop .stay .stay)
    | _ => (.done,fun _=>.stay)
  | .rows,v => match v .rev with
    | some z => (.rows,mem .stay .stay (.push z) .pop .stay .stay .stay)
    | none => (.done,fun _=>.stay)
  | .divisor,v => match v .digits with
    | some z => (.divisor,mem .stay .stay .pop (.push z) .stay .stay .stay)
    | none => (.done,fun _=>.stay)
  | .done,_ => (.done,fun _=>.stay)

def block := (Sweep.identity Reg).call rule .beginScan .done (fun _=>rfl)

theorem rows (c d y : L) :
    Runs rule .rows (mem [] c d y [.bit true] [] []) .done
      (mem [] c (y.reverse++d) [] [.bit true] [] []) (y.length+1) := by
  induction y generalizing d with
  | nil => exact Runs.one rfl (by intro j;cases j <;> rfl)
  | cons z y ih =>
    have a : Runs rule .rows (mem [] c d (z::y) [.bit true] [] []) .rows
        (mem [] c (z::d) y [.bit true] [] []) 1 := Runs.one rfl (by intro j;cases j <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (a.trans (ih (z::d))).mono (by omega)

theorem divisor (c d y : L) :
    Runs rule .divisor (mem [] c d y [] [] []) .done
      (mem [] c [] (d.reverse++y) [] [] []) (d.length+1) := by
  induction d generalizing y with
  | nil => exact Runs.one rfl (by intro j;cases j <;> rfl)
  | cons z d ih =>
    have a : Runs rule .divisor (mem [] c (z::d) y [] [] []) .divisor
        (mem [] c d (z::y) [] [] []) 1 := Runs.one rfl (by intro j;cases j <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (a.trans (ih (z::y))).mono (by omega)

def size : Returned N s → ℕ
  | .row rs => (pivots rs).length
  | .failed => 0
  | .factor d _ => d.size

theorem run (ctx : T) (o : Returned N s) :
    Runs rule .beginScan (terminal ctx [] o) .done (lift (output ctx o)) (size o+2) := by
  cases o with
  | failed =>
    apply Runs.mono _ (show 1 ≤ 0+2 by decide)
    exact Runs.one rfl (by intro i;cases i <;> rfl)
  | row rs =>
    have a : Runs rule .beginScan (terminal ctx [] (.row rs : Returned N s)) .rows
        (mem [] (tape ctx) [] (pivots rs).reverse [.bit true] [] []) 1 := by
      rw [terminal,List.append_nil]
      exact Runs.one rfl (by intro i;cases i <;> rfl)
    have b := rows (tape ctx) [] (pivots rs).reverse
    rw [List.reverse_reverse,List.append_nil,List.length_reverse] at b
    exact (a.trans b).mono (by rw [size];omega)
  | factor d hd =>
    have a : Runs rule .beginScan (terminal ctx [] (.factor d hd : Returned N s)) .divisor
        (mem [] (tape ctx) (bin d).reverse [] [] [] []) 1 := Runs.one rfl (by intro i;cases i <;> rfl)
    have b := divisor (tape ctx) (bin d).reverse []
    rw [List.reverse_reverse,List.append_nil,List.length_reverse,Compact.bin_len] at b
    exact (a.trans b).mono (by rw [size];omega)

theorem exec (ctx : T) (o : Returned N s) :
    block.Exec (terminal ctx [] o) (lift (output ctx o)) (size o+2) :=
  (Sweep.identity Reg).invoke (fun _=>rfl) (run ctx o) (fun _=>rfl) (fun _=>rfl) (by intro j e;cases e)

end Finish
end BitTape.Packing.Queue
#print axioms BitTape.Packing.Queue.Finish.exec
