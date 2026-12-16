module

public import BitTapePackQueueCommit

@[expose] public section

/-! Account separately for the label and pivot suffixes reclaimed
when an entire public pivot attempt stops early. -/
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


namespace Commit

theorem emit (l c y : L) (x : T) :
    Runs rule .head (mem l c [] y [] (tape (.pair (.tag 1) x)) []) .done
      (mem l c [] ((segment x).reverse++y) [] [] []) (width x+5) := by
  have a0 : Runs rule .head (mem l c [] y [] (.bit false::.bit false::.bit true::.bit true::(tape x)) []) .tag
      (mem l c [] y [] (.bit false::.bit true::.bit true::(tape x)) []) 1 := Runs.one rfl (by intro j;cases j <;> rfl)
  have a1 : Runs rule .tag (mem l c [] y [] (.bit false::.bit true::.bit true::(tape x)) []) .skip
      (mem l c [] y [] (.bit true::.bit true::(tape x)) []) 1 := Runs.one rfl (by intro j;cases j <;> rfl)
  have a2 : Runs rule .skip (mem l c [] y [] (.bit true::.bit true::(tape x)) []) .check
      (mem l c [] y [] (.bit true::(tape x)) []) 1 := Runs.one rfl (by intro j;cases j <;> rfl)
  have a3 : Runs rule .check (mem l c [] y [] (.bit true::(tape x)) []) .accept
      (mem l c [] y [] (tape x) []) 1 := Runs.one rfl (by intro j;cases j <;> rfl)
  have e := accept l c y (tape x)
  rw [TreeIO.tape_len] at e
  rw [segment,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]
  exact ((((a0.trans a1).trans a2).trans a3).trans e).mono (by omega)

theorem reject (l c y : L) :
    Runs rule .head (mem l c [] y [] (tape (.pair (.tag 0) .nil)) []) .done
      (mem [] c [] [] [.bit false] [] []) (l.length+y.length+5) := by
  have a0 : Runs rule .head (mem l c [] y [] (.bit false::.bit true::.bit true::[]) []) .tag
      (mem l c [] y [] (.bit true::.bit true::[]) []) 1 := Runs.one rfl (by intro j;cases j <;> rfl)
  have a1 : Runs rule .tag (mem l c [] y [] (.bit true::.bit true::[]) []) .reject
      (mem l c [] y [.bit false] (.bit true::[]) []) 1 := Runs.one rfl (by intro j;cases j <;> rfl)
  have a2 : Runs rule .reject (mem l c [] y [.bit false] (.bit true::[]) []) .wipe
      (mem l c [] y [.bit false] [] []) 1 := Runs.one rfl (by intro j;cases j <;> rfl)
  exact (((a0.trans a1).trans a2).trans (wipe _ _ _ _ _)).mono (by omega)

theorem divisor (l c y : L) (d : ℕ) :
    Runs rule .head (mem l c [] y [] (tape (.pair (.tag 2) (num d))) []) .done
      (mem [] c (bin d).reverse [] [.last] [] []) (l.length+y.length+4*d.size+9) := by
  have a0 : Runs rule .head (mem l c [] y [] (.bit false::.bit false::.bit true::.bit false::.bit true::.bit true::(tape (num d))) []) .tag
      (mem l c [] y [] (.bit false::.bit true::.bit false::.bit true::.bit true::(tape (num d))) []) 1 := Runs.one rfl (by intro j;cases j <;> rfl)
  have a1 : Runs rule .tag (mem l c [] y [] (.bit false::.bit true::.bit false::.bit true::.bit true::(tape (num d))) []) .skip
      (mem l c [] y [] (.bit true::.bit false::.bit true::.bit true::(tape (num d))) []) 1 := Runs.one rfl (by intro j;cases j <;> rfl)
  have a2 : Runs rule .skip (mem l c [] y [] (.bit true::.bit false::.bit true::.bit true::(tape (num d))) []) .check
      (mem l c [] y [] (.bit false::.bit true::.bit true::(tape (num d))) []) 1 := Runs.one rfl (by intro j;cases j <;> rfl)
  have a3 : Runs rule .check (mem l c [] y [] (.bit false::.bit true::.bit true::(tape (num d))) []) .more
      (mem l c [] y [.last] (.bit true::.bit true::(tape (num d))) []) 1 := Runs.one rfl (by intro j;cases j <;> rfl)
  have a4 : Runs rule .more (mem l c [] y [.last] (.bit true::.bit true::(tape (num d))) []) .finalTag
      (mem l c [] y [.last] (.bit true::(tape (num d))) []) 1 := Runs.one rfl (by intro j;cases j <;> rfl)
  have a5 : Runs rule .finalTag (mem l c [] y [.last] (.bit true::(tape (num d))) []) .first
      (mem l c [] y [.last] (tape (num d)) []) 1 := Runs.one rfl (by intro j;cases j <;> rfl)
  have e := digits l c [] y (BitXHeap.encode d.size d)
  rw [List.append_nil,BitXHeap.encode_length] at e
  have b : tape (num d)=tape (.bits (BitXHeap.encode d.size d)) := congrArg tape (BitXCode.num_eq d)
  rw [←b] at e
  exact (((((((a0.trans a1).trans a2).trans a3).trans a4).trans a5).trans e).trans (wipe _ _ _ _ _)).mono (by omega)

end Commit

def follow (ctx : T) (l y : L) (p : ℕ) : Answer N s → Store Reg Cell
  | .row w => place ctx l ((segment (pivotTree ((p,1),w))).reverse++y)
  | .failed => mem [] (tape ctx) [] [] [.bit false] [] []
  | .factor d _ => mem [] (tape ctx) (bin d).reverse [] [.last] [] []

def disposal (l y : L) : Answer N s → ℕ
  | .row _ => 0
  | .failed => l.length+y.length
  | .factor _ _ => l.length+y.length

theorem dwidth (d : ℕ) : d.size ≤ width (num d) := by
  have aux (xs : List Bool) : xs.length≤width (.bits xs) := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons b xs ih =>
      rw [show T.bits (b::xs)=.pair (.bit b) (.bits xs) from rfl,TreeIO.pair_width,List.length_cons]
      omega
  have h := aux (BitXHeap.encode d.size d)
  rw [BitXHeap.encode_length,← BitXCode.num_eq] at h
  exact h

theorem commit (ctx : T) (l y : L) (p : ℕ) (o : Answer N s) :
    Commit.block.Exec (invoke ctx l y (replyTree p o) false) (follow ctx l y p o)
      (4*width (replyTree p o)+9+disposal l y o) := by
  suffices a : Runs Commit.rule .head (invoke ctx l y (replyTree p o) false) .done
      (follow ctx l y p o) (4*width (replyTree p o)+9+disposal l y o) from
    (Sweep.identity Reg).invoke (fun _=>rfl) a (fun _=>rfl) (fun _=>rfl) (by intro j e;cases e)
  cases o with
  | failed =>
    apply (Commit.reject l (tape ctx) y).mono
    rw [disposal];omega
  | row r =>
    apply (Commit.emit l (tape ctx) y (pivotTree ((p,1),r))).mono
    rw [disposal,replyTree,TreeIO.pair_width];omega
  | factor d hd =>
    apply (Commit.divisor l (tape ctx) y d).mono
    have := dwidth d
    rw [disposal,replyTree,TreeIO.pair_width];omega

end BitTape.Packing.Queue
#print axioms BitTape.Packing.Queue.commit
