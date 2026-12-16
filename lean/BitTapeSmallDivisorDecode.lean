module

public import BitTapeSmallDivisor
public import BitTapeSweep

@[expose] public section

/-! Unwrap an optional divisor from the deterministic local tree machine.
A nil outer tag emits zero. Otherwise read the signless magnitude spine,
pushing each decoded digit on an initially empty stack and reversing once. -/
namespace BitTape.SmallDivisor
open BitXCode (T num)
open BitYPre (reportedTree)
open SmallFactorBranch (Divisor)
open BitTape.Pair (Port setup)
open BitTape.Compact (bin)
open BitTape.TreeIO (tape)
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def out {N : ℕ} : Option (Divisor N) → ℕ
  | none => 0
  | some d => d.val

namespace Decoder
inductive PC where
  | start | node | digit | first | second | finish | rewind | done
  deriving DecidableEq

instance : Fintype PC where
  elems := {.start,.node,.digit,.first,.second,.finish,.rewind,.done}
  complete i := by cases i <;> simp

def cmd (x y : Cmd Cell) : Port → Cmd Cell
  | .x => x
  | .arg => y
  | _ => .stay

def rule : Rule Port Cell PC
  | .start,v => match v .x with
    | some (.bit false) => (.node,cmd .pop .stay)
    | _ => (.done,cmd .pop .stay)
  | .node,v => match v .x with
    | some (.bit false) => (.digit,cmd .pop .stay)
    | _ => (.finish,cmd .pop .stay)
  | .digit,v => match v .x with
    | some (.bit false) => (.first,cmd .pop (.push (.bit true)))
    | _ => (.node,cmd .pop (.push (.bit false)))
  | .first,_ => (.second,cmd .pop .stay)
  | .second,_ => (.node,cmd .pop .stay)
  | .finish,_ => (.rewind,cmd .pop .stay)
  | .rewind,v => match v .arg with
    | some c => (.rewind,cmd (.push c) .pop)
    | none => (.done,fun _ => .stay)
  | .done,_ => (.done,fun _ => .stay)

theorem stopped : Stopped rule .done := fun _ => rfl

theorem rewind (a b : List Cell) :
    Runs rule .rewind (setup a b [] []) .done (setup (b.reverse++a) [] [] []) (b.length+1) := by
  induction b generalizing a with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons x b ih =>
    have h : Runs rule .rewind (setup a (x::b) [] []) .rewind
        (setup (x::a) b [] []) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih _)).mono (by omega)

def payload (xs : List Bool) : List Cell := tape (.bits xs) ++ [.bit true]

theorem spine (xs : List Bool) (b : List Cell) :
    Runs rule .node (setup (payload xs) b [] []) .rewind
      (setup [] ((bits xs).reverse++b) [] []) (4*xs.length+2) := by
  induction xs generalizing b with
  | nil =>
    have s : Runs rule .node (setup (payload []) b [] []) .finish
        (setup [.bit true] b [] []) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
    exact s.trans (Runs.one rfl (fun i => by cases i <;> rfl))
  | cons x xs ih =>
    let tail := payload xs
    have step : Runs rule .node (setup (payload (x::xs)) b [] []) .node
        (setup tail (.bit x::b) [] []) 4 := by
      cases x with
      | false =>
        have a : Runs rule .node (setup (payload (false::xs)) b [] []) .digit
            (setup (.bit true::tail) b [] []) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
        exact (a.trans (Runs.one rfl (fun i => by cases i <;> rfl))).mono (by decide)
      | true =>
        have a : Runs rule .node (setup (payload (true::xs)) b [] []) .digit
            (setup (.bit false::.bit true::.bit true::tail) b [] []) 1 :=
          Runs.one rfl (fun i => by cases i <;> rfl)
        have c : Runs rule .digit (setup (.bit false::.bit true::.bit true::tail) b [] []) .first
            (setup (.bit true::.bit true::tail) (.bit true::b) [] []) 1 :=
          Runs.one rfl (fun i => by cases i <;> rfl)
        have d : Runs rule .first (setup (.bit true::.bit true::tail) (.bit true::b) [] []) .second
            (setup (.bit true::tail) (.bit true::b) [] []) 1 :=
          Runs.one rfl (fun i => by cases i <;> rfl)
        exact ((a.trans c).trans d).trans (Runs.one rfl (fun i => by cases i <;> rfl))
    have r := step.trans (ih _)
    simp [bits] at r ⊢
    exact r.mono (by omega)

theorem present (xs : List Bool) :
    Runs rule .start (setup (tape (.pair (.bits xs) .nil)) [] [] []) .done
      (setup (bits xs) [] [] []) (5*xs.length+4) := by
  have h : Runs rule .start (setup (tape (.pair (.bits xs) .nil)) [] [] []) .node
      (setup (payload xs) [] [] []) 1 := by
    simp only [payload,tape,TreeIO.word,bits,List.map_cons,List.map_append]
    exact Runs.one rfl (fun i => by cases i <;> rfl)
  have r := (h.trans (spine xs [])).trans (rewind _ _)
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,bits,List.length_map] at r
  exact r.mono (by omega)

theorem runs {N : ℕ} (d : Option (Divisor N)) :
    Runs rule .start (TreeIO.state (reportedTree d) false) .done
      (setup (bin (out d)) [] [] []) (5*N.size+10) := by
  cases d with
  | none =>
    have h : Runs rule .start (TreeIO.state (reportedTree (n:=N) none) false) .done
        (setup (bin 0) [] [] []) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
    exact h.mono (by omega)
  | some d =>
    have h := present (BitXHeap.encode d.val.size d.val)
    rw [BitXHeap.encode_length] at h
    have := Nat.size_le_size d.property.2.1.le
    exact h.mono (by omega)

end Decoder

def decode : Block Port := (Sweep.identity Port).call Decoder.rule .start .done Decoder.stopped

theorem decode_exec {N : ℕ} (d : Option (Divisor N)) :
    decode.Exec (TreeIO.state (reportedTree d) false)
      (setup (bin (out d)) [] [] []) (5*N.size+10) :=
  (Sweep.identity Port).invoke Decoder.stopped (Decoder.runs d)
    (fun _ => rfl) (fun _ => rfl) (by intro i e; cases e)

theorem nonzero {N : ℕ} {d : Option (Divisor N)} : out d ≠ 0 ↔ d.isSome := by
  cases d with
  | none => simp [out]
  | some d =>
    have := d.property.1
    simp [out]
    omega

end BitTape.SmallDivisor
#print axioms BitTape.SmallDivisor.decode_exec
