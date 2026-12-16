module

public import BitTapeOrderAddMath
public import BitTapeOrderControl

@[expose] public section

/-! Canonicalize a low-first magnitude under a supplied sign cell.
The raw magnitude is consumed and the sign cell remains available. -/
namespace BitTape.Order.Normalize
open BitXHeap (value)
open BitTape.Order.Add (Port term bank ofMag sign_mag abs_mag)

inductive PC where
  | reverse
  | work (neg : Bool) (q : Rect.PC)
  | sign (neg : Bool)
  | done
  deriving Fintype, DecidableEq

def transition (neg : Bool) : Rect.PC → Option PC
  | .done => some (.sign neg)
  | _ => none

def rule : Rule Rect.Stack Cell PC
  | .reverse,v =>
    match v .left with
    | some c => (.reverse,fun | .left => .pop | .outBack => .push c | _ => .stay)
    | none =>
      (.work (v .right = some (.bit true)) (.emit true),fun _ => .stay)
  | .work neg q,v => Validate.phase (Rect.rule true) (.work neg) (transition neg) q v
  | .sign neg,v =>
    (.done,fun | .acc => .push (.bit (if (v .acc).isSome then neg else false)) | _ => .stay)
  | .done,_ => (.done,fun _ => .stay)

theorem stopped : Stopped rule .done := fun _ => rfl

private theorem reversed (xs rev : List Cell) (neg : Bool) :
    Runs rule .reverse (Rect.store xs [.bit neg] [] [] [] [] rev)
      (.work neg (.emit true)) (Rect.store [] [.bit neg] [] [] [] [] (xs.reverse++rev)) (xs.length+1) := by
  induction xs generalizing rev with
  | nil => cases neg <;> exact Runs.one rfl (fun _ => rfl)
  | cons c xs ih =>
    have one : Runs rule .reverse (Rect.store (c :: xs) [.bit neg] [] [] [] [] rev)
        .reverse (Rect.store xs [.bit neg] [] [] [] [] (c :: rev)) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans (ih (c :: rev))

def price (n : ℕ) : ℕ := 2*n+4

theorem runs (xs : List Bool) (neg : Bool) :
    Runs rule .reverse (Rect.setup (bits xs) [.bit neg] []) .done
      (Rect.setup [] [.bit neg] (term (ofMag neg (value xs)))) (price xs.length) := by
  let out := (bits (Rect.stripHigh xs.reverse)).reverse
  have a := reversed (bits xs) [] neg
  have ar : bits xs.reverse=(bits xs).reverse := by simp [bits]
  have b := Rect.emit true true [] [.bit neg] [] xs.reverse
  rw [ar] at b
  simp only [ite_true,List.append_nil,List.length_reverse] at b
  have mounted q v : rule (.work neg q) v = Validate.phase (Rect.rule true) (.work neg) (transition neg) q v := rfl
  have stops q next : transition neg q=some next → Stopped (Rect.rule true) q := by
    cases q <;> intro h <;> first | exact Rect.stopped true | cases h
  have bb := Validate.lift_run mounted stops b
  have cc := Validate.jump mounted (q:=.done) rfl (Rect.setup [] [.bit neg] out)
  have d : Runs rule (.sign neg) (Rect.setup [] [.bit neg] out) .done
      (Rect.setup [] [.bit neg] (.bit (if out.head?.isSome then neg else false) :: out)) 1 :=
    Runs.one rfl (fun i => by cases i <;> rfl)
  have w : out=Rect.nat (value xs) := by
    have e : out=bits (Rect.trim xs) := by simp [out,Rect.trim,bits]
    rw [e,Rect.trim_eq]; rfl
  have stat : (if out.head?.isSome then neg else false) = Rect.Signed.sign (ofMag neg (value xs)) := by
    rw [sign_mag,w]
    by_cases z : value xs=0
    · rw [z]
      rfl
    · cases e : Rect.nat (value xs) with
      | nil =>
        have h := congrArg List.length e
        simp [Rect.nat] at h
        have p := Nat.size_pos.mpr (Nat.pos_of_ne_zero z)
        omega
      | cons c r => simp [z]
  rw [stat,w] at d
  simp only [List.append_nil,Rect.bits_length] at a
  have part := ((a.trans bb).trans cc)
  rw [w] at part
  have result := part.trans d
  simpa [term,Rect.Signed.tape,Rect.setup,abs_mag] using result.mono (show xs.length+1+(xs.length+1)+1+1≤price xs.length by unfold price; omega)

def link : Link Rect.Stack Port where
  toSlot
    | .left => some .x
    | .right => some .y
    | .acc => some .out
    | _ => none
  fromSlot
    | .x => some .left
    | .y => some .right
    | .out => some .acc
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def block : Block Port := link.call rule .reverse .done stopped

theorem exec (xs : List Bool) (neg : Bool) :
    block.Exec (bank (bits xs) [.bit neg] []) (bank [] [.bit neg] (term (ofMag neg (value xs)))) (price xs.length) := by
  apply link.invoke stopped (runs xs neg)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i h; cases i <;> cases h

theorem exec_nat {n x : ℕ} (fit : x<2^n) (neg : Bool) :
    block.Exec (bank (bits (BitXHeap.encode n x)) [.bit neg] [])
      (bank [] [.bit neg] (term (ofMag neg x))) (price n) := by
  simpa only [BitXHeap.encode_length,BitXHeap.value_encode fit] using exec (BitXHeap.encode n x) neg

end BitTape.Order.Normalize
