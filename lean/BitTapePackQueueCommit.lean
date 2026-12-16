module

public import BitTapePackQueueRead

@[expose] public section

/-! Decode the three tagged outcomes. Rejections discard pending
requests, and only a row outcome may append to the pivot stream.
Digits of a divisor are compressed into the canonical binary result. -/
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
inductive PC where | head | tag | reject | skip | check | accept | more | finalTag | first | bit | second | third | wipe | erase | done
  deriving DecidableEq
instance : Fintype PC := ⟨{.head,.tag,.reject,.skip,.check,.accept,.more,.finalTag,.first,.bit,.second,.third,.wipe,.erase,.done},by intro i;cases i <;> simp⟩

def rule : Rule Reg Cell PC
  | .head,_ => (.tag,mem .stay .stay .stay .stay .stay .pop .stay)
  | .tag,v => match v .arg with
    | some (.bit true) => (.reject,mem .stay .stay .stay .stay (.push (.bit false)) .pop .stay)
    | _ => (.skip,mem .stay .stay .stay .stay .stay .pop .stay)
  | .reject,_ => (.wipe,mem .stay .stay .stay .stay .stay .pop .stay)
  | .skip,_ => (.check,mem .stay .stay .stay .stay .stay .pop .stay)
  | .check,v => match v .arg with
    | some (.bit true) => (.accept,mem .stay .stay .stay .stay .stay .pop .stay)
    | _ => (.more,mem .stay .stay .stay .stay (.push .last) .pop .stay)
  | .accept,v => match v .arg with
    | none => (.done,mem .stay .stay .stay (.push .last) .stay .stay .stay)
    | some z => (.accept,mem .stay .stay .stay (.push z) .stay .pop .stay)
  | .more,_ => (.finalTag,mem .stay .stay .stay .stay .stay .pop .stay)
  | .finalTag,_ => (.first,mem .stay .stay .stay .stay .stay .pop .stay)
  | .first,v => match v .arg with
    | some (.bit true) => (.wipe,mem .stay .stay .stay .stay .stay .pop .stay)
    | _ => (.bit,mem .stay .stay .stay .stay .stay .pop .stay)
  | .bit,v => match v .arg with
    | some (.bit true) => (.first,mem .stay .stay (.push (.bit false)) .stay .stay .pop .stay)
    | _ => (.second,mem .stay .stay (.push (.bit true)) .stay .stay .pop .stay)
  | .second,_ => (.third,mem .stay .stay .stay .stay .stay .pop .stay)
  | .third,_ => (.first,mem .stay .stay .stay .stay .stay .pop .stay)
  | .wipe,v => match v .src with
    | some _ => (.wipe,mem .pop .stay .stay .stay .stay .stay .stay)
    | none => (.erase,fun _=>.stay)
  | .erase,v => match v .rev with
    | some _ => (.erase,mem .stay .stay .stay .pop .stay .stay .stay)
    | none => (.done,fun _=>.stay)
  | .done,_ => (.done,fun _=>.stay)

def block := (Sweep.identity Reg).call rule .head .done (fun _=>rfl)

theorem accept (l c y a : L) :
    Runs rule .accept (mem l c [] y [] a []) .done
      (mem l c [] (.last::(a.reverse++y)) [] [] []) (a.length+1) := by
  induction a generalizing y with
  | nil => exact Runs.one rfl (by intro i;cases i <;> rfl)
  | cons z a ih =>
    have h : Runs rule .accept (mem l c [] y [] (z::a) []) .accept
        (mem l c [] (z::y) [] a []) 1 := Runs.one rfl (by intro j;cases j <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih (z::y))).mono (by omega)

theorem erase (c d y o : L) :
    Runs rule .erase (mem [] c d y o [] []) .done
      (mem [] c d [] o [] []) (y.length+1) := by
  induction y with
  | nil => exact Runs.one rfl (by intro i;cases i <;> rfl)
  | cons z y ih =>
    have h : Runs rule .erase (mem [] c d (z::y) o [] []) .erase
        (mem [] c d y o [] []) 1 := Runs.one rfl (by intro j;cases j <;> rfl)
    exact (h.trans ih).mono (by rw [List.length_cons]; omega)

theorem wipe (l c d y o : L) :
    Runs rule .wipe (mem l c d y o [] []) .done
      (mem [] c d [] o [] []) (l.length+y.length+2) := by
  induction l with
  | nil =>
    have a : Runs rule .wipe (mem [] c d y o [] []) .erase (mem [] c d y o [] []) 1 :=
      Runs.one rfl (by intro j;cases j <;> rfl)
    exact (a.trans (erase _ _ _ _)).mono (by rw [List.length_nil];omega)
  | cons z l ih =>
    have h : Runs rule .wipe (mem (z::l) c d y o [] []) .wipe
        (mem l c d y o [] []) 1 := Runs.one rfl (by intro j;cases j <;> rfl)
    exact (h.trans ih).mono (by rw [List.length_cons]; omega)

theorem digit (l c d y t : L) (b : Bool) :
    Runs rule .first (mem l c d y [.last] (.bit false::(tape (.bit b)++t)) []) .first
      (mem l c (.bit b::d) y [.last] t []) 4 := by
  cases b with
  | false =>
    have a0 : Runs rule .first (mem l c d y [.last] (.bit false::.bit true::t) []) .bit
        (mem l c d y [.last] (.bit true::t) []) 1 := Runs.one rfl (by intro j;cases j <;> rfl)
    have a1 : Runs rule .bit (mem l c d y [.last] (.bit true::t) []) .first
        (mem l c (.bit false::d) y [.last] t []) 1 := Runs.one rfl (by intro j;cases j <;> rfl)
    exact (a0.trans a1).mono (by decide)
  | true =>
    have a0 : Runs rule .first (mem l c d y [.last] (.bit false::.bit false::.bit true::.bit true::t) []) .bit
        (mem l c d y [.last] (.bit false::.bit true::.bit true::t) []) 1 := Runs.one rfl (by intro j;cases j <;> rfl)
    have a1 : Runs rule .bit (mem l c d y [.last] (.bit false::.bit true::.bit true::t) []) .second
        (mem l c (.bit true::d) y [.last] (.bit true::.bit true::t) []) 1 := Runs.one rfl (by intro j;cases j <;> rfl)
    have a2 : Runs rule .second (mem l c (.bit true::d) y [.last] (.bit true::.bit true::t) []) .third
        (mem l c (.bit true::d) y [.last] (.bit true::t) []) 1 := Runs.one rfl (by intro j;cases j <;> rfl)
    have a3 : Runs rule .third (mem l c (.bit true::d) y [.last] (.bit true::t) []) .first
        (mem l c (.bit true::d) y [.last] t []) 1 := Runs.one rfl (by intro j;cases j <;> rfl)
    exact (((a0.trans a1).trans a2).trans a3)

theorem digits (l c d y : L) (xs : List Bool) :
    Runs rule .first (mem l c d y [.last] (tape (.bits xs)) []) .wipe
      (mem l c ((bits xs).reverse++d) y [.last] [] []) (4*xs.length+1) := by
  induction xs generalizing d with
  | nil => exact Runs.one rfl (by intro j;cases j <;> rfl)
  | cons b xs ih =>
    have a := digit l c d y (tape (.bits xs)) b
    rw [show bits (b::xs)=.bit b::bits xs from rfl,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.length_cons]
    rw [show tape (.bits (b::xs))=.bit false::(tape (.bit b)++tape (.bits xs)) by
      change tape (.pair (.bit b) (.bits xs))=_
      simp [tape,TreeIO.word,bits]]
    exact (a.trans (ih (.bit b::d))).mono (by omega)

end Commit
end BitTape.Packing.Queue
#print axioms BitTape.Packing.Queue.Commit.digits
