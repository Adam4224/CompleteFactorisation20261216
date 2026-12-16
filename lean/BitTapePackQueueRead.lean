module

public import BitTapePackQueueData
public import BitTapeDFSLoop
public import BitTapeSweep

@[expose] public section

/-! Prepare the field callback on the next label and a copy of the
short packet. The accepted pivots accumulate in reverse on the result
register, which is reclaimed at the end of any successful queue. -/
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


inductive Reg where | src | ctx | digits | rev | flag | arg | tmp
  deriving DecidableEq
instance : Fintype Reg := ⟨{.src,.ctx,.digits,.rev,.flag,.arg,.tmp},by intro i;cases i <;> simp⟩

def mem {A : Type} (l c d y o a t : A) : Reg → A
  | .src => l
  | .ctx => c
  | .digits => d
  | .rev => y
  | .flag => o
  | .arg => a
  | .tmp => t

def place (ctx : T) (l y : L) := mem l (tape ctx) [] y [] [] []
def invoke (ctx : T) (l y : L) (x : T) (b : Bool) :=
  mem l (tape ctx) [] y (bin b.toNat) (tape x) []

namespace Read
inductive PC where | take | back | copy | restore | done
  deriving DecidableEq
instance : Fintype PC := ⟨{.take,.back,.copy,.restore,.done},by intro i;cases i <;> simp⟩

def rule : Rule Reg Cell PC
  | .take,v => match v .src with
    | some (.bit b) => (.take,mem .pop .stay .stay .stay .stay .stay (.push (.bit b)))
    | _ => (.back,mem .pop .stay .stay .stay .stay .stay .stay)
  | .back,v => match v .tmp with
    | some z => (.back,mem .stay .stay .stay .stay .stay (.push z) .pop)
    | none => (.copy,fun _=>.stay)
  | .copy,v => match v .ctx with
    | some z => (.copy,mem .stay .pop .stay .stay .stay .stay (.push z))
    | none => (.restore,fun _=>.stay)
  | .restore,v => match v .tmp with
    | some z => (.restore,mem .stay (.push z) .stay .stay .stay (.push z) .pop)
    | none => (.done,mem .stay .stay .stay .stay (.push (.bit true)) (.push (.bit false)) .stay)
  | .done,_ => (.done,fun _=>.stay)
def block := (Sweep.identity Reg).call rule .take .done (fun _=>rfl)

theorem take (w : List Bool) (l c y t : L) :
    Runs rule .take (mem (bits w++(.last::l)) c [] y [] [] t) .back
      (mem l c [] y [] [] ((bits w).reverse++t)) (w.length+1) := by
  induction w generalizing t with
  | nil => exact Runs.one rfl (by intro i;cases i <;> rfl)
  | cons b w ih =>
    have a : Runs rule .take (mem (bits (b::w)++(.last::l)) c [] y [] [] t) .take
        (mem (bits w++(.last::l)) c [] y [] [] (.bit b::t)) 1 :=
      Runs.one rfl (by intro i;cases i <;> rfl)
    simp only [bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons]
    exact (a.trans (ih (.bit b::t))).mono (by omega)

theorem back (l c y a t : L) :
    Runs rule .back (mem l c [] y [] a t) .copy (mem l c [] y [] (t.reverse++a) []) (t.length+1) := by
  induction t generalizing a with
  | nil => exact Runs.one rfl (by intro i;cases i <;> rfl)
  | cons z t ih =>
    have b : Runs rule .back (mem l c [] y [] a (z::t)) .back (mem l c [] y [] (z::a) t) 1 :=
      Runs.one rfl (by intro i;cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (b.trans (ih (z::a))).mono (by omega)

theorem copy (l c y a t : L) :
    Runs rule .copy (mem l c [] y [] a t) .restore (mem l [] [] y [] a (c.reverse++t)) (c.length+1) := by
  induction c generalizing t with
  | nil => exact Runs.one rfl (by intro i;cases i <;> rfl)
  | cons z c ih =>
    have b : Runs rule .copy (mem l (z::c) [] y [] a t) .copy (mem l c [] y [] a (z::t)) 1 :=
      Runs.one rfl (by intro i;cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (b.trans (ih (z::t))).mono (by omega)

theorem restore (l c y a t : L) :
    Runs rule .restore (mem l c [] y [] a t) .done
      (mem l (t.reverse++c) [] y [.bit true] (.bit false::(t.reverse++a)) []) (t.length+1) := by
  induction t generalizing a c with
  | nil => exact Runs.one rfl (by intro i;cases i <;> rfl)
  | cons z t ih =>
    have b : Runs rule .restore (mem l c [] y [] a (z::t))
        .restore (mem l (z::c) [] y [] (z::a) t) 1 :=
      Runs.one rfl (by intro i;cases i <;> rfl)
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (b.trans (ih (z::c) (z::a))).mono (by omega)

theorem exec (ctx x : T) (l y : L) :
    block.Exec (place ctx (segment x++l) y) (invoke ctx l y (.pair ctx x) true)
      (2*width x+2*width ctx+4) := by
  have a := take (TreeIO.word x) l (tape ctx) y []
  have b := back l (tape ctx) y [] (tape x).reverse
  have c := copy l (tape ctx) y (tape x) []
  have d := restore l [] y (tape x) (tape ctx).reverse
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,TreeIO.tape_len] at a b c d
  have e : segment x++l = bits (TreeIO.word x)++(.last::l) := by simp [segment,tape]
  rw [e]
  apply (Sweep.identity Reg).invoke (fun _=>rfl)
    ((((a.trans b).trans c).trans d).mono (by unfold width;omega))
  · intro i;rfl
  · intro i;cases i <;> first | rfl | simp [mem,invoke,Sweep.identity,Link.get,tape,TreeIO.word,bits]
  · intro j hj;cases hj

end Read
end BitTape.Packing.Queue
#print axioms BitTape.Packing.Queue.Read.exec
