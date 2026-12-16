module

public import BitTapePackPorts
public import BitTapeSweep

@[expose] public section

/-! A row transducer calls the ordinary tree evaluator on a fresh
record and a persistent short state. This prefix block places the
pair at its input, retaining the untouched chronological suffix. -/
namespace BitTape.Packing.Walk
open BitXCode (T num)
open BitTape.TreeIO (width tape)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 60000

inductive Port where
  | src | ctx | out | tmp | flag
  deriving DecidableEq
instance : Fintype Port := ⟨{.src,.ctx,.out,.tmp,.flag}, by intro i;cases i <;> simp⟩

def bank {A : Type} (s c y t b : A) : Port → A
  | .src => s
  | .ctx => c
  | .out => y
  | .tmp => t
  | .flag => b

def place (s : L) (x : T) (y : L) := bank s (tape x) y [] []

inductive PC where
  | read | rewind | done
  deriving DecidableEq
instance : Fintype PC := ⟨{.read,.rewind,.done},by intro i;cases i <;> simp⟩

def prepare : Rule Port Cell PC
  | .done,_ => (.done,fun _ => .stay)
  | .read,v =>
    match v .src with
    | some (.bit b) => (.read,bank .pop .stay .stay (.push (.bit b)) .stay)
    | _ => (.rewind,bank .pop .stay .stay .stay .stay)
  | .rewind,v =>
    match v .tmp with
    | some b => (.rewind,bank .stay (.push b) .stay .pop .stay)
    | none => (.done,bank .stay (.push (.bit false)) .stay .stay (.push (.bit true)))

theorem stopped : Stopped prepare .done := fun _ => rfl

theorem read (w : List Bool) (s u y t : L) :
    Runs prepare .read (bank (bits w++(.last::s)) u y t []) .rewind
      (bank s u y ((bits w).reverse++t) []) (w.length+1) := by
  induction w generalizing t with
  | nil => exact Runs.one rfl (by intro i;cases i <;> rfl)
  | cons b w ih =>
    have a : Runs prepare .read (bank (bits (b::w)++(.last::s)) u y t []) .read
        (bank (bits w++(.last::s)) u y (.bit b::t) []) 1 :=
      Runs.one rfl (by intro i;cases i <;> rfl)
    simp only [bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons]
    exact (a.trans (ih (.bit b::t))).mono (by omega)

theorem rewind (w s u y : L) :
    Runs prepare .rewind (bank s u y w []) .done
      (bank s (.bit false::(w.reverse++u)) y [] [.bit true]) (w.length+1) := by
  induction w generalizing u with
  | nil => exact Runs.one rfl (by intro i;cases i <;> rfl)
  | cons b w ih =>
    have a : Runs prepare .rewind (bank s u y (b::w) []) .rewind
        (bank s (b::u) y w []) 1 :=
      Runs.one rfl (by intro i;cases i <;> rfl)
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (a.trans (ih (b::u))).mono (by omega)

def beginBlock := (Sweep.identity Port).call prepare .read .done stopped

theorem begin_run (x h : T) (s y : L) :
    beginBlock.Exec (place (segment x++s) h y)
      (bank s (tape (.pair x h)) y [] [.bit true]) (2*width x+2) := by
  have a := read (TreeIO.word x) s (tape h) y []
  have b := rewind (tape x).reverse s (tape h) y
  rw [List.append_nil] at a
  rw [List.reverse_reverse,List.length_reverse,TreeIO.tape_len] at b
  have v : segment x++s = bits (TreeIO.word x)++(.last::s) := by simp [segment,tape]
  rw [v]
  apply (Sweep.identity Port).invoke stopped ((a.trans b).mono (by unfold width;omega))
  · intro i;rfl
  · intro i;cases i <;> first | rfl | simp [bank,Sweep.identity,Link.get,tape,TreeIO.word,bits]
  · intro j hj;cases hj

end BitTape.Packing.Walk
#print axioms BitTape.Packing.Walk.begin_run
