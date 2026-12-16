module

public import BitTapeScaleRunCore

@[expose] public section

/-! Accumulate a stream of equal-length binary payloads by XOR,
discarding each header. A retained zero template covers empty inputs.
The result is pushed in forward bit order above the old observations. -/
namespace BitTape.Dot
set_option autoImplicit false
set_option maxRecDepth 4096
abbrev Cells := List Cell

namespace Sum

inductive Stack where
  | src | acc | rev | seed | dest
  deriving DecidableEq, Repr

instance : Fintype Stack :=
  ⟨{.src,.acc,.rev,.seed,.dest},by intro i; cases i <;> simp⟩

def bank {α : Type} (x a r z d : α) : Stack → α
  | .src => x
  | .acc => a
  | .rev => r
  | .seed => z
  | .dest => d

def setup (x z d : Cells) : Store Stack Cell := bank x [] [] z d

inductive PC where
  | init | load | read | header | add | restore | close | emit | done
  deriving DecidableEq, Repr

instance : Fintype PC :=
  ⟨{.init,.load,.read,.header,.add,.restore,.close,.emit,.done},
    by intro i; cases i <;> simp⟩

def idle : Stack → Cmd Cell := fun _=>.stay
def skip : Stack → Cmd Cell := bank .pop .stay .stay .stay .stay

def rule : Rule Stack Cell PC
  | .init,h =>
    match h .seed with
    | some c => (.init,bank .stay .stay (.push c) .pop .stay)
    | none => (.load,idle)
  | .load,h =>
    match h .rev with
    | some c => (.load,bank .stay (.push c) .pop (.push c) .stay)
    | none => (.read,idle)
  | .read,h =>
    match h .src with
    | none => (.close,idle)
    | some _ => (.header,skip)
  | .header,h =>
    match h .src with
    | some .sep => (.add,skip)
    | _ => (.header,skip)
  | .add,h =>
    match h .src,h .acc with
    | some (.bit p),some (.bit q) => (.add,bank .pop .pop (.push (.bit (p ^^ q))) .stay .stay)
    | some .last,some .last => (.restore,skip)
    | _,_ => (.done,idle)
  | .restore,h =>
    match h .rev with
    | some c => (.restore,bank .stay (.push c) .pop .stay .stay)
    | none => (.read,idle)
  | .close,h =>
    match h .acc with
    | some c => (.close,bank .stay .pop (.push c) .stay .stay)
    | none => (.emit,idle)
  | .emit,h =>
    match h .rev with
    | some c => (.emit,bank .stay .stay .pop .stay (.push c))
    | none => (.done,idle)
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule .done := fun _=>rfl

end Sum
end BitTape.Dot
