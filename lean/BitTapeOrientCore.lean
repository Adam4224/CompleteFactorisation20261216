module

public import BitTapeRecord

@[expose] public section

/-! Four stacks. The future destination tape temporarily holds a
single key in low-bit order. A final rewind transfers the complete
swapped stream there after the last key is drained. -/
namespace BitTape.Orient
set_option autoImplicit false
set_option maxRecDepth 4096


inductive Stack where
  | src | dest | back | scratch
  deriving DecidableEq, Repr

instance : Fintype Stack :=
  ⟨{.src,.dest,.back,.scratch},by intro i; cases i <;> simp⟩

def bank (s d a b : List Cell) : Store Stack Cell
  | .src => s
  | .dest => d
  | .back => a
  | .scratch => b

def setup (s d : List Cell) := bank s d [] []

def write (s d a b : Cmd Cell) : Stack → Cmd Cell
  | .src => s
  | .dest => d
  | .back => a
  | .scratch => b

namespace Swap

inductive PC where
  | start | key | payload | emitSep | flush | rewindSrc | rewindDest | done
  deriving DecidableEq, Repr

instance : Fintype PC :=
  ⟨{.start,.key,.payload,.emitSep,.flush,.rewindSrc,.rewindDest,.done},
    by intro i; cases i <;> simp⟩

def idle : Stack → Cmd Cell := fun _ => .stay

def rule : Rule Stack Cell PC
  | .start, h =>
    match h .src with
    | some .mark => (.key,write .pop .stay (.push .mark) .stay)
    | _ => (.rewindSrc,idle)
  | .key, h =>
    match h .src with
    | some (.bit d) => (.key,write .pop (.push (.bit d)) (.push (.bit d)) .stay)
    | some .sep => (.payload,write .pop .stay (.push .sep) .stay)
    | _ => (.done,idle)
  | .payload, h =>
    match h .src with
    | some (.bit d) => (.payload,write .pop .stay (.push (.bit d)) (.push (.bit d)))
    | some .last => (.emitSep,write .pop .stay (.push .last) (.push .mark))
    | _ => (.done,idle)
  | .emitSep, _ => (.flush,write .stay .stay .stay (.push .sep))
  | .flush, h =>
    match h .dest with
    | some u => (.flush,write .stay .pop .stay (.push u))
    | none => (.start,write .stay .stay .stay (.push .last))
  | .rewindSrc, h =>
    match h .back with
    | some u => (.rewindSrc,write (.push u) .stay .pop .stay)
    | none => (.rewindDest,idle)
  | .rewindDest, h =>
    match h .scratch with
    | some u => (.rewindDest,write .stay (.push u) .stay .pop)
    | none => (.done,idle)
  | .done, _ => (.done,idle)

theorem stopped : Stopped rule .done := fun _ => rfl

end Swap
end BitTape.Orient
