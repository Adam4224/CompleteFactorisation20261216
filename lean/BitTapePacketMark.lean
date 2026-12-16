module

public import BitTapeDrawBlock

@[expose] public section

/-! The initial mark uses its own unary template. The return sweep
restores the template with one mark per bit. -/
namespace BitTape.Packet.Mark
inductive Stack where
  | len | out | tmp
  deriving DecidableEq
inductive PC where
  | draw | emit | done
  deriving DecidableEq
instance : Fintype Stack := ⟨{.len,.out,.tmp},by intro i;cases i <;> simp⟩
instance : Fintype PC := ⟨{.draw,.emit,.done},by intro i;cases i <;> simp⟩

def st (j : ℕ) (o t : List Cell) : Store Stack Cell
  | .len => List.replicate j .mark
  | .out => o
  | .tmp => t

def rule : Draw.Rule Stack Cell PC
  | .draw,h =>
    match h .len with
    | none => Draw.idle .emit
    | some _ => (true, fun b => (.draw,fun
      | .len => .pop
      | .tmp => .push (.bit b)
      | _ => .stay))
  | .emit,h =>
    match h .tmp with
    | none => Draw.idle .done
    | some z => Draw.pureStep .emit fun
      | .tmp => .pop
      | .len => .push .mark
      | .out => .push z
  | .done,_ => Draw.idle .done

theorem stopped : Draw.Stopped rule .done := fun _ => rfl
abbrev Run := Draw.Runs rule

theorem draw (bs : List Bool) (t : List Cell) :
    Run .draw (st bs.length [] t) .emit (st 0 [] ((bits bs).reverse++t)) bs (bs.length+1) := by
  induction bs generalizing t with
  | nil => exact .one false rfl rfl (by intro i;cases i <;> rfl)
  | cons b bs ih =>
    have h : Run .draw (st (bs.length+1) [] t) .draw (st bs.length [] (.bit b::t)) [b] 1 :=
      .one b rfl rfl (by intro i;cases i <;> rfl)
    simpa [bits,Nat.add_comm 1] using h.trans (ih (.bit b::t))

theorem emit (j : ℕ) (t o : List Cell) :
    Run .emit (st j o t) .done (st (j+t.length) (t.reverse++o) []) [] (t.length+1) := by
  induction t generalizing j o with
  | nil => exact .one false rfl rfl (by intro i;cases i <;> rfl)
  | cons z t ih =>
    have h : Run .emit (st j o (z::t)) .emit (st (j+1) (z::o) t) [] 1 :=
      .one false rfl rfl (by intro i;cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show j+(t.length+1)=j+1+t.length by omega]
    exact (h.trans (ih (j+1) (z::o))).mono (by omega)

theorem run (bs : List Bool) :
    Run .draw (st bs.length [] []) .done (st bs.length (bits bs) []) bs (2*bs.length+2) := by
  have a := draw bs []
  rw [List.append_nil] at a
  have b := emit 0 (bits bs).reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,Nat.zero_add,
    show (bits bs).length=bs.length by simp [bits]] at b
  have h := a.trans b
  rw [List.append_nil] at h
  exact h.mono (by omega)

end BitTape.Packet.Mark
#print axioms BitTape.Packet.Mark.run
