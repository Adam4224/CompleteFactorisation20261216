module

public import BitTapeDrawBlock
public import BitTapeRecord

@[expose] public section

/-! Toss three fair bits per cell and restore the scanned word.
The marker is present exactly for the all-zero packet. -/
namespace BitTape.Thin
abbrev L := List Cell
inductive PC where
  | start (ok : Bool) | mid (ok : Bool) | last (ok : Bool) | restore | done
  deriving DecidableEq, Fintype

inductive Stack where
  | word | hold | flag
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.word,.hold,.flag},by intro i; cases i <;> simp⟩

def bank {α : Type} (x y a : α) : Stack → α
  | .word => x
  | .hold => y
  | .flag => a

def mark (ok : Bool) : L := if ok then [.mark] else []
def idle : Stack → Cmd Cell := fun _ => .stay
def rule : Draw.Rule Stack Cell PC
  | .start ok,v =>
    match v .word with
    | some _ => (true,fun b => (.mid (ok && !b),idle))
    | none => Draw.pureStep .restore (bank .stay .stay (if ok then .push .mark else .stay))
  | .mid ok,_ => (true,fun b => (.last (ok && !b),idle))
  | .last ok,v =>
    match v .word with
    | some c => (true,fun b => (.start (ok && !b),bank .pop (.push c) .stay))
    | none => Draw.idle .done
  | .restore,v =>
    match v .hold with
    | none => Draw.idle .done
    | some c => Draw.pureStep .restore (bank (.push c) .pop .stay)
  | .done,_ => Draw.idle .done

theorem stopped : Draw.Stopped rule .done := fun _ => rfl

abbrev Run := Draw.Runs rule

theorem restore (x y f : L) :
    Run .restore (bank x y f) .done (bank (y.reverse++x) [] f) [] (y.length+1) := by
  induction y generalizing x with
  | nil => exact .single false rfl
  | cons b y ih =>
    have h : Run .restore (bank x (b::y) f) .restore (bank (b::x) y f) [] 1 :=
      .one false rfl rfl (by intro i;cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih _)).mono (by omega)

def wins (w : List Bool) := w.all (!·)

theorem scan (ok : Bool) (x y : L) (w : List Bool) (size : w.length=3*x.length) :
    Run (.start ok) (bank x y []) .restore
      (bank [] (x.reverse++y) (mark (ok && wins w))) w (3*x.length+1) := by
  induction x generalizing ok y w with
  | nil =>
    simp at size
    subst w
    cases ok <;> exact .one false rfl rfl (by intro i;cases i <;> rfl)
  | cons c x ih =>
    rw [List.length_cons] at size
    rcases w with _|⟨a,_|⟨b,_|⟨d,w⟩⟩⟩ <;> simp only [List.length_nil,List.length_cons] at size
    all_goals try omega
    have p : Run (.start ok) (bank (c::x) y []) (.mid (ok && !a)) (bank (c::x) y []) [a] 1 :=
      .one a rfl rfl (by intro i;cases i <;> rfl)
    have q : Run (.mid (ok && !a)) (bank (c::x) y []) (.last (ok && !a && !b))
        (bank (c::x) y []) [b] 1 := .one b rfl rfl (by intro i;cases i <;> rfl)
    have r : Run (.last (ok && !a && !b)) (bank (c::x) y []) (.start (ok && !a && !b && !d))
        (bank x (c::y) []) [d] 1 := .one d rfl rfl (by intro i;cases i <;> rfl)
    have e := ((p.trans q).trans r).trans (ih _ _ w (by omega))
    simp only [List.reverse_cons,List.append_assoc,List.length_cons,
      wins,List.all_cons,Bool.and_assoc,List.cons_append,List.nil_append] at e ⊢
    exact e.mono (by omega)

def port : Link Stack Bool where
  toSlot
    | .word => some false
    | .flag => some true
    | _ => none
  fromSlot b := if b then some .flag else some .word
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def block := port.drawCall rule (.start true) .done stopped
def setup (x f : L) : Store Bool Cell := fun b => if b then f else x

theorem exec (x : L) (w : List Bool) (size : w.length=3*x.length) :
    block.Exec (setup x []) (setup x (mark (wins w))) w (4*x.length+2) := by
  have a := scan true x [] w size
  simp only [Bool.true_and,List.append_nil] at a
  have b := a.trans (restore [] x.reverse _)
  rw [List.reverse_reverse,List.append_nil,List.append_nil,List.length_reverse] at b
  apply port.drawInvoke stopped (b.mono (show _≤4*x.length+2 by omega))
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i h; cases i <;> cases h

end BitTape.Thin
#print axioms BitTape.Thin.exec
