module

public import BitTapeNatTrim
public import BitTapeCompact
public import BitTapeDry

@[expose] public section

/-! Draw a word as wide as a supplied bit string, or use the supplied
bits directly. Return it low bit first, optionally trimming leading zeros. -/
namespace BitTape.SampleWord
open BitTape.Compact (bin)
open BitXHeap (value encode)
open Arena (L)
set_option maxHeartbeats 1800000

inductive PC where
  | scan | strip | restore | done
  deriving DecidableEq

instance : Fintype PC :=
  ⟨{.scan,.strip,.restore,.done},by intro i; cases i <;> simp⟩

def bank {α : Type} (x y : α) : Bool → α := fun i => if i then y else x

def rule (sample trim : Bool) : Draw.Rule Bool Cell PC
  | .scan,h =>
    match h false with
    | some (.bit c) => (sample, fun b => (.scan,bank .pop (.push (.bit (if sample then b else c)))))
    | _ => Draw.idle (if trim then .strip else .restore)
  | .strip,h =>
    match h true with
    | some (.bit false) => Draw.pureStep .strip (bank .stay .pop)
    | _ => Draw.idle .restore
  | .restore,h =>
    match h true with
    | some x => Draw.pureStep .restore (bank (.push x) .pop)
    | none => Draw.idle .done
  | .done,_ => Draw.idle .done

theorem stopped (a b : Bool) : Draw.Stopped (rule a b) .done := fun _ => rfl

abbrev Run (a b : Bool) := Draw.Runs (rule a b)
def st (x y : List Bool) := bank (bits x) (bits y)

theorem draw (b : Bool) (x y z : List Bool) (h : x.length=y.length) :
    Run true b .scan (st x z) (if b then .strip else .restore) (st [] (y.reverse++z)) y (x.length+1) := by
  induction x generalizing y z with
  | nil =>
    cases y <;> simp at h
    exact .single false rfl
  | cons c x ih =>
    cases y with
    | nil => simp at h
    | cons d y =>
      have a : Run true b .scan (st (c::x) z) .scan (st x (d::z)) [d] 1 :=
        .one d rfl rfl (by intro i;cases i <;> rfl)
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      exact (a.trans (ih y _ (by simpa using h))).mono (by omega)

theorem copy (b : Bool) (x z : List Bool) :
    Run false b .scan (st x z) (if b then .strip else .restore) (st [] (x.reverse++z)) [] (x.length+1) := by
  induction x generalizing z with
  | nil => exact .single false rfl
  | cons c x ih =>
    have a : Run false b .scan (st (c::x) z) .scan (st x (c::z)) [] 1 :=
      .one false rfl rfl (by intro i;cases i <;> rfl)
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (a.trans (ih _)).mono (by omega)

theorem restore (a b : Bool) (x z : List Bool) :
    Run a b .restore (st z x) .done (st (x.reverse++z) []) [] (x.length+1) := by
  induction x generalizing z with
  | nil => exact .single false rfl
  | cons c x ih =>
    have h : Run a b .restore (st z (c::x)) .restore (st (c::z) x) [] 1 :=
      .one false rfl rfl (by intro i;cases i <;> rfl)
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih _)).mono (by omega)

theorem strip (a : Bool) (x : List Bool) :
    Run a true .strip (st [] x) .done (st (Rect.stripHigh x).reverse []) [] (x.length+2) := by
  induction x with
  | nil =>
    have h : Run a true .strip (st [] []) .restore (st [] []) [] 1 := .single false rfl
    exact h.trans (restore a true [] [])
  | cons c x ih =>
    cases c
    · have h : Run a true .strip (st [] (false::x)) .strip (st [] x) [] 1 :=
        .one false rfl rfl (by intro i;cases i <;> rfl)
      exact (h.trans ih).mono (by simp; omega)
    · have h : Run a true .strip (st [] (true::x)) .restore (st [] (true::x)) [] 1 :=
        .single false rfl
      have e := restore a true (true::x) []
      rw [List.append_nil] at e
      exact (h.trans e).mono (by omega)

def port : Link Bool Unit where
  toSlot i := if i then none else some ()
  fromSlot _ := some false
  forward := by rintro (_|_) j h <;> cases h; rfl
  backward := by intro j i h; cases h; rfl

def block (a b : Bool) := port.drawCall (rule a b) .scan .done (stopped a b)
def tape (x : L) : Store Unit Cell := fun _ => x

theorem call {a b : Bool} {x y xs : List Bool} {n : ℕ}
    (h : Run a b .scan (st x []) .done (st y []) xs n) :
    (block a b).Exec (tape (bits x)) (tape (bits y)) xs n :=
  port.drawInvoke (stopped a b) h (by intro i;cases i <;> rfl)
    (by intro i;cases i <;> rfl) (by intro i e;cases e)

theorem random (x y : List Bool) (h : x.length=y.length) :
    (block true false).Exec (tape (bits x)) (tape (bits y)) y (2*x.length+3) := by
  have a := draw false x y [] h
  rw [List.append_nil] at a
  have b := a.trans (restore true false y.reverse [])
  rw [List.reverse_reverse,List.length_reverse,List.append_nil] at b
  exact (call b).mono (by omega)

theorem index (x y : List Bool) (h : x.length=y.length) :
    (block true true).Exec (tape (bits x)) (tape (bin (value y))) y (2*x.length+3) := by
  have a := draw true x y [] h
  rw [List.append_nil] at a
  have b := a.trans (strip true y.reverse)
  rw [List.length_reverse,List.append_nil,← show Rect.trim y=(Rect.stripHigh y.reverse).reverse from rfl,
    Rect.trim_eq] at b
  exact (call b).mono (by omega)

theorem canonical (x : List Bool) :
    (block false true).dry.Exec (tape (bits x)) (tape (bin (value x))) (2*x.length+3) := by
  have a := copy true x []
  rw [List.append_nil] at a
  have b := a.trans (strip false x.reverse)
  rw [List.length_reverse,← show Rect.trim x=(Rect.stripHigh x.reverse).reverse from rfl,
    Rect.trim_eq] at b
  exact (call b).dry.mono (by omega)

end BitTape.SampleWord
#print axioms BitTape.SampleWord.index
#print axioms BitTape.SampleWord.canonical
