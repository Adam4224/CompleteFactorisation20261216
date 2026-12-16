module

public import BitTapeOrderTripleRead
public import BitTapeOrderControl
public import BitTapeModMount

@[expose] public section

/-! Three counters, three loop flags and one reusable candidate bank.
The original low polynomial, target, lift count and width stay visible. -/
namespace BitTape.Order.Triples
open BitTape.Order.Stream (L word)
open LiteralPublicOrder BitPublicLiftClock
open Counter (counter counter_length)

inductive Level where
  | w | y | b
  deriving DecidableEq

instance : Fintype Level where
  elems := {.w,.y,.b}
  complete i := by cases i <;> simp

inductive Port where
  | low | target | fuel | width | out
  deriving DecidableEq

instance : Fintype Port where
  elems := {.low,.target,.fuel,.width,.out}
  complete i := by cases i <;> simp

inductive Work where
  | raw (l : Level)
  | active (l : Level)
  | candidate (l : Level)
  | zero
  deriving Fintype, DecidableEq

abbrev Wide := Port ⊕ Work

def raw (i : Level) : Wide := .inr (.raw i)
def go (i : Level) : Wide := .inr (.active i)
def candidate (i : Level) : Wide := .inr (.candidate i)
def zero : Wide := .inr .zero
def out : Wide := .inl .out

def bank (l t f d r : L) : Store Port Cell
  | .low => l
  | .target => t
  | .fuel => f
  | .width => d
  | .out => r

def frame (m : Store Wide Cell) (level : Level) (d i : ℕ) (value active : L) : Store Wide Cell
  | .inl .out => value
  | .inr (.raw j) => if j=level then counter d i else m (raw j)
  | .inr (.active j) => if j=level then active else m (go j)
  | p => m p

@[simp] theorem raw_frame (m : Store Wide Cell) (l : Level) (d i : ℕ) (v a : L) :
    frame m l d i v a (raw l)=counter d i := by simp [frame,raw]

@[simp] theorem flag_frame (m : Store Wide Cell) (l : Level) (d i : ℕ) (v a : L) :
    frame m l d i v a (go l)=a := by simp [frame,go]

@[simp] theorem out_frame (m : Store Wide Cell) (l : Level) (d i : ℕ) (v a : L) :
    frame m l d i v a out=v := rfl

theorem frame_same (m : Store Wide Cell) (l : Level) {d i : ℕ} {v a : L}
    (hr : m (raw l)=counter d i) (hf : m (go l)=a) (ho : m out=v) :
    frame m l d i v a=m := by
  funext p
  rcases p with p|p
  · cases p <;> first | rfl | exact ho.symm
  · cases p with
    | raw j =>
      by_cases e : j=l
      · subst j; simpa [frame,raw] using hr.symm
      · simp [frame,e,raw]
    | active j =>
      by_cases e : j=l
      · subst j; simpa [frame,go] using hf.symm
      · simp [frame,e,go]
    | _ => rfl

def incLink (l : Level) : Link Counter.Inc.Stack Wide where
  toSlot
    | .raw => some (raw l)
    | .active => some (go l)
    | .result => some out
    | _ => none
  fromSlot
    | .inr (.raw i) => if i=l then some .raw else none
    | .inr (.active i) => if i=l then some .active else none
    | .inl .out => some .result
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> simp [raw,go,out]
  backward := by
    rintro (i|i) j h
    · cases i <;> cases h <;> rfl
    · cases i with
      | raw k =>
        by_cases e : k=l
        · subst k; simp at h; subst j; rfl
        · simp [e] at h
      | active k =>
        by_cases e : k=l
        · subst k; simp at h; subst j; rfl
        · simp [e] at h
      | _ => cases h

def inc (l : Level) := (incLink l).call Counter.Inc.rule .start .done Counter.Inc.stopped

theorem inc_exec (m : Store Wide Cell) (l : Level) {d i : ℕ} (fit : i<2^d) (v : L) :
    (inc l).Exec (frame m l d i v [.mark])
      (frame m l d (i+1) v (Counter.Inc.active (decide (i+1<2^d)) v)) (Counter.Inc.price d) := by
  apply (incLink l).invoke Counter.Inc.stopped (Counter.Inc.runs fit v)
  · intro i; cases i <;> simp [Link.get,incLink,Counter.Inc.store]
  · intro i; cases i <;> simp [Link.get,incLink,Counter.Inc.store]
  · rintro (i|i) h
    · cases i <;> rfl
    · cases i with
      | raw j =>
        by_cases eq : j=l
        · simp [incLink,eq] at h
        · simp [frame,eq,raw]
      | active j =>
        by_cases eq : j=l
        · simp [incLink,eq] at h
        · simp [frame,eq,go]
      | _ => rfl

def mark (l : Level) := Control.one (I:=Wide) (fun _ i=>if i=go l then .push .mark else .stay)

theorem mark_exec (m : Store Wide Cell) (l : Level) (d : ℕ) :
    (mark l).Exec (frame m l d 0 [] []) (frame m l d 0 [] [.mark]) 1 := by
  apply Control.exec
  rintro (i|i)
  · cases i <;> rfl
  · cases i with
    | active j =>
      by_cases e : j=l
      · subst j; simp [go,frame,Cmd.act]
      · simp [go,frame,Cmd.act,e]
    | raw => rfl
    | candidate => rfl
    | zero => rfl

def reset (l : Level) := (Block.clear (raw l)).seq (Block.copy zero (raw l) (by intro h; cases h))

theorem reset_exec (m : Store Wide Cell) (l : Level) {d i : ℕ} (h : m zero=counter d 0) (v : L) :
    (reset l).Exec (frame m l d i v []) (frame m l d 0 v []) (4*d+7) := by
  let s := Function.update (frame m l d i v []) (raw l) []
  have h₁ : (Block.clear (raw l)).Exec (frame m l d i v []) s (d+2) := by
    have a := Block.clear_exec (m:=frame m l d i v []) (s:=s) (a:=counter d i) (raw l)
      (raw_frame ..) (by simp [s]) (by intro j neq; simp [s,neq])
    simpa only [counter_length] using a
  have h₂ : (Block.copy zero (raw l) (by intro h; cases h)).Exec s (frame m l d 0 v []) (3*d+4) := by
    have a := Block.copy_exec (m:=s) (s:=frame m l d 0 v []) (a:=counter d 0) zero (raw l)
      (by intro h; cases h) (by simpa [s,zero,raw,frame] using h) (by simp [s]) (raw_frame ..)
      (by
        intro k e
        rw [show s k=frame m l d i v [] k by simp [s,e]]
        rcases k with k|k
        · cases k <;> rfl
        · cases k with
          | raw j =>
            have dis : j≠l := by intro eq; subst j; exact e rfl
            simp [frame,dis,raw]
          | _ => rfl)
    simpa only [counter_length] using a
  exact (h₁.seq h₂).mono (by omega)

end BitTape.Order.Triples
