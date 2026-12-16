module

public import BitTapePackFast
public import BitTapeOrderControl

@[expose] public section

/-! Emit one local output stream while advancing the resident short state.
The one dummy input record is installed with two physical pushes. -/
namespace BitTape.Packing.Once
open BitXCode (T)
open BitTape.TreeIO (tape)
open BitYBackend (Rate Cost)
open Walk (Step Rounds)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

inductive Port where
  | x | out
  deriving DecidableEq
instance : Fintype Port := ⟨{.x,.out},by intro i;cases i <;> simp⟩

def bank (x y : L) : Store Port Cell
  | .x => x
  | .out => y

def link : Link Walk.Port Port where
  toSlot
    | .src => some .out
    | .ctx => some .x
    | _ => none
  fromSlot
    | .out => some .src
    | .x => some .ctx
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro i j h;cases i <;> cases h <;> rfl

def push (c : Cell) : Block Port := Order.Control.one (fun _ => fun
  | .x => .stay
  | .out => .push c)
def init := (push .last).seq (push (.bit true))

theorem push_exec (x y : L) (c : Cell) :
    (push c).Exec (bank x y) (bank x (c::y)) 1 := by
  apply Order.Control.exec
  intro i;cases i <;> rfl

noncomputable def block (p : T) := init.seq (link.subcall (Walk.block p))
noncomputable def price (p : T) (M : ℕ) := 4 + Walk.price p M 1

theorem exec {p x z : T} {ys : L} {M : ℕ} (h : Step p M .nil x ys z) :
    (block p).Exec (bank (tape x) []) (bank (tape z) ys) (price p M) := by
  have r : Rounds p M (segment .nil++[]) x (ys++[]) z 1 := .step h (.stop _)
  rw [List.append_nil,List.append_nil] at r
  have a : init.Exec (bank (tape x) []) (bank (tape x) (segment .nil)) 3 :=
    (push_exec _ [] .last).seq (push_exec _ [.last] (.bit true))
  have b : (link.subcall (Walk.block p)).Exec (bank (tape x) (segment .nil))
      (bank (tape z) ys) (Walk.price p M 1) :=
    link.subrun r.exec (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by intro i e;cases i <;> cases e)
  exact (a.seq b).mono (by unfold price;omega)

theorem price_rate {X : ℕ→Type} (p : T) {m : Cost X} (h : Rate 0 m) :
    Rate 0 (fun N x=>price p (m N x)) :=
  (Rate.c 4).add (Walk.price_rate p h (Rate.c 1))

end BitTape.Packing.Once
#print axioms BitTape.Packing.Once.exec
