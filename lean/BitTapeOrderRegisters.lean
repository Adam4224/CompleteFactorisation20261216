module

public import BitTapeOrderMap

@[expose] public section

/-! Fixed-port straight-line instructions. A register is an ordinary
stack. Its address is part of finite control, never supplied at runtime.
These helpers only wire and sequence existing block receipts. -/
namespace BitTape.Order.Lift
open LiteralPublicOrder BitPublicOrderClock BitPublicLiftClock
open BitTape.Order.Add (term Port bank)
open BitTape.Order.Stream (L record word)


abbrev Slot := Fin 32
abbrev Mem := Store Slot Cell

def put (m : Mem) (i : Slot) (a : L) : Mem := fun j => if j=i then a else m j

def Apart (i j k : Slot) := i≠j ∧ i≠k ∧ j≠k
instance (i j k : Slot) : Decidable (Apart i j k) := by unfold Apart; infer_instance

def link (i j k : Slot) (h : Apart i j k) : Link Port Slot where
  toSlot
    | .x => some i
    | .y => some j
    | .out => some k
  fromSlot t := if t=i then some .x else if t=j then some .y else if t=k then some .out else none
  forward := by
    intro t u e
    cases t <;> cases e <;> simp [h.1.symm,h.2.1.symm,h.2.2.symm]
  backward := by intro t u e; split_ifs at e <;> cases e <;> subst t <;> rfl

def call (P : Block Port) (i j k : Slot) : Block Slot :=
  if h : Apart i j k then (link i j k h).subcall P else Block.clear i

theorem call_run {P : Block Port} {x y z x' y' z' : L} {n : ℕ}
    (run : P.Exec (bank x y z) (bank x' y' z') n)
    (i j k : Slot) (m s : Mem)
    (h : Apart i j k)
    (a : m i=x) (b : m j=y) (c : m k=z)
    (a' : s i=x') (b' : s j=y') (c' : s k=z')
    (same : ∀ t,t≠i → t≠j → t≠k → m t=s t) :
    (call P i j k).Exec m s n := by
  unfold call; rw [dite_eq_left h]
  apply (link i j k h).subrun run
  · intro t; cases t <;> simp only [bank,Link.get,link,a,b,c]
  · intro t; cases t <;> simp only [bank,Link.get,link,a',b',c']
  · intro t e
    simp only [link] at e
    split_ifs at e <;> try contradiction
    apply same <;> assumption

theorem store {P : Block Port} {x y z : L} {n : ℕ}
    (run : P.Exec (bank x y []) (bank x y z) n)
    (i j k : Slot) (m : Mem)
    (h : Apart i j k := by decide)
    (a : m i=x := by rfl) (b : m j=y := by rfl) (c : m k=[] := by rfl) :
    (call P i j k).Exec m (put m k z) n := by
  apply call_run run i j k m _ h a b c
  · simp [put,h.2.1,a]
  · simp [put,h.2.2,b]
  · simp [put]
  · intro t _ _ ne; simp [put,ne]

def cp (i j : Slot) := if h : i≠j then Block.copy i j h else Block.clear i

theorem cp_run (i j : Slot) (m : Mem) (a : L) (ne : i≠j := by decide)
    (h : m i=a := by rfl) (e : m j=[] := by rfl) :
    (cp i j).Exec m (put m j a) (3*a.length+4) := by
  unfold cp; rw [dite_eq_left ne]
  exact Block.copy_exec i j ne h e (by simp [put]) (by intro t n; simp [put,n])

def mv (i j : Slot) := if h : i≠j then Block.move i j h else Block.clear i

theorem mv_run (i j : Slot) (m : Mem) (a : L) (ne : i≠j := by decide)
    (h : m i=a := by rfl) (e : m j=[] := by rfl) :
    (mv i j).Exec m (put (put m i []) j a) (4*a.length+7) := by
  unfold mv; rw [dite_eq_left ne]
  exact Block.move_exec i j ne h e (by simp [put,ne]) (by simp [put])
    (by intro t u v; simp [put,u,v])

theorem erase (i : Slot) (m : Mem) (a : L) (h : m i=a := by rfl) :
    (Block.clear i).Exec m (put m i []) (a.length+2) :=
  Block.clear_exec i h (by simp [put]) (by intro t n; simp [put,n])

def tickRule (i : Slot) (a : Cmd Cell) : Rule Slot Cell Bool
  | false,_ => (true,fun j => if j=i then a else .stay)
  | true,_ => (true,fun _ => .stay)

def tick (i : Slot) (a : Cmd Cell) := (Sweep.identity Slot).call (tickRule i a) false true (fun _ => rfl)

theorem tick_run (i : Slot) (m : Mem) (a : Cmd Cell) (t : L) (e : m i=t := by rfl) :
    (tick i a).Exec m (put m i (a.act t)) 1 := by
  have h : Runs (tickRule i a) false m true (put m i (a.act t)) 1 := by
    apply Runs.one rfl
    intro j; by_cases b : j=i <;> simp [tickRule,b,e,put,Cmd.act]
  exact (Sweep.identity Slot).invoke (fun _ => rfl) h
    (fun _ => rfl) (fun _ => rfl) (by intro i e; cases e)

def lit (i : Slot) : L → Block Slot
  | [] => tick i .stay
  | c::cs => (lit i cs).seq (tick i (.push c))

theorem literal (i : Slot) (m : Mem) (a : L) (v : L := []) (h : m i=v := by rfl) :
    (lit i a).Exec m (put m i (a++v)) (2*a.length+1) := by
  induction a with
  | nil => exact tick_run i m .stay v h
  | cons c cs ih =>
    have r := tick_run i (put m i (cs++v)) (.push c) (cs++v) (by simp [put])
    have eq : put (put m i (cs++v)) i ((Cmd.push c).act (cs++v)) = put m i ((c::cs)++v) := by
      funext j; by_cases b : j=i <;> simp [put,Cmd.act,b]
    rw [eq] at r
    exact (ih.seq r).mono (by simp; omega)

end BitTape.Order.Lift
#print axioms BitTape.Order.Lift.literal
#print axioms BitTape.Order.Lift.store
