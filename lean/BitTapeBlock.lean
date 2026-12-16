module

public import BitTapePorts
public import BitTapeChain
public import BitTapeRecord
public import BitTapeCompile
public import BitTapeReplayWhile

@[expose] public section

/-! A finite block exposes named tapes and has private work tapes.
Every call starts and ends with its private tapes blank. Sequential
composition allocates fixed disjoint banks once, even inside a loop. -/
namespace BitTape

structure Block (I : Type) where
  Aux : Type
  PC : Type
  [auxFin : Fintype Aux]
  [pcFin : Fintype PC]
  [pcEq : DecidableEq PC]
  rule : Rule (I ⊕ Aux) Cell PC
  start : PC
  done : PC
  stopped : Stopped rule done

attribute [instance] Block.auxFin Block.pcFin Block.pcEq

namespace Block
variable {I A B : Type}

def fill (A : Type) (m : Store I Cell) : Store (I ⊕ A) Cell
  | .inl i => m i
  | .inr _ => []

def Exec (P : Block I) (m s : Store I Cell) (n : ℕ) :=
  Runs P.rule P.start (fill P.Aux m) P.done (fill P.Aux s) n

def Paid (P : Block I) (m s : Store I Cell) (n : ℕ) :=
  ∀ p w,(compile P.rule P.done).Halts w
    (enter P.start (fill P.Aux m) p) (enter P.done (fill P.Aux s) p) n

variable {P D : Block I} {m s v : Store I Cell} {n k : ℕ}
theorem Exec.mono (h : P.Exec m s n) (le : n ≤ k) : P.Exec m s k :=
  Runs.mono h le

theorem Exec.paid (h : P.Exec m s n) : P.Paid m s (2*n) :=
  fun p w => Runs.halts h P.stopped p w

theorem finite [Fintype I] (P : Block I) :
    Finite (I ⊕ P.Aux) ∧ Finite (Control (I ⊕ P.Aux) Cell P.PC) :=
  ⟨inferInstance,(finite_control (I:=I ⊕ P.Aux) (Γ:=Cell) (Q:=P.PC)).1⟩

def left : Ports (I ⊕ A) (I ⊕ (A ⊕ B)) where
  slot
    | .inl i => .inl i
    | .inr a => .inr (.inl a)
  owner
    | .inl i => some (.inl i)
    | .inr (.inl a) => some (.inr a)
    | _ => none
  own := by rintro (i|a) <;> rfl
  unique := by rintro (i|a|b) t h <;> cases h <;> rfl

def right : Ports (I ⊕ B) (I ⊕ (A ⊕ B)) where
  slot
    | .inl i => .inl i
    | .inr b => .inr (.inr b)
  owner
    | .inl i => some (.inl i)
    | .inr (.inr b) => some (.inr b)
    | _ => none
  own := by rintro (i|b) <;> rfl
  unique := by rintro (i|a|b) t h <;> cases h <;> rfl

def seq (P D : Block I) : Block I where
  Aux := P.Aux ⊕ D.Aux
  PC := P.PC ⊕ D.PC
  rule := chain (left.wire P.rule) P.done (right.wire D.rule) D.start
  start := .inl P.start
  done := .inr D.done
  stopped := chain_stopped _ _ _ (right.stopped D.stopped)

theorem Exec.seq (h : P.Exec m s n) (g : D.Exec s v k) :
    (P.seq D).Exec m v (n+1+k) := by
  have l (x : Store I Cell) : left.put (fun _ => []) (fill P.Aux x) =
      fill (P.Aux ⊕ D.Aux) x := by funext i; rcases i with i|a|b <;> rfl
  have r (x : Store I Cell) : right.put (fun _ => []) (fill D.Aux x) =
      fill (P.Aux ⊕ D.Aux) x := by funext i; rcases i with i|a|b <;> rfl
  have a := Runs.wire h (left (B:=D.Aux)) (fun _ => [])
  have b := Runs.wire g (right (A:=P.Aux)) (fun _ => [])
  rw [l,l] at a
  rw [r,r] at b
  exact a.follow (left.stopped P.stopped) b

def loop (P : Block I) (i : I) : Block I where
  Aux := P.Aux
  PC := Replay.While.PC P.PC
  rule := Replay.While.rule (.inl i) P.rule P.start P.done
  start := Replay.While.start
  done := Replay.While.done
  stopped := Replay.While.stopped _ _ _ _

theorem exit (P : Block I) {i : I} (h : m i = []) : (P.loop i).Exec m m 1 :=
  Replay.While.exit (i:=Sum.inl (β:=P.Aux) i) (m:=fill P.Aux m) h

theorem Exec.iter {i : I} (h : P.Exec m s n) (test : m i ≠ []) (g : (P.loop i).Exec s v k) :
    (P.loop i).Exec m v (n+2+k) :=
  (Replay.While.once (i:=Sum.inl (β:=P.Aux) i) (m:=fill P.Aux m) test P.stopped h).trans g

end Block
end BitTape
#print axioms BitTape.Block.Exec.seq
#print axioms BitTape.Block.Exec.iter
