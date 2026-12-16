module

public import BitTapeDrawChain
public import BitTapeDrawCompile
public import BitTapeLink

@[expose] public section

/-! Blocks with chronological randomness. Their public/private tape
layouts agree with deterministic Block layouts. -/
namespace BitTape.Draw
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
open BitTape.Block (fill left right)
variable {I : Type}

def Exec (P : Block I) (m s : Store I Cell) (xs : List Bool) (n : ℕ) :=
  Runs P.rule P.start (fill P.Aux m) P.done (fill P.Aux s) xs n

def Paid (P : Block I) (m s : Store I Cell) (xs : List Bool) (n : ℕ) :=
  ∀ p w, Covers w p xs → (Draw.compile P.rule P.done).Halts w
    (enter P.start (fill P.Aux m) p) (enter P.done (fill P.Aux s) (p+xs.length)) n

variable {P D : Block I} {m s v : Store I Cell} {n k : ℕ} {xs ys : List Bool}

theorem Exec.mono (h : P.Exec m s xs n) (le : n ≤ k) : P.Exec m s xs k :=
  Runs.mono h le

theorem Exec.paid (h : P.Exec m s xs n) : P.Paid m s xs (2*n) :=
  fun p w cover => Runs.halts h P.stopped p w cover

theorem finite [Fintype I] (P : Block I) :
    Finite (I ⊕ P.Aux) ∧ Finite (Control (I ⊕ P.Aux) Cell P.PC) :=
  ⟨inferInstance,(finite_control (I:=I ⊕ P.Aux) (Γ:=Cell) (Q:=P.PC)).1⟩

def seq (P D : Block I) : Block I where
  Aux := P.Aux ⊕ D.Aux
  PC := P.PC ⊕ D.PC
  rule := chain (wire left P.rule) P.done (wire right D.rule) D.start
  start := .inl P.start
  done := .inr D.done
  stopped := chain_stopped _ _ _ (wire_stopped right D.stopped)

theorem Exec.seq (h : P.Exec m s xs n) (g : D.Exec s v ys k) :
    (P.seq D).Exec m v (xs++ys) (n+1+k) := by
  have l (x : Store I Cell) : left.put (fun _ => []) (fill P.Aux x) =
      fill (P.Aux ⊕ D.Aux) x := by funext i; rcases i with i|a|b <;> rfl
  have r (x : Store I Cell) : right.put (fun _ => []) (fill D.Aux x) =
      fill (P.Aux ⊕ D.Aux) x := by funext i; rcases i with i|a|b <;> rfl
  have a := Runs.wire h (left (B:=D.Aux)) (fun _ => [])
  have b := Runs.wire g (right (A:=P.Aux)) (fun _ => [])
  rw [l,l] at a
  rw [r,r] at b
  exact a.follow (wire_stopped left P.stopped) b

end Block
end BitTape.Draw

namespace BitTape
variable {I J Q : Type}
def Block.draw (P : Block I) : Draw.Block I where
  Aux := P.Aux
  PC := P.PC
  rule := Draw.embed P.rule
  start := P.start
  done := P.done
  stopped := Draw.embed_stopped P.stopped

theorem Block.Exec.draw {P : Block I} {m s : Store I Cell} {n : ℕ} (h : P.Exec m s n) :
    P.draw.Exec m s [] n := Draw.embed_run h

namespace Link
variable (p : Link I J) [Fintype I] [Fintype Q] [DecidableEq Q]
variable {P : Draw.Rule I Cell Q} {q r : Q} {x y : Store I Cell} {n : ℕ} {xs : List Bool}

def drawCall (P : Draw.Rule I Cell Q) (q r : Q) (stop : Draw.Stopped P r) : Draw.Block J where
  Aux := I
  PC := Q
  rule := Draw.wire p.ports P
  start := q
  done := r
  stopped := Draw.wire_stopped p.ports stop

theorem drawInvoke (stop : Draw.Stopped P r) (h : Draw.Runs P q x r y xs n)
    {m s : Store J Cell} (before : ∀ i,x i=p.get m i) (after : ∀ i,y i=p.get s i)
    (unchanged : ∀ j,p.fromSlot j=none → m j=s j) :
    (p.drawCall P q r stop).Exec m s xs n := by
  have a := h.wire p.ports (Block.fill I m)
  rw [p.place before (fun _ _ => rfl),p.place after unchanged] at a
  exact a

end Link
end BitTape
#print axioms BitTape.Draw.Block.Exec.seq
#print axioms BitTape.Draw.Block.Exec.paid
#print axioms BitTape.Link.drawInvoke
