module

public import BitTapeValidatePhase
public import BitTapeBlock

@[expose] public section

/-! A deterministic branch on the caller's visible tape heads.
Both alternatives have separate blank scratch, with two extra
controller transitions on the executed path. -/
namespace BitTape.Rational.Branch

open BitTape.Block (fill left right)
variable {I Q R S : Type} [DecidableEq Q] [DecidableEq R]

abbrev PC (Q R : Type) := Option (Option (Q ⊕ R))
def start : PC Q R := some none
def yes (q : Q) : PC Q R := some (some (.inl q))
def no (r : R) : PC Q R := some (some (.inr r))

def finalPC (e i : Q) : Option (Option S) := if i=e then some none else none

def rule (test : View I Cell → Bool) (P : Rule I Cell Q) (p e : Q)
    (D : Rule I Cell R) (d f : R) : Rule I Cell (PC Q R)
  | none,_ => (none,fun _=>.stay)
  | some none,v => (if test v then yes p else no d,fun _=>.stay)
  | some (some (.inl q)),v => Validate.phase P yes (finalPC e) q v
  | some (some (.inr q)),v => Validate.phase D no (finalPC f) q v

theorem path {P : Rule I Cell Q} {q e : Q} (stop : Stopped P e)
    {D : Rule I Cell (Option S)} {r : Option S} (g : Q → Option S)
    (mounted : ∀ i v, D (g i) v = Validate.phase P g (finalPC e) i v)
    {m t : Store I Cell} {n : ℕ}
    (hit : D r (peek m)=(g q,fun _=>.stay)) (h : Runs P q m e t n) :
    Runs D r m none t (n+2) := by
  have stops i (next : Option S) : finalPC e i = some next → Stopped P i := by
    by_cases he : i=e
    · exact fun _=>he.symm ▸ stop
    · simp [finalPC,he]
  have x : Runs D r m (g q) m 1 := Runs.single (by rw [step,hit];rfl)
  have y := Validate.jump mounted (q:=e) (next:=none) (by simp [finalPC]) t
  exact ((x.trans (Validate.lift_run mounted stops h)).trans y).mono (by omega)

def choose (cond : View I Cell → Bool) (P D : Block I) : Block I where
  Aux := P.Aux ⊕ D.Aux
  PC := PC P.PC D.PC
  rule := rule (fun v => cond (fun i => v (.inl i))) (left.wire P.rule) P.start P.done
    (right.wire D.rule) D.start D.done
  start := start
  done := none
  stopped := fun _ => rfl

variable {P D : Block I} {m s : Store I Cell} {n : ℕ}
theorem choose_yes {cond : View I Cell → Bool} (e : cond (peek m)=true) (h : P.Exec m s n) :
    (choose cond P D).Exec m s (n+2) := by
  have l (x : Store I Cell) : left.put (fun _ => []) (fill P.Aux x) =
      fill (P.Aux ⊕ D.Aux) x := by funext i; rcases i with i|a|b <;> rfl
  have a := Runs.wire h (left (B:=D.Aux)) (fun _ => [])
  rw [l,l] at a
  apply path (D:=(choose cond P D).rule) (r:=(choose cond P D).start)
    (left.stopped P.stopped) yes (by intros; rfl) _ a
  change (if cond (peek m) then yes P.start else no D.start,fun _ : I ⊕ (P.Aux ⊕ D.Aux) => (Cmd.stay : Cmd Cell))=_
  rw [e]; rfl

theorem choose_no {cond : View I Cell → Bool} (e : cond (peek m)=false) (h : D.Exec m s n) :
    (choose cond P D).Exec m s (n+2) := by
  have l (x : Store I Cell) : right.put (fun _ => []) (fill D.Aux x) =
      fill (P.Aux ⊕ D.Aux) x := by funext i; rcases i with i|a|b <;> rfl
  have a := Runs.wire h (right (A:=P.Aux)) (fun _ => [])
  rw [l,l] at a
  apply path (D:=(choose cond P D).rule) (r:=(choose cond P D).start)
    (right.stopped D.stopped) no (by intros; rfl) _ a
  change (if cond (peek m) then yes P.start else no D.start,fun _ : I ⊕ (P.Aux ⊕ D.Aux) => (Cmd.stay : Cmd Cell))=_
  rw [e]; rfl

end BitTape.Rational.Branch
#print axioms BitTape.Rational.Branch.choose_yes
