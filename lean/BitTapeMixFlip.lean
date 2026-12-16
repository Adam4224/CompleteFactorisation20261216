module

public import BitTapeChoice

@[expose] public section

/-! One fresh bit selects one of two arbitrary blocks. The two
branches share only their named caller tapes. -/
namespace BitTape.Draw.Mix
open Choice (PC yes no)
variable {I Q R S : Type} [DecidableEq Q] [DecidableEq R]

def rule (P : Rule I Cell Q) (p e : Q)
    (D : Rule I Cell R) (d f : R) : Rule I Cell (PC Q R)
  | none,_ => idle none
  | some none,_ => (true,fun b=>(if b then yes p else no d,fun _=>.stay))
  | some (some (.inl q)),v => if q=e then idle none else relabel yes (P q v)
  | some (some (.inr q)),v => if q=f then idle none else relabel no (D q v)

theorem branch {P : Rule I Cell Q} {q e : Q} (stop : Stopped P e)
    {D : Rule I Cell S} {r z : S} (g : Q → S)
    (atQ : ∀ i v, D (g i) v = if i=e then idle z else relabel g (P i v))
    {m s : Store I Cell} {xs : List Bool} {n : ℕ}
    (b : Bool) (start : step D r m b=(g q,m,[b])) (h : Runs P q m e s xs n) :
    Runs D r m z s (b::xs) (n+2) := by
  have lift {a b : Q} {u v : Store I Cell} {ys : List Bool} {k : ℕ} (p : Runs P a u b v ys k) :
      Runs D (g a) u (g b) v ys k := by
    induction p with
    | refl => exact .refl _ _
    | @single a u b v ys c eq =>
      by_cases he : a=e
      · subst a
        rw [show step P e u c=(e,u,[]) by rw [step,stop];rfl] at eq
        cases eq
        exact (Runs.refl _ _).mono (by omega)
      · apply Runs.single c
        have s := congrArg (fun z : Q × Store I Cell × List Bool => (g z.1,z.2)) eq
        simpa only [step,atQ,ite_eq_right he,relabel] using s
    | trans _ _ l b => exact l.trans b
    | mono _ le a => exact a.mono le
  have x : Runs D r m (g q) m [b] 1 := Runs.single b start
  have y : Runs D (g e) s z s [] 1 := Runs.single false (by simp only [step,atQ,ite_true]; rfl)
  have join := (x.trans (lift h)).trans y
  rw [List.append_nil] at join
  exact join.mono (by omega)

open BitTape.Block (fill left right)


def flip (P D : Block I) : Block I where
  Aux := P.Aux ⊕ D.Aux
  PC := Choice.PC P.PC D.PC
  rule := rule (wire left P.rule) P.start P.done
    (wire right D.rule) D.start D.done
  start := Choice.beginPC
  done := none
  stopped := fun _ => rfl

variable {P D : Block I} {m s : Store I Cell} {xs : List Bool} {n : ℕ}
theorem choose_yes (h : P.Exec m s xs n) :
    (flip P D).Exec m s (true::xs) (n+2) := by
  have l (x : Store I Cell) : left.put (fun _ => []) (fill P.Aux x) =
      fill (P.Aux ⊕ D.Aux) x := by funext i; rcases i with i|a|b <;> rfl
  have a := Runs.wire h (left (B:=D.Aux)) (fun _ => [])
  rw [l,l] at a
  exact branch (D:=(flip P D).rule) (r:=(flip P D).start)
    (z:=(flip P D).done) (wire_stopped left P.stopped) Choice.yes (by intros; rfl) true rfl a

theorem choose_no (h : D.Exec m s xs n) :
    (flip P D).Exec m s (false::xs) (n+2) := by
  have l (x : Store I Cell) : right.put (fun _ => []) (fill D.Aux x) =
      fill (P.Aux ⊕ D.Aux) x := by funext i; rcases i with i|a|b <;> rfl
  have a := Runs.wire h (right (A:=P.Aux)) (fun _ => [])
  rw [l,l] at a
  exact branch (D:=(flip P D).rule) (r:=(flip P D).start)
    (z:=(flip P D).done) (wire_stopped right D.stopped) Choice.no (by intros; rfl) false rfl a

end BitTape.Draw.Mix
#print axioms BitTape.Draw.Mix.choose_yes
#print axioms BitTape.Draw.Mix.choose_no
