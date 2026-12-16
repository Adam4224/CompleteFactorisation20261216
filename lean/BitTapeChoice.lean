module

public import BitTapeDrawBlock

@[expose] public section

/-! Branch between two arbitrary probabilistic blocks. Each branch
starts and ends with private tapes blank. The selector reads a public
head without changing it. -/
namespace BitTape.Draw
namespace Choice
variable {I Q R S : Type} [DecidableEq Q] [DecidableEq R]

abbrev PC (Q R : Type) := Option (Option (Q ⊕ R))
def beginPC : PC Q R := some none
def yes (q : Q) : PC Q R := some (some (.inl q))
def no (r : R) : PC Q R := some (some (.inr r))

def rule (test : View I Cell → Bool) (P : Rule I Cell Q) (p e : Q)
    (D : Rule I Cell R) (d f : R) : Rule I Cell (PC Q R)
  | none,_ => idle none
  | some none,v => idle (if test v then yes p else no d)
  | some (some (.inl q)),v => if q=e then idle none else relabel yes (P q v)
  | some (some (.inr q)),v => if q=f then idle none else relabel no (D q v)

theorem branch {P : Rule I Cell Q} {q e : Q} (stop : Stopped P e)
    {D : Rule I Cell S} {r z : S} (g : Q → S)
    (atQ : ∀ i v, D (g i) v = if i=e then idle z else relabel g (P i v))
    {m s : Store I Cell} {xs : List Bool} {n : ℕ}
    (start : D r (peek m)=idle (g q)) (h : Runs P q m e s xs n) :
    Runs D r m z s xs (n+2) := by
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
  have x : Runs D r m (g q) m [] 1 := Runs.single false (by rw [step,start]; rfl)
  have y : Runs D (g e) s z s [] 1 := Runs.single false (by simp only [step,atQ,ite_true]; rfl)
  have b := (x.trans (lift h)).trans y
  rw [List.nil_append,List.append_nil] at b
  exact b.mono (by omega)

end Choice
namespace Block
open BitTape.Block (fill left right)
variable {I : Type}

def choose (cond : View I Cell → Bool) (P D : Block I) : Block I where
  Aux := P.Aux ⊕ D.Aux
  PC := Choice.PC P.PC D.PC
  rule := Choice.rule (fun v => cond (fun i => v (.inl i))) (wire left P.rule) P.start P.done
    (wire right D.rule) D.start D.done
  start := Choice.beginPC
  done := none
  stopped := fun _ => rfl

variable {P D : Block I} {m s : Store I Cell} {xs : List Bool} {n : ℕ}
theorem choose_yes {cond : View I Cell → Bool} (e : cond (peek m)=true) (h : P.Exec m s xs n) :
    (choose cond P D).Exec m s xs (n+2) := by
  have l (x : Store I Cell) : left.put (fun _ => []) (fill P.Aux x) =
      fill (P.Aux ⊕ D.Aux) x := by funext i; rcases i with i|a|b <;> rfl
  have a := Runs.wire h (left (B:=D.Aux)) (fun _ => [])
  rw [l,l] at a
  apply Choice.branch (D:=(choose cond P D).rule) (r:=(choose cond P D).start)
    (z:=(choose cond P D).done) (wire_stopped left P.stopped) Choice.yes (by intros; rfl) _ a
  change idle (if cond (peek m) then Choice.yes P.start else Choice.no D.start)=_
  rw [e]; rfl

theorem choose_no {cond : View I Cell → Bool} (e : cond (peek m)=false) (h : D.Exec m s xs n) :
    (choose cond P D).Exec m s xs (n+2) := by
  have l (x : Store I Cell) : right.put (fun _ => []) (fill D.Aux x) =
      fill (P.Aux ⊕ D.Aux) x := by funext i; rcases i with i|a|b <;> rfl
  have a := Runs.wire h (right (A:=P.Aux)) (fun _ => [])
  rw [l,l] at a
  apply Choice.branch (D:=(choose cond P D).rule) (r:=(choose cond P D).start)
    (z:=(choose cond P D).done) (wire_stopped right D.stopped) Choice.no (by intros; rfl) _ a
  change idle (if cond (peek m) then Choice.yes P.start else Choice.no D.start)=_
  rw [e]; rfl

end Block
end BitTape.Draw
#print axioms BitTape.Draw.Block.choose_yes
