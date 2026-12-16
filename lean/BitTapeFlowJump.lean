module

public import BitTapeFlow

@[expose] public section

namespace BitTape.Flow
variable {I Q : Type} [DecidableEq Q] (F : Flow I Q)
variable {q : Q} {u : Option Q} {x y z : Store I Cell} {n : ℕ} {bs : List Bool}

def Path (q : Option Q) (x : Store I Cell) (u : Option Q) (y : Store I Cell)
    (bs : List Bool) (n : ℕ) :=
  Draw.Runs F.rule (F.entry q) (F.fill x) (F.entry u) (F.fill y) bs n

theorem Path.refl (q : Option Q) (x : Store I Cell) : F.Path q x q x [] 0 :=
  Draw.Runs.refl _ _

variable {F} {v r : Option Q} {cs : List Bool} {k : ℕ}
theorem Path.trans (a : F.Path v x u y bs n) (b : F.Path u y r z cs k) :
    F.Path v x r z (bs++cs) (n+k) := Draw.Runs.trans a b

theorem Path.mono (a : F.Path v x u y bs n) (le : n≤k) : F.Path v x u y bs k :=
  Draw.Runs.mono a le

variable (F)
theorem jump (b : Bool) (h : (F.code q).Exec x y n)
    (ctrl : ((F.branch q (peek y)).2 (if (F.branch q (peek y)).1 then b else false)).1 = u)
    (coins : (if (F.branch q (peek y)).1 then [b] else []) = bs)
    (heads : ∀ i, (((F.branch q (peek y)).2
      (if (F.branch q (peek y)).1 then b else false)).2 i).act (y i) = z i) :
    F.Path (some q) x u z bs (n+1) := by
  apply (F.within q h).trans
  apply Draw.Runs.one b
  · simp only [Draw.step,tag,rule,ite_true]
    exact congrArg F.entry ctrl
  · simp only [Draw.step,tag,rule,ite_true]
    exact coins
  · rintro (i|j)
    · simp only [Draw.step,tag,rule,ite_true]
      exact heads i
    · simp only [Draw.step,tag,rule,ite_true]
      rfl

theorem go (h : (F.code q).Exec x y n)
    (ctrl : ((F.branch q (peek y)).2 false).1 = u)
    (pure : (F.branch q (peek y)).1 = false)
    (heads : ∀ i, (((F.branch q (peek y)).2 false).2 i).act (y i) = z i) :
    F.Path (some q) x u z [] (n+1) := by
  apply F.jump false h
  · simp only [pure,Bool.false_eq_true,ite_false]; exact ctrl
  · simp [pure]
  · simp only [pure,Bool.false_eq_true,ite_false]; exact heads

def program [Fintype Q] (q : Q) : Draw.Block I where
  Aux := F.Aux
  PC := F.PC
  rule := F.rule
  start := F.entry (some q)
  done := none
  stopped := F.stopped

theorem Path.exec [Fintype Q] {F : Flow I Q} (h : F.Path (some q) x none y bs n) :
    (F.program q).Exec x y bs n := h

end BitTape.Flow
#print axioms BitTape.Flow.jump
