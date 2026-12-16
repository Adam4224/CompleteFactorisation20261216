module

public import BitTapeDrawBlock
public import BitTapeSweep

@[expose] public section

namespace BitTape.Draw
variable {I Q : Type} {m s t : Store I Cell} {n b : ℕ} {bs : List Bool}

theorem Runs.width {P : Rule I Cell Q} {q r : Q}
    (h : Runs P q m r s bs n) (i : I) : (s i).length ≤ (m i).length + n := by
  induction h with
  | refl => exact le_rfl
  | @single q m r s xs b eq =>
    have e := congrArg (fun v => v.2.1 i) eq
    let z := P q (peek m)
    let cmd := (z.2 (if z.1 then b else false)).2 i
    change cmd.act (m i)=s i at e
    rw [←e]
    cases cmd <;> simp [Cmd.act]
    omega
  | trans _ _ a b => omega
  | mono _ e a => omega

theorem Block.Exec.width {P : Block I}
    (h : P.Exec m s bs n) (i : I) : (s i).length≤(m i).length+n :=
  Runs.width h (.inl i)

theorem Block.Exec.sweep [Fintype I] {P : Block I}
    (h : P.Exec m s bs n) (keep : I → Bool)
    (le : ∀ i,keep i=false → (m i).length ≤ b) (eq : Sweep.retain keep s=t) :
    (P.seq (Sweep.program keep).draw).Exec m t bs (2*n+b+2) := by
  have r := Sweep.exec keep s (b+n) (fun i e => (h.width i).trans (Nat.add_le_add_right (le i e) _))
  rw [eq] at r
  have g := h.seq r.draw
  rw [List.append_nil] at g
  exact g.mono (by omega)

end BitTape.Draw
#print axioms BitTape.Draw.Block.Exec.sweep
