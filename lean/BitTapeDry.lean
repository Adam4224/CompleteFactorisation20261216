module

public import BitTapeDrawBlock

@[expose] public section

/-! A deterministic controller for paths which use no fair bits.
Only the trace hypothesis certifies this replacement. -/
namespace BitTape.Draw
variable {I Q : Type}

def dry (P : Rule I Cell Q) : BitTape.Rule I Cell Q := fun q v => (P q v).2 false

theorem dry_stop {P : Rule I Cell Q} {q : Q} (h : Stopped P q) :
    BitTape.Stopped (dry P) q := by intro v; unfold dry; rw [h]; rfl

theorem dry_run {P : Rule I Cell Q} {q r : Q} {m s : Store I Cell} {n : ℕ} {bs : List Bool}
    (h : Runs P q m r s bs n) (empty : bs=[]) :
    BitTape.Runs (dry P) q m r s n := by
  induction h with
  | refl => exact .refl _ _
  | @single q m r s bs b e =>
    subst bs
    have a : (P q (peek m)).1=false := by
      cases eq : (P q (peek m)).1
      · rfl
      · simp [step,eq] at e
    simp only [step,a,Bool.false_eq_true,ite_false,Prod.mk.injEq,and_true] at e
    exact .single (Prod.ext e.1 e.2)
  | trans _ _ ih jh =>
    obtain ⟨a,b⟩ := List.append_eq_nil_iff.mp empty
    exact (ih a).trans (jh b)
  | mono _ le ih => exact (ih empty).mono le

def Block.dry (P : Block I) : BitTape.Block I where
  Aux := P.Aux
  PC := P.PC
  rule := Draw.dry P.rule
  start := P.start
  done := P.done
  stopped := dry_stop P.stopped

theorem Block.Exec.dry {P : Block I} {m s : Store I Cell} {n : ℕ}
    (h : P.Exec m s [] n) : P.dry.Exec m s n := dry_run h rfl

end BitTape.Draw
#print axioms BitTape.Draw.Block.Exec.dry
