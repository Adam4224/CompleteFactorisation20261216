module

public import BitTapeModUpdate
public import BitTapeValidatePhase

@[expose] public section

/-! Read and consume one binary digit, running a fixed block on a set bit. -/
namespace BitTape.Mod.Branch

inductive PC (Q : Type) where
  | test
  | work (q : Q)
  | done
  deriving Fintype, DecidableEq

variable {I : Type} [DecidableEq I]

def route (P : Block I) (q : P.PC) : Option (PC P.PC) :=
  if q=P.done then some .done else none

def rule (P : Block I) (port : I) : Rule (I ⊕ P.Aux) Cell (PC P.PC)
  | .test, v =>
    (if v (.inl port) = some (.bit true) then .work P.start else .done,
      fun
        | .inl i => if i=port then .pop else .stay
        | .inr _ => .stay)
  | .work q, v => Validate.phase P.rule .work (route P) q v
  | .done, _ => (.done, fun _ => .stay)

def block (P : Block I) (port : I) : Block I where
  Aux := P.Aux
  PC := PC P.PC
  rule := rule P port
  start := .test
  done := .done
  stopped _ := rfl

private theorem test (P : Block I) (port : I) (m s : Store I Cell) (b : Bool)
    (hit : m port = .bit b :: s port) (other : ∀ i,i ≠ port → m i=s i) :
    Runs (rule P port) .test (Block.fill P.Aux m) (if b then .work P.start else .done) (Block.fill P.Aux s) 1 := by
  apply Runs.one
  · cases b <;> simp [rule,peek,Block.fill,hit]
  · rintro (i|i)
    · by_cases h : i=port
      · subst i; simp [rule,Block.fill,Cmd.act,hit]
      · simp [rule,Block.fill,Cmd.act,h,other i h]
    · rfl

theorem skip (P : Block I) (port : I) {m s : Store I Cell}
    (hit : m port = .bit false :: s port) (other : ∀ i,i ≠ port → m i=s i) :
    (block P port).Exec m s 1 := test P port m s false hit other

theorem run (P : Block I) (port : I) {m s t : Store I Cell} {n : ℕ}
    (hit : m port = .bit true :: s port) (other : ∀ i,i ≠ port → m i=s i) (body : P.Exec s t n) :
    (block P port).Exec m t (n+2) := by
  have mounted q v : rule P port (.work q) v = Validate.phase P.rule .work (route P) q v := rfl
  have stops q next : route P q = some next → Stopped P.rule q := by
    by_cases h : q=P.done
    · intro _; subst q; exact P.stopped
    · simp [route,h]
  have go := test P port m s true hit other
  have hl := Validate.lift_run mounted stops body
  have hd := Validate.jump mounted (q:=P.done) (next:=.done) (by simp [route]) (Block.fill P.Aux t)
  exact ((go.trans hl).trans hd).mono (by omega)

end BitTape.Mod.Branch
