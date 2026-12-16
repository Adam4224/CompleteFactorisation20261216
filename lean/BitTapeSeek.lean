module

public import BitTapeDrawBlock

@[expose] public section

/-! Try fresh packets while the divisor stack is empty. The external
quota interrupts any nonwinning path, so no internal counter is needed. -/
namespace BitTape.Draw
variable {I Q : Type} [DecidableEq Q]
namespace Seek
abbrev PC (Q : Type) := Option (Option Q)
def test : PC Q := some none
def live (q : Q) : PC Q := some (some q)
def rule (i : I) (P : Rule I Cell Q) (start done : Q) : Rule I Cell (PC Q)
  | none,_ => idle none
  | some none,v => if (v i).isSome then idle none else idle (live start)
  | some (some q),v => if q=done then idle test else relabel live (P q v)

variable {P : Rule I Cell Q} {done : Q} (i : I) (start : Q)
theorem lift {q r : Q} {m s : Store I Cell} {bs : List Bool} {n : ℕ}
    (stop : Stopped P done) (h : Runs P q m r s bs n) :
    Runs (rule i P start done) (live q) m (live r) s bs n := by
  induction h with
  | refl => exact .refl _ _
  | @single q m r s a b e =>
    by_cases eq : q=done
    · subst q
      have f : step P done m b=(done,m,[]) := by rw [step,stop];rfl
      rw [f] at e
      cases e
      exact (Runs.refl _ _).mono (Nat.zero_le _)
    · apply Runs.single b
      have a := congrArg (fun z : Q × Store I Cell × List Bool => (live z.1,z.2)) e
      simpa only [step,live,rule,ite_eq_right eq,relabel] using a
  | trans _ _ a b => exact a.trans b
  | mono _ e a => exact a.mono e

end Seek

namespace Block
open Seek (test live)
variable (P : Block I) (i : I)
def seek : Block I where
  Aux := P.Aux
  PC := Seek.PC P.PC
  rule := Seek.rule (.inl i) P.rule P.start P.done
  start := test
  done := none
  stopped := fun _ => rfl

def Hunt (m s : Store I Cell) (bs : List Bool) (n : ℕ) :=
  Runs (seek P i).rule (seek P i).start (BitTape.Block.fill P.Aux m)
    (seek P i).start (BitTape.Block.fill P.Aux s) bs n

variable {P i} {m s v : Store I Cell} {bs cs : List Bool} {n k : ℕ}
theorem Exec.hunt (h : P.Exec m s bs n) (ne : m i = []) :
    P.Hunt i m s bs (n+2) := by
  let R := Seek.rule (.inl i) P.rule P.start P.done
  have a : Runs R test (BitTape.Block.fill P.Aux m) (live P.start) (BitTape.Block.fill P.Aux m) [] 1 := by
    apply Runs.single false
    simp only [step,R,test,Seek.rule,peek,BitTape.Block.fill,ne]
    rfl
  have b : Runs R (live P.done) (BitTape.Block.fill P.Aux s) test (BitTape.Block.fill P.Aux s) [] 1 := by
    apply Runs.single false
    simp only [step,R,live,Seek.rule,ite_true]
    rfl
  have r := (a.trans (Seek.lift _ P.start P.stopped h)).trans b
  rw [List.append_nil,List.nil_append] at r
  exact r.mono (by omega)

theorem Hunt.trans (a : P.Hunt i m s bs n) (b : P.Hunt i s v cs k) :
    P.Hunt i m v (bs++cs) (n+k) := Runs.trans a b

theorem Hunt.mono (h : P.Hunt i m s bs n) (e : n≤k) :
    P.Hunt i m s bs k := Runs.mono h e

theorem Hunt.exit (h : P.Hunt i m s bs n) (stop : s i≠[]) :
    (P.seek i).Exec m s bs (n+1) := by
  have t : (s i).head?.isSome=true := by cases e : s i <;> first | rfl | exact (stop e).elim
  have a : Runs (Seek.rule (.inl i) P.rule P.start P.done)
      test (BitTape.Block.fill P.Aux s) none (BitTape.Block.fill P.Aux s) [] 1 := by
    apply Runs.single false
    simp only [step,test,Seek.rule,peek,BitTape.Block.fill,t,ite_true]
    rfl
  have r := Runs.trans h a
  rw [List.append_nil] at r
  exact r

theorem seek_stop (P : Block I) (i : I) (s : Store I Cell) (h : s i≠[]) :
    (P.seek i).Exec s s [] 1 := Hunt.exit (P:=P) (Runs.refl _ _) h

theorem Exec.seek_step (h : P.Exec m s bs n) (ne : m i=[])
    (rest : (P.seek i).Exec s v cs k) :
    (P.seek i).Exec m v (bs++cs) (n+2+k) := Runs.trans (h.hunt ne) rest

end Block
end BitTape.Draw
#print axioms BitTape.Draw.Block.Exec.hunt
