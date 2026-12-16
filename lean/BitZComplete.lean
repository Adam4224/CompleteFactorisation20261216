module

public import BitZAlignment

@[expose] public section

/-! Complete prime output for every sufficiently padded word. The
padding is only a way of stating a fact about all possible fair paths.
It is independent of the implementation's decision to request a bit. -/
namespace BitZRecursive
open BitXHeap (Word)
open BitZFrame (nodeFee)
open BitZOutput (write output decode)
open RecursiveDovetailPrice (weight Answer)
open FairStoppedSuffix UniformRecursiveProgram
set_option maxHeartbeats 2400000

variable {p : Program} {e : ℕ}

def need (N : ℕ) := weight N * capacity N.size

theorem every_read {α : Type} {P : α → Prop} {r : Reader α}
    (h : Every P r) {w u : Word} {a : α} (eq : r.read w = some (a,u)) : P a := by
  induction r generalizing w with
  | done y =>
    simp only [Reader.read,Option.some.injEq,Prod.mk.injEq] at eq
    exact eq.1 ▸ (show P y from h)
  | draw l r il ir =>
    cases w with
    | nil => contradiction
    | cons b w =>
      cases b
      · exact il h.1 eq
      · exact ir h.2 eq

theorem factors (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (h : Certified p e) (N : ℕ) (large : 1 < N) (w : Word) (enough : need N ≤ w.length) :
    ∃ ps : List ℕ, (run p N w).written = some (write ps) ∧ decode (write ps) = some ps ∧
      ps.prod = N ∧ (∀ q ∈ ps, q.Prime) := by
  obtain ⟨a,read,out,_,_⟩ := aligned h N.size w (fun _ => false) large le_rfl enough
  have valid : Every (Valid N) (reader p N.size N) :=
    BitFactoringProgram.correct (BitZUnit.epoch p.batch) rh grh p.controller.power N large
  obtain ⟨t,eq,prod,primes⟩ := every_read valid read
  exact ⟨t.primes,out.trans (by rw [eq]; rfl),BitZOutput.read_write _,prod,primes⟩

theorem positive_run (p : Program) (N : ℕ) (w : Word) : 1 ≤ (run p N w).charge :=
  positive _ _ _ _ _ _

theorem exists_program (batch : BitXCode.T) :
    ∃ (p : Program) (e : ℕ), p.batch = batch ∧ Certified p e := by
  obtain ⟨a,clock⟩ := BitZScheduler.exists_controller
  obtain ⟨r,e,gate⟩ := BitZGate.uniform
  exact ⟨⟨a,batch,r⟩,e,rfl,clock,gate⟩

end BitZRecursive

set_option linter.hashCommand false in
#print axioms BitZRecursive.factors
set_option linter.hashCommand false in
#print axioms BitZRecursive.exists_program
