module

public import BitZSplit

@[expose] public section

/-! S. A single scheduler for all inputs runs arbitrary fixed batch
code. The splitter's recorded clock dominates the full slot, restart,
fallback and cleanup price on each word, including on a final miss. -/
namespace BitZScheduler
open BitXCode (T)
open BitXHeap BitZClock
open FairStoppedSuffix
open PrintedDovetailExecution (Return)
open UniformRecursiveProgram (splitter)
set_option maxHeartbeats 2200000

structure Controller where
  clock : T
  degree : ℕ
  power : ℕ

structure Certified (a : Controller) : Prop where
  generator : Works a.clock a.degree
  rounds : BitZRound.fits a.clock a.degree a.power

theorem exists_controller : ∃ a, Certified a := by
  obtain ⟨c,d,h⟩ := fixed
  obtain ⟨s,r⟩ := BitZRound.budget h
  exact ⟨⟨c,d,s⟩,h,r⟩

def demand (N : ℕ) := BitZSplit.need (N.size+1) 1

def execute (a : Controller) (p : T) (N : ℕ) (w : Word) (m : RAM) :=
  BitZSplit.run a.clock p a.degree N (N.size+1) 1 w m

noncomputable def model (a : Controller) (p : T) (N : ℕ) :=
  splitter (BitFactoringProgram.slots (BitZUnit.epoch p)) a.power N

theorem split {a : Controller} (cert : Certified a) (p : T) (N : ℕ)
    (w : Word) (m : RAM) (pos : 0 < N) (enough : demand N ≤ w.length) :
    let z := execute a p N w m
    ∃ x : Return N, (model a p N).read w = some (x,z.tail) ∧
      z.result = x.1.map Subtype.val ∧ z.charge ≤ x.2 ∧
      w.length ≤ z.tail.length + demand N :=
  BitZSplit.simulation cert.generator cert.rounds p N (N.size+1) 1 w m pos enough

theorem scheduler :
    ∃ a : Controller, Certified a ∧
    ∀ (p : T) (N : ℕ) (w : Word) (m : RAM), 0 < N → demand N ≤ w.length →
      let z := execute a p N w m
      ∃ x : Return N, (model a p N).read w = some (x,z.tail) ∧
        z.result = x.1.map Subtype.val ∧ z.charge ≤ x.2 ∧
        w.length ≤ z.tail.length + demand N := by
  obtain ⟨a,h⟩ := exists_controller
  exact ⟨a,h,split h⟩

end BitZScheduler

set_option linter.hashCommand false in
#print axioms BitZScheduler.scheduler
