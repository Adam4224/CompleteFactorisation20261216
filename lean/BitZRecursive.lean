module

public import BitZFrame
public import BitZOutput

@[expose] public section

/-! The factoring program. It runs the clock generator on demand,
tests the current input, divides by a verified answer, and runs both
children in order. Only the observation contains the written word,
the unused suffix and the accumulated bit charge. -/
namespace BitZRecursive
open BitXHeap
open BitXCode (T)
open BitZScheduler (Controller)
open BitZFrame (overhead expense test quotient nodeFee)
open BitZOutput (emit combine output)
open RecursiveDovetailPrice (weight Answer)
open FairStoppedSuffix
set_option maxHeartbeats 2400000

structure Program where
  controller : Controller
  batch : T
  gate : ℕ

structure Certified (p : Program) (e : ℕ) : Prop where
  clock : BitZScheduler.Certified p.controller
  gate : BitZGate.Certified p.gate e

structure Observation where
  written : Option Word
  tail : Word
  mem : RAM
  charge : ℕ

def pilot (p : Program) (b N : ℕ) (m : RAM) :=
  overhead p.gate b + expense p.gate N 0 m

def call (p : Program) (b : ℕ) : ℕ → ℕ → Word → RAM → Observation
  | 0,N,w,m =>
    ⟨if test p.gate N m then some (emit N) else none,w,(BitZGate.gate p.gate N 0 m).mem,
      pilot p b N m⟩
  | n+1,N,w,m =>
    let initial := BitZGate.gate p.gate N 0 m
    let t := pilot p b N m
    if test p.gate N m then ⟨some (emit N),w,initial.mem,t⟩
    else
      let a := BitZScheduler.execute p.controller p.batch N w initial.mem
      match a.result with
      | none => ⟨none,a.tail,a.mem,t+a.charge⟩
      | some k =>
        let right := quotient p.gate N k a.mem
        let spent := t + a.charge + expense p.gate N k a.mem
        let arith := BitZGate.gate p.gate N k a.mem
        let l := call p b n k a.tail arith.mem
        let r := call p b n right l.tail l.mem
        ⟨combine l.written r.written,r.tail,r.mem,spent+l.charge+r.charge⟩

def run (p : Program) (N : ℕ) (w : Word) :=
  call p N.size N.size N w (fun _ => false)

noncomputable def reader (p : Program) (n N : ℕ) :=
  RecursiveDovetailPrice.execute (BitZScheduler.model p.controller p.batch)
    BitFactoringProgram.gate n N

def capacity (b : ℕ) := ∑ i ∈ Finset.range (b+1), BitZSplit.need (i+1) 1

theorem demand_le {N b : ℕ} (h : N.size ≤ b) : BitZScheduler.demand N ≤ capacity b := by
  unfold BitZScheduler.demand capacity
  exact Finset.single_le_sum (f:=fun i => BitZSplit.need (i+1) 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

def Aligned (p : Program) (b e n N : ℕ) (w : Word) (z : Observation) :=
  ∃ a : Answer, (reader p n N).read w = some (a,z.tail) ∧ z.written = output a.1 ∧
    z.charge ≤ a.2 + weight N * nodeFee p.gate e b ∧
    w.length ≤ z.tail.length + weight N * capacity b

theorem positive (p : Program) (b n N : ℕ) (w : Word) (m : RAM) :
    1 ≤ (call p b n N w m).charge := by
  cases n with
  | zero =>
    change 1 ≤ pilot p b N m
    unfold pilot overhead
    omega
  | succ n =>
    rw [call]
    have pos : 1 ≤ pilot p b N m := by unfold pilot overhead; omega
    dsimp only
    split
    · exact pos
    · split <;> dsimp only <;> omega

end BitZRecursive
