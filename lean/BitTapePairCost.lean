module

public import BitTapePair
public import BitZGatePrice

@[expose] public section

namespace BitTape.Pair
open BitYFeasible (Small)
set_option maxHeartbeats 1400000

theorem price_small {S : Type} {w N k n a b : S → ℕ}
    (x : Small w (fun s => (N s).size)) (y : Small w (fun s => (BitYBatch.pack (k s) 0).size))
    (steps : Small w n) (u : Small w (fun s => (a s).size)) (v : Small w (fun s => (b s).size)) :
    Small w (fun s => cost (N s) (k s) (n s) (a s) (b s)) := by
  have start := (Small.const 12).mul (((x.add y).add (.const 1)).pow 2)
  have maxHeap := (x.add y).add steps
  have price := (Small.const 100).mul ((maxHeap.add (.const 2)).pow 2)
  have run := (start.add (steps.mul (price.add (.const 1)))).add (.const 5)
  have decode := (((u.add v).add (.const 1)).mul ((Small.const 20).mul price)).add steps
  exact ((((Small.const 2).mul y).add (.const 1)).add (.const 1)).add
    ((run.add (.const 1)).add decode)

def gate := block BitZGate.code

def gatePrice (N k : ℕ) := cost N k (BitZGate.fuel BitZGate.code N k (BitZGate.visits N k))
  (NativeLiteralPrimeTest.test N).toNat (N/k)

theorem gate_exec (N k : ℕ) :
    gate.Exec (input N k) (output N (NativeLiteralPrimeTest.test N).toNat (N/k)) (gatePrice N k) :=
  exec (BitZGate.counted N k)

theorem gate_small : Small BitZGate.len (fun s => gatePrice s.N s.k) := by
  have a : Small BitZGate.len (fun s => (NativeLiteralPrimeTest.test s.N).toNat.size) :=
    (Small.const 1).mono fun s => by cases NativeLiteralPrimeTest.test s.N <;> decide
  have b : Small BitZGate.len (fun s => (s.N/s.k).size) :=
    Small.scale.mono fun s => Nat.size_le_size (Nat.div_le_self _ _)
  exact price_small (N:=BitZGate.Args.N) (k:=BitZGate.Args.k)
    (a:=fun s => (NativeLiteralPrimeTest.test s.N).toNat) (b:=fun s => s.N/s.k)
    Small.scale BitZGate.input BitZGate.steps_bound a b

end BitTape.Pair
#print axioms BitTape.Pair.gate_exec
#print axioms BitTape.Pair.gate_small
