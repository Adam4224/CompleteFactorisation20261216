module

public import BitZGate

@[expose] public section

/-! Polynomial setup, execution, copying and cleanup for the two
deterministic calls at a recursive node. Only binary lengths enter
the exponent, even when the divisor is almost as large as N. -/
namespace BitZGate
open BitXHeap BitYFeasible
open BitYArithmetic (primePrice primePrice_bound divCost)
open BitYBatch (pack size_pack)
set_option maxHeartbeats 2400000

structure Args where
  N : ℕ
  k : ℕ
  bound : k ≤ N

def len (s : Args) := s.N.size

theorem digits : Small len (fun s => s.k.size) :=
  Small.scale.mono fun s => Nat.size_le_size s.bound

theorem input : Small len (fun s => (pack s.k 0).size) := by
  simp only [size_pack]
  exact (((Small.const 2).mul digits).add (.const _)).add (.const 2)

theorem steps_bound : Small len (fun s => fuel code s.N s.k (visits s.N s.k)) := by
  have n : Small len (fun s => s.N.size) := Small.scale
  have prime : Small len (fun s => primePrice s.N.size) :=
    ((Small.const _).mul ((n.add (.const 1)).pow 8)).mono (fun s => primePrice_bound s.N.size)
  have div : Small len (fun s => divCost s.N s.k) :=
    n.mul (((Small.const 159).mul (n.mono fun _ => min_le_left _ _)).add (.const 192))
  have base := (((Small.const (BitXCursor.Heap.mountOps code).length).add
    ((Small.const 9).mul n)).add ((Small.const 11).mul digits)).add (.const 15)
  have run : Small len (fun s => visits s.N s.k) :=
    (((((Small.const 2).add prime).add (.const 1)).add (.const 1)).add
      (((Small.const (2+3)).add div).add (.const 31))).add (.const 1)
  exact ((base.add (.const 12)).add (.const 8)).add (((Small.const 93).mul run).add (.const 6))

def cap (r N : ℕ) := (N.size+2)^r
def span (r N : ℕ) := 2*cap r N + 1

def gate (r N k : ℕ) (m : RAM) :=
  BitZClock.generate code (span r N) N (pack k 0) (cap r N) m

def Certified (r e : ℕ) := ∀ (N k : ℕ), k ≤ N → ∀ m,
    BitZClock.Generated (span r N) N (pack k 0) (cap r N) (NativeLiteralPrimeTest.test N).toNat
      (N/k) (gate r N k m) ∧ (gate r N k m).log.price 32 (span r N) ≤ (N.size+2)^e

theorem uniform : ∃ r e, Certified r e := by
  have n : Small len (fun s => s.N.size) := Small.scale
  obtain ⟨r,hr⟩ := (steps_bound.max (n.add input)).max (n.add (.const 1))
  have a : Small len (fun s => cap r s.N) := ⟨r,fun _ => le_rfl⟩
  have b : Small len (fun s => span r s.N) := ((Small.const 2).mul a).add (.const 1)
  obtain ⟨e,he⟩ := BitZClock.setup_price b n input a
  refine ⟨r,e,fun N k le m => ?_⟩
  have lim : max (max (fuel code N k (visits N k)) (N.size+(pack k 0).size))
      (N.size+1) ≤ cap r N := hr ⟨N,k,le⟩
  simp only [max_le_iff] at lim
  obtain ⟨t,h,l,o⟩ := lift (counted N k)
  have wide : N.size + (pack k 0).size + cap r N ≤ span r N := by unfold span; omega
  have fits : (NativeLiteralPrimeTest.test N).toNat.size + (N/k).size ≤ span r N := by
    have q := Nat.size_le_size (Nat.div_le_self N k)
    have small : (NativeLiteralPrimeTest.test N).toNat.size ≤ 1 := by
      cases NativeLiteralPrimeTest.test N <;> decide
    unfold span
    omega
  have correct := BitZClock.correct (h.weaken lim.1.1) l o wide fits m
  exact ⟨correct,correct.charge.trans (he ⟨N,k,le⟩)⟩

end BitZGate

set_option linter.hashCommand false in
#print axioms BitZGate.uniform
