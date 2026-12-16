module

public import BitYClockPack
public import BitYVisits

@[expose] public section

/-! One fixed program computes the two integer parameters for every
active input and every schedule. Its cost bound is uniform even when
the schedule index varies with the round. -/
namespace BitYParameters
open BitXCode BitYFeasible BitYCutoff BitYCost
open BitYBatch (pack)
set_option maxHeartbeats 2600000

structure Query where
  N : ℕ
  k : ℕ
  pos : 0 < N

def raw (N k : ℕ) := T.pair (num N) (num k)
noncomputable def params (N k : ℕ) :=
  T.pair (num (pack k (g k N))) (num (f k N))

def input (s : Query) := raw s.N s.k
def width (s : Query) := s.N.size+s.k

theorem size : Num input width Query.N := by
  exact ⟨Small.scale.mono (fun s => Nat.le_add_right _ _),
    Fast.left (y:=fun s => num s.k) Fast.input⟩

theorem index_bound : Small width Query.k := Small.scale.mono fun _ => Nat.le_add_left _ _

theorem index : Num input width Query.k := by
  exact Num.of_small index_bound (Fast.right (x:=fun s => num s.N) Fast.input)

theorem packed_index : Num input width (fun s => pack s.k (g s.k s.N)) :=
  packed index (batch index index_bound size Query.pos)

theorem timeout : Num input width (fun s => f s.k s.N) :=
  allowance index index_bound size Query.pos

theorem schedule :
    ∃ (p : T) (m : ℕ), ∀ (N k : ℕ), 0 < N →
      Within p (raw N k) (params N k) ((N.size+k+2)^m) ∧
      (pack k (g k N)).size + (f k N).size ≤ (N.size+k+2)^m := by
  obtain ⟨p,c,small,run⟩ := packed_index.fast.pair timeout.fast
  have fee := (((Small.const 1).add (.const 1)).add small).add (.const 1)
  obtain ⟨m,hm⟩ := fee.max (packed_index.width.add timeout.width)
  refine ⟨.app (.lam p) .env,m,fun N k pos => ?_⟩
  let s : Query := ⟨N,k,pos⟩
  exact ⟨(Within.app .lam .env (run s (.pair p (input s)))).mono
    ((le_max_left _ _).trans (hm s)),(le_max_right _ _).trans (hm s)⟩

/-- Summing the one-time generator charges for a whole round, including
indices that cannot finish a single full epoch before slot expiry. -/
theorem round :
    ∃ (p : T) (d : ℕ), ∀ (N m : ℕ), 0 < N →
      (∀ k ≤ m, ∃ i, BitXHeap.Tree.Counted p (raw N k) (params N k) i) ∧
      (∑ k ∈ Finset.range m, BitYVisits.visits p (raw N (k+1))) ≤
        2^m * (N.size+m+2)^d := by
  obtain ⟨p,d,h⟩ := schedule
  refine ⟨p,d,fun N m pos => ⟨fun k _ => ?_,?_⟩⟩
  · obtain ⟨i,_,run⟩ := (h N k pos).1
    exact ⟨i,run⟩
  calc
    _ ≤ ∑ _k ∈ Finset.range m, (N.size+m+2)^d := by
      apply Finset.sum_le_sum
      intro k hk
      have lt := Finset.mem_range.mp hk
      exact (BitYVisits.visits_le (h N (k+1) pos).1).trans
        (Nat.pow_le_pow_left (by omega) _)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_range,smul_eq_mul]
      exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

end BitYParameters
#print axioms BitYParameters.schedule
#print axioms BitYParameters.round
