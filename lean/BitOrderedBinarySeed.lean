module

public import BitSparseSeedClock
public import BitCantorDenseCoefficients

@[expose] public section

/-! The binary seed has a specified coefficient order, executable
Frobenius tests and a bounds-checked polynomial representation. -/
namespace BitOrderedBinarySeed

open Polynomial
open SparseBitPolynomial (Word)
open scoped Polynomial

set_option maxHeartbeats 2000000
set_option maxRecDepth 11000

def run (d : ℕ) : Option Word × ℕ :=
  let low := BitSparseSeedClock.lowWords d
  let monic := BitSparseSeedClock.extend 1 low.1
  let selected := BitSparseSeedClock.search d monic.1
  (selected.1,low.2+monic.2+selected.2)

theorem run_value (d : ℕ) : (run d).1 = SparseBitSeed.search d (SparseBitSeed.candidates d) := by
  simp only [run, BitSparseSeedClock.search_value, BitSparseSeedClock.extend_value,
    BitSparseSeedClock.low_words_value, SparseBitSeed.candidates]

theorem run_bound (d : ℕ) : (run d).2≤2^d*(640*(d+1)^4) := by
  let ws := SparseBitSeed.lowWords d
  let count := 2^d
  have len : ws.length=count := SparseBitSeed.lowWords_length d
  have cn : 1≤count := Nat.one_le_pow _ _ (by decide)
  have short : ∀w∈ws,w.length≤d := fun _ h => (SparseBitSeed.lowWords_width h).le
  have low := (BitSparseSeedClock.low_words_slots d).trans (BitSparseCorePrice.low_word_slots d)
  have app := BitSparseSeedClock.extend_slots 1 ws d short
  rw [len] at app
  have search := BitSparseSeedClock.search_slots d (SparseBitSeed.candidates d) (fun _ h => h)
  rw [SparseBitSeed.candidate_length] at search
  have each : 8*(d+1)+(d+2)+600*(d+1)^4+2≤640*(d+1)^4 := by
    have wle : d+1≤(d+1)^4 := le_self_pow (by omega : 1≤d+1) (by decide : 4≠0)
    omega
  simp only [run,BitSparseSeedClock.low_words_value,BitSparseSeedClock.extend_value]
  change (BitSparseSeedClock.lowWords d).2+(BitSparseSeedClock.extend 1 ws).2+
    (BitSparseSeedClock.search d (SparseBitSeed.candidates d)).2≤_
  calc
    _ ≤ count*(8*(d+1))+(1+count*(d+2))+(1+count*(600*(d+1)^4)) := Nat.add_le_add (Nat.add_le_add low app) search
    _ ≤ count*(8*(d+1))+(count+count*(d+2))+(count+count*(600*(d+1)^4)) :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_right cn _) _) (Nat.add_le_add_right cn _)
    _ = count*(8*(d+1)+(d+2)+600*(d+1)^4+2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ each

def word (d : ℕ) : Word := ((run d).1).getD []

theorem word_value (d : ℕ) (pos : 0<d) : SparseBitPolynomial.value (word d) = (SparseFieldSeedSearch.picked d pos).f := by
  unfold word
  rw [run_value]
  have h := SparseBitSeed.tried d pos
  cases found : SparseBitSeed.search d (SparseBitSeed.candidates d) with
  | none => simp only [found,Option.map_none] at h; contradiction
  | some w => exact Option.some.inj (by simpa only [found,Option.map_some,Option.getD_some] using h)

def polynomial (w : Word) : (ZMod 2)[X] :=
  Polynomial.ofFinsupp ⟨(Finset.range w.length).filter (fun i => w.getD i 0≠0),
    (fun i => w.getD i 0), by
      intro i
      simp only [Finset.mem_filter,Finset.mem_range,and_iff_right_iff_imp]
      intro nz
      by_contra large
      exact nz (List.getD_eq_default w 0 (Nat.le_of_not_gt large))⟩

theorem polynomial_value (w : Word) : polynomial w = SparseBitPolynomial.value w := by
  ext i
  exact (SparseBitPolynomial.coeff_value w i).symm

def seed (d : ℕ) (pos : 0<d) : SparseSolverField.Seed d where
  f := polynomial (word d)
  monic := by rw [polynomial_value,word_value d pos]; exact (SparseFieldSeedSearch.picked d pos).monic
  irred := by rw [polynomial_value,word_value d pos]; exact (SparseFieldSeedSearch.picked d pos).irred
  exactDegree := by
    rw [polynomial_value,word_value d pos]
    exact (SparseFieldSeedSearch.picked d pos).exactDegree

end BitOrderedBinarySeed

set_option linter.hashCommand false in
#print axioms BitOrderedBinarySeed.run_bound
set_option linter.hashCommand false in
#print axioms BitOrderedBinarySeed.seed
