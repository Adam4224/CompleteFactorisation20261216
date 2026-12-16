module

public import UniformRecursiveProgram

@[expose] public section

/-! Astra 6.2. Charge the primality test at every recursive vertex.
A successful split epoch is required only at composite vertices.
Prime leaves do not run any slot or trial division after the test. -/
namespace CompositeRecursivePrice
open FairStoppedSuffix FairStoppedSuffix.Reader PrintedDovetailRound PrintedDovetailExecution
open RecursiveDovetailPrice VerifiedFactorTree
theorem expected (split : Splitter) (gate : ℕ→ℕ) (original : ℕ) {B : ℝ} (positiveB : 0≤B)
    (gateBound : ∀N,1<N → N≤original → (gate N:ℝ)≤B)
    (one : ∀N,1<N → N≤original → NativeLiteralPrimeTest.test N=false → (gate N:ℝ)+(split N).mean cost≤B)
    (fuel N : ℕ) (lo : 1<N) (hi : N≤original) :
    (execute split gate fuel N).mean time≤(weight N:ℝ)*B := by
  have leaf (n : ℕ) (low : 1<n) (high : n≤original) : (gate n:ℝ)≤(weight n:ℝ)*B := by
    have bound:=gateBound n low high
    have w : (1:ℝ)≤weight n := by exact_mod_cast positive low
    linarith only [bound,mul_le_mul_of_nonneg_right w positiveB]
  induction fuel generalizing N with
  | zero => exact leaf N lo hi
  | succ t ih =>
    rw [execute]
    split
    · exact leaf N lo hi
    · rename_i notPrime
      have verdict : NativeLiteralPrimeTest.test N=false := Bool.eq_false_iff.mpr notPrime
      rw [mean_bind]
      have eq (s : Return N) :
          (match s.1 with
           | none=>Reader.done (none,gate N+s.2)
           | some d=>children (execute split gate t d.val) (execute split gate t (N/d.val)) (gate N+s.2)).mean time
          ≤ ((gate N:ℝ)+cost s)+((weight N:ℝ)-1)*B := by
        cases s.1 with
        | none =>
          have w : (1:ℝ)≤weight N := by exact_mod_cast positive lo
          simp only [mean,time,cost,Nat.cast_add]
          linarith only [mul_nonneg (sub_nonneg.mpr w) positiveB]
        | some d =>
          have divlarge:=(child_bounds d.property).1
          have bounds:=splits d
          have lc:=ih _ d.property.1 (d.property.2.1.le.trans hi)
          have rc:=ih _ divlarge ((Nat.div_le_self _ _).trans hi)
          rw [childPrice,bounds]
          simp only [Nat.cast_add,Nat.cast_one,cost]
          calc
            _ ≤ ((gate N:ℝ)+(s.2:ℝ)+(weight d.val:ℝ)*B)+(weight (N/d.val):ℝ)*B := add_le_add (add_le_add_right lc _) rc
            _ = _ := by ring
      apply (mean_mono (split N) eq).trans
      rw [mean_add,mean_add,mean_const,mean_const]
      nlinarith only [one N lo hi verdict]

theorem full_price (split : Splitter) (gate : ℕ→ℕ) {N : ℕ} (large : 1<N) {B : ℝ}
    (pos : 0≤B) (gateBound : ∀d,1<d → d≤N → (gate d:ℝ)≤B)
    (local_price : ∀d,1<d → d≤N → NativeLiteralPrimeTest.test d=false → (gate d:ℝ)+(split d).mean cost≤B) :
    (execute split gate N.size N).mean time≤(2*N.size:ℝ)*B := by
  apply (expected split gate N pos gateBound local_price N.size N large le_rfl).trans
  apply mul_le_mul_of_nonneg_right _ pos
  exact_mod_cast weight_bits N (by omega)


end CompositeRecursivePrice
set_option linter.hashCommand false in
#print axioms CompositeRecursivePrice.full_price
