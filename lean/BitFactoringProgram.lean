module

public import CompositeRecursivePrice
public import NativePrimeClockRate

@[expose] public section

/-! Astra 6.2. One input-and-index algorithm supplies a finite fair computation
whose work nodes count bit operations. Restart costs are included in each
attempt. The outer program runs a fixed dovetail and a persistent trial search.
A deadline uses only its assigned share, even when an attempt cannot finish. -/
namespace BitFactoringProgram
open FairRestartDeadline FairStoppedSuffix FairStoppedSuffix.Reader
open PrintedDovetailRound PrintedDovetailExecution PrintedDovetailPrice
open FixedProgramDovetail RecursiveDovetailPrice UniformRecursiveProgram
open scoped BigOperators
abbrev Attempts := (N j : ℕ) → Epoch (Factor N)
variable (attempt : Attempts)

private theorem fail_le_one {α : Type*} (e : Epoch α) : e.fail≤1 := by
  induction e with
  | finish x => cases x <;> norm_num [Epoch.fail,miss]
  | work _ h => exact h
  | flip _ _ h g => simp only [Epoch.fail]; linarith

def slots (N : ℕ) := slot (attempt N)

def gate (N : ℕ) := NativePrimeInstructionClock.bitClock NativeLiteralPrimeTest.constant N

def program (s N : ℕ) : Reader Answer :=
  RecursiveDovetailPrice.execute (splitter (slots attempt) s) gate N.size N

theorem correct (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (s N : ℕ) (large : 1<N) :
    Every (Valid N) (program attempt s N) :=
  all_factors rh grh (slots attempt) s gate N.size N large le_rfl

noncomputable def smallInputs (s cutoff : ℕ) :=
  ∑ d ∈ Finset.range cutoff,(splitter (slots attempt) s d).mean cost

noncomputable def slotPrice (s j n : ℕ) (C : ℝ) :=
  8*C*2^j*(1+n+(j+exponent C):ℝ)^s*(1+∑' i,tail s i)

theorem slotMono (s j : ℕ) {n m : ℕ} (le : n≤m) {C : ℝ} (pos : 0≤C) :
    slotPrice s j n C≤slotPrice s j m C := by
  have tnn : 0≤∑' i,tail s i := tsum_nonneg (fun i=>by unfold tail;positivity)
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  exact add_le_add_left (add_le_add_right (Nat.cast_le.mpr le) 1) _

theorem price (s N j cutoff : ℕ) (large : 1<N) (posJ : 0<j) (C : ℝ) (cap : 1≤C)
    (each : ∀d,1<d → cutoff≤d → d≤N → NativeLiteralPrimeTest.test d=false →
      ∃q : ℝ,0<q ∧ q≤1-(attempt d j).fail ∧ ((attempt d j).ticks+1)/q≤C) :
    (program attempt s N).mean time ≤
      (2*N.size:ℝ)*((PhysicalRationalPrimeClock.perCandidate NativeLiteralPrimeTest.constant N:ℝ)+
        smallInputs attempt s cutoff+slotPrice s j N.size C) := by
  let G:=(PhysicalRationalPrimeClock.perCandidate NativeLiteralPrimeTest.constant N:ℝ)
  have gs (d : ℕ) (le : d≤N) : (gate d:ℝ)≤G := by
    apply Nat.cast_le.mpr
    apply (NativePrimeInstructionClock.bitClock_bound _ _).trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.size_le_size le) _) _)
  have tnn : 0≤∑' i,tail s i := tsum_nonneg (fun i=>by unfold tail;positivity)
  have Cnn:=zero_le_one.trans cap
  have sn : 0≤slotPrice s j N.size C := by unfold slotPrice;positivity
  have pn : 0≤smallInputs attempt s cutoff := Finset.sum_nonneg (fun _ _=>UniformRecursiveProgram.nonneg _)
  apply CompositeRecursivePrice.full_price _ _ large (add_nonneg (add_nonneg (Nat.cast_nonneg _) pn) sn)
  · intro d _ le
    exact (gs d le).trans ((le_add_of_nonneg_right pn).trans (le_add_of_nonneg_right sn))
  · intro d low le co
    by_cases past : cutoff≤d
    · obtain ⟨q,qp,h,r⟩:=each d low past le co
      have ok : (attempt d j).fail<1 := by linarith
      have paid : Epoch.price (attempt d j)≤((attempt d j).ticks+1)/q := by
        unfold Epoch.price
        exact div_le_div₀ (add_nonneg (Epoch.nonneg _).1 zero_le_one)
          (add_le_add_right (fail_le_one _) _) qp h
      have z:=(UniformRecursiveProgram.split_price (attempt d) s j posJ C cap ok (paid.trans r)).trans
        (slotMono s j (Nat.size_le_size le) Cnn)
      exact add_le_add ((gs d le).trans (le_add_of_nonneg_right pn)) z
    · have individual : (splitter (slots attempt) s d).mean cost≤smallInputs attempt s cutoff :=
        Finset.single_le_sum (f:=fun i=>(splitter (slots attempt) s i).mean cost)
          (fun _ _=>UniformRecursiveProgram.nonneg _) (Finset.mem_range.mpr (Nat.lt_of_not_ge past))
      exact (add_le_add (gs d le) individual).trans (le_add_of_nonneg_right sn)

end BitFactoringProgram
set_option linter.hashCommand false in
#print axioms BitFactoringProgram.price
