module

public import FastEllipticSchedule
public import FastEllipticMergedReport
public import SmallFactorAdaptivePrice

@[expose] public section

/-! Astra 6.2. Connect the actual fast bit block to the shared checked
factor-tree dispatcher on each clean residual. -/
noncomputable section
namespace FastEllipticDispatch
open FastEllipticBranch FastEllipticSchedule FastEllipticPublished
open SmallFactorDispatcher SmallFactorPreparation SmallFactorTreePrice GuardedCantorArithmetic
open Finset Real
open scoped Classical
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

abbrev Block (B y L a : ℕ) := BranchTape a (B^4) (trials a y L)

instance inhabitedBlock (B y L a : ℕ) : Nonempty (Block B y L a) := by
  let zeroBlock : FastEllipticBits.Blocks (2^a.size) (B^4) := fun _ => ⟨0,by positivity⟩
  exact ⟨fun _ => (zeroBlock,zeroBlock,zeroBlock)⟩

def eligible (base y a : ℕ) : Prop :=
  SmallPart.Rough base a ∧ ∀ p : ℕ,p.Prime → p∣a → p≤y → ¬NumericalPrimeBands.bad p

theorem inherits {base y a b : ℕ} (h : eligible base y a) (dvd : b∣a) : eligible base y b :=
  ⟨fun p hp py pd => h.1 p hp py (pd.trans dvd),fun p hp pd py => h.2 p hp (pd.trans dvd) py⟩

theorem residualEligible {base y a : ℕ} (before : SmallPart.Tree a)
    (safe : SmallPart.safe base before)
    (good : ∀ p : ℕ,p.Prime → base<p → p∣a → p≤y → ¬NumericalPrimeBands.bad p) :
    eligible base y (SmallPart.extract base before).2 := by
  have rough := (SmallPart.completeIff base before).mpr safe
  exact ⟨rough,fun p pp pd py => good p pp
    (lt_of_not_ge (fun low => rough p (checkedPrime pp) low pd))
    (pd.trans (FastEllipticMergedReport.residualDvd base before)) py⟩

def fromAttempts {a : ℕ} (h : 1<a) (r : Option ℕ)
    (cert : ∀ d,r=some d → proper a d) : Outcome a := by
  cases r with
  | none => exact .exhausted h
  | some d => exact .divide ⟨d,cert d rfl⟩

private theorem fromAttemptsBadStop {a y : ℕ} (h : 1<a) (r : Option ℕ)
    (cert : ∀ d,r=some d → proper a d) :
    badStop y (fromAttempts h r cert) ↔ r=none ∧ ¬SmallPart.Rough y a := by
  cases r <;> simp [fromAttempts,badStop]

/-- Trial division through the base has already run. Preparation here
uses the same primality and perfect-power checks, without another sieve. -/
def next (primeTest : ℕ→Bool) (B y L a : ℕ) (pos : 0<a) (b : Block B y L a) : Outcome a :=
  match prepare a 0 pos with
  | .one h => .one h
  | .prime h => .prime h
  | .divide d => .divide d
  | .compress w => .compress w
  | .curves h _ =>
    letI : NeZero a := ⟨by omega⟩
    fromAttempts h (attempts a primeTest y (width y) (B^4) (trials a y L) b)
      (fun _ e => returnedFactor primeTest y (width y) (B^4) (trials a y L) b e)

private theorem secondPrime {a p : ℕ} {pos : 0<a} {h : 1<a} {comp : ¬a.Prime}
    (reached : prepare a 0 pos=.curves h comp) (pp : p.Prime) (pd : p∣a) :
    ∃q : ℕ,q.Prime ∧ p*q∣a ∧ p.Coprime q := by
  obtain ⟨_,notpower⟩ := curveInputs reached pp pd
  by_contra! no
  have all : ∀{q : ℕ},q.Prime → q∣a → q=p := by
    intro q qp qa
    by_contra ne
    have cop := (Nat.coprime_primes pp qp).mpr (Ne.symm ne)
    exact no q qp (cop.mul_dvd_of_dvd_of_dvd pd qa) cop
  have pw := Nat.eq_prime_pow_of_unique_prime_dvd pos.ne' all
  by_cases big : 2≤a.primeFactorsList.length
  · exact notpower _ big pw
  · have cases' : a.primeFactorsList.length=0 ∨ a.primeFactorsList.length=1 := by omega
    rcases cases' with k|k
    · rw [k,pow_zero] at pw
      omega
    · rw [k,pow_one] at pw
      exact comp (pw ▸ pp)

private theorem blockCard (B y L a : ℕ) :
    Fintype.card (Block B y L a) =
      (Fintype.card (FastEllipticBits.TripleTape (2^a.size) (B^4)))^(trials a y L) := by
  change Fintype.card (Fin (trials a y L) → FastEllipticBits.TripleTape (2^a.size) (B^4)) = _
  rw [Fintype.card_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

private theorem expToDyadic (L : ℕ) : exp (-128*(L:ℝ))≤1/((2^(128*L):ℕ):ℝ) := by
  have log2 : log 2≤1 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    exact h
  have scaled := mul_le_mul_of_nonneg_left log2 (show 0≤128*(L:ℝ) by positivity)
  have le : -128*(L:ℝ)≤-((128*L:ℕ):ℝ)*log 2 := by
    push_cast
    linarith only [scaled]
  have e := exp_le_exp.mpr le
  have rhs : exp (-((128*L:ℕ):ℝ)*log 2)=1/((2^(128*L):ℕ):ℝ) := by
    rw [neg_mul, exp_neg, exp_nat_mul, exp_log (by norm_num : (0:ℝ)<2), ←one_div, Nat.cast_pow, Nat.cast_ofNat]
  exact e.trans_eq rhs

private theorem dyadicOfFailure {a : ℕ} [NeZero a] (primeTest : ℕ→Bool) (B y L : ℕ)
    (fail : failureProbability a primeTest y (width y) (B^4) (trials a y L)≤exp (-128*(L:ℝ))) :
    2^(128*L)*Fintype.card (Failed a primeTest y (width y) (B^4) (trials a y L))≤
      Fintype.card (Block B y L a) := by
  unfold failureProbability at fail
  have shape : (Fintype.card (Block B y L a):ℝ) =
    (Fintype.card (FastEllipticBits.TripleTape (2^a.size) (B^4)):ℝ)^(trials a y L) := by
      rw [blockCard,Nat.cast_pow]
  rw [←shape] at fail
  have d : 0<(Fintype.card (Block B y L a):ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0<Fintype.card (Block B y L a))
  have e : 0<((2^(128*L):ℕ):ℝ) := by positivity
  have ineq := (div_le_div_iff₀ d e).mp (fail.trans (expToDyadic L))
  rw [one_mul,mul_comm (Fintype.card (Failed a primeTest y (width y) (B^4) (trials a y L)):ℝ)] at ineq
  exact_mod_cast ineq

private theorem zeroCount {T : Type*} [Fintype T] (P : T→Prop) (none : ∀t,¬P t) : count P=0 := by
  unfold count
  exact card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr (fun t ht => none t (mem_filter.mp ht).2))

private theorem countCard {T : Type*} [Fintype T] (P : T→Prop) :
    count P=Fintype.card {t : T // P t} := by rw [count,Fintype.card_subtype]

/-- On a clean residual, every actual failed branch containing a needed
factor is charged to the original confidence bound. -/
theorem localDyadic {c : ℝ} (c0 : 0<c) (published : PublishedTriples c) :
    ∃ P Y : ℕ, ∀ (base B y L a : ℕ) (pos : 0<a), P≤base → Y≤y → 0<B → eligible base y a →
      ∀ (primeTest : ℕ→Bool), (∀ r,primeTest r=decide r.Prime) →
      2^(128*L)*count (fun b : Block B y L a => badStop y (next primeTest B y L a pos b))≤
        Fintype.card (Block B y L a) := by
  obtain ⟨P,Y,price⟩ := cleanBranchFailure c0 published
  refine ⟨max P 3,Y,?_⟩
  intro base B y L a pos bP hy B0 clean primeTest correct
  have finish (no : ∀ b : Block B y L a,¬badStop y (next primeTest B y L a pos b)) :
      2^(128*L)*count (fun b : Block B y L a => badStop y (next primeTest B y L a pos b))≤
        Fintype.card (Block B y L a) := by
    have eq0 := zeroCount _ no
    rw [eq0,mul_zero]
    exact Nat.zero_le _
  cases step : prepare a 0 pos with
  | one h => exact finish (fun b => by simp only [next,step,badStop,not_false_eq_true])
  | prime h => exact finish (fun b => by simp only [next,step,badStop,not_false_eq_true])
  | divide d => exact finish (fun b => by simp only [next,step,badStop,not_false_eq_true])
  | compress w => exact finish (fun b => by simp only [next,step,badStop,not_false_eq_true])
  | curves gt comp =>
    letI : NeZero a := ⟨pos.ne'⟩
    by_cases rough : SmallPart.Rough y a
    · have empty : ∀ b : Block B y L a,¬badStop y (next primeTest B y L a pos b) := by
        intro b
        simp only [next,step,fromAttemptsBadStop,rough,not_true, and_false,not_false_eq_true]
      exact finish empty
    · unfold SmallPart.Rough at rough
      push_neg at rough
      obtain ⟨p,pr,py,pa⟩ := rough
      have pp := ordinaryPrime pr
      obtain ⟨q,qp,div,cop⟩ := secondPrime step pp pa
      have pb : base<p := lt_of_not_ge (fun hp => clean.1 p pr hp pa)
      have qb : base<q := lt_of_not_ge (fun hq => clean.1 q (checkedPrime qp) hq ((dvd_mul_left q p).trans div))
      letI : NeZero p := ⟨pp.ne_zero⟩
      letI : Fact p.Prime := ⟨pp⟩
      letI : NeZero q := ⟨qp.ne_zero⟩
      letI : Fact q.Prime := ⟨qp⟩
      have pP : P≤p := (le_max_left P 3).trans (bP.trans pb.le)
      have p3 : 3<p := (le_max_right P 3).trans_lt (bP.trans_lt pb)
      have q3 : 3<q := (le_max_right P 3).trans_lt (bP.trans_lt qb)
      have no : ¬ SmallPart.Rough y a := fun h => h p pr py pa
      have budget := dyadicOfFailure primeTest B y L
        (price a p q y B L pP hy p3 q3 B0 py div cop (clean.2 p pp pa py) primeTest correct)
      have eq : (fun b : Block B y L a => badStop y (next primeTest B y L a pos b)) =
          (fun b => attempts a primeTest y (width y) (B^4) (trials a y L) b=none) := by
        funext b
        apply propext
        simp only [next,step,fromAttemptsBadStop,no,not_false_eq_true,and_true]
      rw [eq,countCard]
      simp only [←Nat.card_eq_fintype_card] at budget ⊢
      exact budget

#print axioms localDyadic

end FastEllipticDispatch
end
