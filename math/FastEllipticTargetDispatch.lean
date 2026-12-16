module

public import FastEllipticDispatch
public import FastEllipticTargetBranch
import all FastEllipticDispatch

@[expose] public section

/-! Astra 6.2. The same prepared residual reads the same finite bit tape,
with the elliptic debit obtained using one published target population. -/
noncomputable section
namespace FastEllipticTargetDispatch
open FastEllipticDispatch FastEllipticPublished FastEllipticSchedule FastEllipticBranch
open FastEllipticTargetOnly SmallFactorDispatcher SmallFactorPreparation SmallFactorTreePrice
open GuardedCantorArithmetic Finset Real
open private fromAttemptsBadStop secondPrime dyadicOfFailure zeroCount countCard from FastEllipticDispatch
open scoped Classical
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
theorem localDyadic {c : ℝ} (c0 : 0<c) (source : TargetTriples c) :
    ∃ P Y : ℕ, ∀ (base B y L a : ℕ) (pos : 0<a), P≤base → Y≤y → 0<B → eligible base y a →
      ∀ (primeTest : ℕ→Bool), (∀ r,primeTest r=decide r.Prime) →
      2^(128*L)*count (fun b : Block B y L a => badStop y (FastEllipticDispatch.next primeTest B y L a pos b))≤
        Fintype.card (Block B y L a) := by
  obtain ⟨P,Y,price⟩ := FastEllipticTargetBranch.cleanBranchFailure c0 source
  refine ⟨max P 3,Y,?_⟩
  intro base B y L a pos bP hy B0 clean primeTest correct
  have finish (no : ∀ b : Block B y L a,¬badStop y (FastEllipticDispatch.next primeTest B y L a pos b)) :
      2^(128*L)*count (fun b : Block B y L a => badStop y (FastEllipticDispatch.next primeTest B y L a pos b))≤
        Fintype.card (Block B y L a) := by
    have eq0 := zeroCount _ no
    rw [eq0,mul_zero]
    exact Nat.zero_le _
  cases step : prepare a 0 pos with
  | one h => exact finish (fun b => by simp only [FastEllipticDispatch.next,step,badStop,not_false_eq_true])
  | prime h => exact finish (fun b => by simp only [FastEllipticDispatch.next,step,badStop,not_false_eq_true])
  | divide d => exact finish (fun b => by simp only [FastEllipticDispatch.next,step,badStop,not_false_eq_true])
  | compress w => exact finish (fun b => by simp only [FastEllipticDispatch.next,step,badStop,not_false_eq_true])
  | curves gt comp =>
    letI : NeZero a := ⟨pos.ne'⟩
    by_cases rough : SmallPart.Rough y a
    · have empty : ∀ b : Block B y L a,¬badStop y (FastEllipticDispatch.next primeTest B y L a pos b) := by
        intro b
        simp only [FastEllipticDispatch.next,step,fromAttemptsBadStop,rough,not_true, and_false,not_false_eq_true]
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
      have eq : (fun b : Block B y L a => badStop y (FastEllipticDispatch.next primeTest B y L a pos b)) =
          (fun b => attempts a primeTest y (width y) (B^4) (trials a y L) b=none) := by
        funext b
        apply propext
        simp only [FastEllipticDispatch.next,step,fromAttemptsBadStop,no,not_false_eq_true,and_true]
      rw [eq,countCard]
      simp only [←Nat.card_eq_fintype_card] at budget ⊢
      exact budget

end FastEllipticTargetDispatch
#print axioms FastEllipticTargetDispatch.localDyadic
