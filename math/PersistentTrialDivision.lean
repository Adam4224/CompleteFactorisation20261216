module

public import VerifiedFactorTree

@[expose] public section

/-! Astra 6.2. Persistent trial division checks successive integer
divisors. Suspending and resuming the scan gives exactly the same
first answer as one uninterrupted computation. -/
namespace PersistentTrialDivision
open KalaiCompositeHalving (proper)
open VerifiedFactorTree

def test (N d : ℕ) : Bool := decide (1<d ∧ d<N ∧ N%d=0)

theorem test_ok (N d : ℕ) : test N d=true ↔ proper N d := by
  simp only [test,decide_eq_true_eq,proper,Nat.dvd_iff_mod_eq_zero]

inductive Progress
  | searching (candidate : ℕ)
  | found (divisor : ℕ)
  deriving DecidableEq, Repr

def step (N : ℕ) : Progress→Progress
  | .found d => .found d
  | .searching d => if test N d then .found d else .searching (d+1)

def scan (N : ℕ) : ℕ→Progress→Progress
  | 0,s => s
  | k+1,s => scan N k (step N s)

@[simp] theorem hold (N fuel d : ℕ) : scan N fuel (.found d)=.found d := by
  induction fuel <;> simp_all [scan,step]

theorem resume (N a b : ℕ) (s : Progress) :
    scan N (a+b) s=scan N b (scan N a s) := by
  induction a generalizing s with
  | zero => simp [scan]
  | succ a ih => simpa [Nat.succ_add,scan] using ih (step N s)

theorem result (N fuel d : ℕ) :
    match scan N fuel (.searching d) with
    | .found t => proper N t ∧ d≤t ∧ t<d+fuel
    | .searching t => t=d+fuel ∧ ∀ a,d≤a → a<t → ¬proper N a := by
  induction fuel generalizing d with
  | zero => simp [scan]; omega
  | succ k ih =>
    cases chk : test N d with
    | true =>
      simp only [scan,step,chk,if_true,hold]
      exact ⟨(test_ok _ _).mp chk,by omega,by omega⟩
    | false =>
      simp only [scan,step,chk,Bool.false_eq_true,if_false]
      have prev := ih (d+1)
      cases eq : scan N k (.searching (d+1)) with
      | found t => rw [eq] at prev;exact ⟨prev.1,by omega,by omega⟩
      | searching t =>
        rw [eq] at prev
        refine ⟨by omega,?_⟩
        intro a ha ht
        rcases Nat.eq_or_lt_of_le ha with rfl|lt
        · intro good
          simpa [chk] using (test_ok N d).mpr good
        · exact prev.2 _ lt ht

theorem completes {N : ℕ} (nontrivial : 1<N) (comp : ¬N.Prime) {fuel : ℕ}
    (enough : N≤fuel+2) :
    ∃ d,scan N fuel (.searching 2)=.found d ∧ proper N d := by
  obtain ⟨p,hp,two,small⟩ := Nat.exists_dvd_of_not_prime2 nontrivial comp
  have ok := result N fuel 2
  cases e : scan N fuel (.searching 2) with
  | found d => rw [e] at ok;exact ⟨d,rfl,ok.1⟩
  | searching a =>
    rw [e] at ok
    exact (ok.2 p two (by omega) ⟨two,small,hp⟩).elim

def request (_ : List Bool) (N : ℕ) : Option ℕ :=
  match scan N N (.searching 2) with
  | .searching _ => none
  | .found d => some d

theorem accepted {N : ℕ} (path : List Bool) (large : 1<N) (comp : ¬N.Prime) :
    ∃ d,certified request path N=some d := by
  obtain ⟨d,found,valid⟩ := completes large comp (fuel:=N) (by omega)
  letI : NeZero N := ⟨by omega⟩
  have ready : (PublicCanonicalFactor.check (N:=N) d).isSome := (PublicCanonicalFactor.check_some d).mpr valid
  have re : request path N=some d := by simp [request,found]
  unfold certified
  rw [dif_neg (by omega : N≠0),re,Option.bind_some]
  cases e : PublicCanonicalFactor.check (N:=N) d with
  | some x => exact ⟨x,rfl⟩
  | none => simp [e] at ready

/-- Every composite node has a concrete successful fallback.
The output multiset, multiplicities, and number of nodes are certified. -/
theorem factors (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {N : ℕ} (large : 1<N) :
    ∃ t, run request N=some t ∧ t.primes.prod=N ∧ (∀p∈t.primes,p.Prime) ∧
      t.nodes+1≤2*N.size := by
  obtain ⟨t,out⟩ := complete rh grh request (fun path _ le np=>accepted path le np) N.size [] N large le_rfl
  obtain ⟨i,ok⟩ := sound rh grh request N.size [] N out
  exact ⟨t,out,t.product.trans i,ok,i ▸ (t.bounded ok).2⟩

end PersistentTrialDivision
set_option linter.hashCommand false in
#print axioms PersistentTrialDivision.factors
