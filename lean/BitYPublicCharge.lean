module

public import BitYPublicMap

@[expose] public section

/-! Numeric accounting of trial outcomes. The comparison and remainder
bounds also cover an arbitrary reported global divisor, using the input
modulus as the width bound. -/
namespace BitYPublic
open BitXCode BitYCost
open NativePhysicalPrepared (Returned)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
open MainInternalChildLoop (Outcome)
open BitAuxiliaryPaidDrive (Pay)
open SmallFactorStreamedTrials (Input)
open BitAuxiliaryNumberSchedule (Schedule Frame)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open BitYSetup.Field (OutcomeR)
open BitYPre (indexed add_apply)
open BitYProbeCount (frame lambdas input_eq)
open BitXCode (index)
open BitPublicPaidPivot (queue scan)
open PrivateFactorSearchLoop (consReturned)

namespace Drive
open FifthRecursiveSourceTransaction (Result)
open AuxiliaryExecutedCounters (Calls)
open BitAuxiliaryPaidDrive (bill billedCandidate)
open BitAuxiliarySourceCursor (numericCharge)
open ReachedFloorCounterDraft (zeroCalls)
open BitYPre (lt_apply mod_apply)
open CommonField (flag)
variable {N tick raw alg cand i j : ℕ} {a b x y z ρ : T}

abbrev RResult (N : ℕ) : Rel (Result N Unit) := fun z =>
  more (more (RO RN z.attempt.globalDivisor) (more (RB z.attempt.invoked)
      (more (RB z.attempt.verified) (more (RB z.attempt.completedRow) (fun _ => True)))))
    (more (BitXCode.Erased _ z.next) (more (OutcomeR N RWord z.outcome) (fun _ => True)))
abbrev RCalls : Rel Calls := fun c =>
  more (RN c.raw) (more (RN c.algebraic) (more (RN c.candidates) (fun _ => True)))
abbrev ROut (N : ℕ) := RP RCalls (OutcomeR N RWord)
abbrev Out (N : ℕ) := Calls × Outcome N Word

def counts (x y z : T) := T.mk x (.mk y (.mk z (.literal .nil)))
def rep (c : Calls) := T.pair (num c.raw) (.pair (num c.algebraic) (.pair (num c.candidates) .nil))
theorem rep_ok (c : Calls) : RCalls c (rep c) := ⟨rfl,rfl,rfl,trivial⟩

def Small (c : Calls) (m : ℕ) := c.raw ≤ m ∧ c.algebraic ≤ m ∧ c.candidates ≤ m
theorem single (r : Result N Unit) : Small (numericCharge r) 1 := by
  unfold numericCharge
  refine ⟨le_rfl,?_,?_⟩ <;> simp only [flag] <;> split <;> decide

def proper (N : ℕ) : Option ℕ → Bool
  | none => false
  | some d => decide (1<d ∧ d<N ∧ d∣N)
theorem charge_eq (r : Result N Unit) : numericCharge r =
    ⟨1,flag (proper N r.attempt.globalDivisor || r.attempt.invoked),
      flag (proper N r.attempt.globalDivisor || r.attempt.verified)⟩ := by
  unfold numericCharge
  cases r.attempt.globalDivisor <;> rfl

def test (n d : T) : T := .branch d (.literal .nil)
  (.branch (.app (.app ltCode (.literal (num 1))) (.fst d)) (.literal .nil)
    (.branch (.app (.app ltCode (.fst d)) n) (.literal .nil)
      (.branch (.app (.app modCode n) (.fst d)) (.literal (.bit true)) (.literal .nil))))
def price (N : ℕ) := N.size*(159*N.size+192)+38*N.size+200

theorem test_ok {d : Option ℕ} (hd : RO RN d x) (hn : Within a ρ (num N) i)
    (h : Within b ρ x j) : Within (test a b) ρ (.bit (proper N d)) (2*i+4*j+price N) := by
  unfold price
  cases d with
  | none =>
    change x=.nil at hd
    subst x
    exact (h.no .literal).mono (by omega)
  | some d =>
    obtain ⟨_,rfl,rfl⟩ := hd
    have small := lt_apply (Within.literal (y:=num 1)) h.left
    have top := lt_apply h.left hn
    have div := mod_apply hn h.left
    have low : min (Nat.size 1) d.size ≤ 1 := min_le_left _ _
    have high := min_le_right d.size N.size
    have dv : BitYArithmetic.divCost N d ≤ N.size*(159*N.size+192) := by
      unfold BitYArithmetic.divCost
      gcongr
      exact min_le_left _ _
    by_cases h1 : 1<d
    · rw [decide_eq_true h1] at small
      by_cases h2 : d<N
      · rw [decide_eq_true h2] at top
        by_cases h3 : d∣N
        · rw [Nat.mod_eq_zero_of_dvd h3,num_zero] at div
          rw [proper,decide_eq_true (show 1<d ∧ d<N ∧ d∣N from ⟨h1,h2,h3⟩)]
          exact (h.yes (small.yes (top.yes (div.no .literal)))).mono (by omega)
        · rw [proper,decide_eq_false (show ¬(1<d ∧ d<N ∧ d∣N) from fun h => h3 h.2.2)]
          have pos := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero h3)
          exact (h.yes (small.yes (top.yes (div.positive pos .literal)))).mono (by omega)
      · rw [decide_eq_false h2] at top
        rw [proper,decide_eq_false (show ¬(1<d ∧ d<N ∧ d∣N) from fun h => h2 h.2.1)]
        exact (h.yes (small.yes (top.no .literal))).mono (by omega)
    · rw [decide_eq_false h1] at small
      rw [proper,decide_eq_false (show ¬(1<d ∧ d<N ∧ d∣N) from fun h => h1 h.1)]
      exact (h.yes (small.no .literal)).mono (by omega)

def either (p q : T) := T.branch p (.branch q (.literal (num 0)) (.literal (num 1))) (.literal (num 1))
theorem either_ok {p q : Bool} (h : Within a ρ (.bit p) i) (g : Within b ρ (.bit q) j) :
    Within (either a b) ρ (num (flag (p || q))) (i+j+3) := by
  cases p with
  | false =>
    cases q with
    | false => exact h.no (g.no .literal) |>.mono (by omega)
    | true => exact h.no (g.yes .literal) |>.mono (by omega)
  | true => exact (h.yes .literal).mono (by omega)

def charge (n r : T) : T :=
  let flag := test n (.fst (.fst r))
  counts (.literal (num 1)) (either flag (.fst (.snd (.fst r))))
    (either flag (.fst (.snd (.snd (.fst r)))))

theorem charge_ok {r : Result N Unit} (hr : RResult N r x) (hn : Within a ρ (num N) i)
    (h : Within b ρ x j) :
    Within (charge a b) ρ (rep (numericCharge r)) (4*i+10*j+2*price N+40) := by
  have f := test_ok hr.1.1 hn h.fst.fst
  have l := h.fst.snd.fst
  have c := h.fst.snd.snd.fst
  rw [show x.left.right.left = .bit r.attempt.invoked from hr.1.2.1] at l
  rw [show x.left.right.right.left = .bit r.attempt.verified from hr.1.2.2.1] at c
  rw [charge_eq]
  exact (Within.literal.mk ((either_ok f l).mk ((either_ok f c).mk Within.literal))).mono (by omega)

end Drive
end BitYPublic
#print axioms BitYPublic.Drive.charge_ok
