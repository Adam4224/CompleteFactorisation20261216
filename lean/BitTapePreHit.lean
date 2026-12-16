module

public import BitTapePreHitScan

@[expose] public section

/-! Success of the literal preliminary reader implies a first-node
success on the same input. No extraction from a cofactor is needed
to exhibit a proper divisor of the original integer. -/
namespace BitTape.PreHit
open SmallFactorStreamedTrials
open SmallFactorPreparation (power trialDivisor)
open SmallFactorBranch (Divisor)
open BitDirectJoinedPaidAttempt (pre)
open BitCantorBudgetedTrial (execute)
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 12000
variable {N k n : ℕ} {w t : List Bool}

open BitScreenArithmeticGenusPrefix (node run)
open BitDirectJoinedPaidAttempt (cutoff)
open SmallFactorDispatcher (Outcome)

def z (N : ℕ) := GuardedCantorRecognition.cutoff (cutoff N)
def trials (N : ℕ) := SmallPart.trials (GuardedCantorRecognition.cutoffBits (cutoff N)) N.size

theorem trials_eq (pos : 0<N) : trials N = PrintedSmallFactorPreliminary.trials N := by
  rw [trials,BitDirectJoinedPaidAttempt.cutoff_eq pos]
  rfl

def packet (N : ℕ) := tuple (digitInput N.size) 8
def hit (pos : 0<N) (big : 1<N) (w : List Bool) : Prop :=
  ∃ i<trials N, ∃ b t,packet N (w.drop (i*(8*N.size)))=some (b,t) ∧
    (execute N (z N) pos big b).isSome=true

variable (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
variable (pos : 0<N) (big : 1<N) {d : Divisor N}

theorem composite (d : Divisor N) : ¬N.Prime := by
  intro p
  rcases d.property with ⟨h,h',hp⟩
  rcases (Nat.dvd_prime p).mp hp with q|q <;> omega

theorem curves (big : 1<N) (comp : ¬N.Prime) (pow : power N=none)
    (div : trialDivisor N (z N)=none) :
    node rh grh execute N (cutoff N) N.size pos =
      transform (scan (packet N) (execute N (z N) pos big) (trials N) none)
        (fun a=>match a with | some e=>Outcome.divide e | none=>Outcome.exhausted big) := by
  unfold z at div
  rw [node,SmallFactorLiteralPrepare.prepare_eq,SmallFactorPreparation.prepare,
    dite_eq_right (by omega : N≠1),div]
  simp only [dite_eq_right comp,pow]
  rfl

theorem first_node (big : 1<N) (pow : power N=none)
    (div : trialDivisor N (z N)=none) (ok : pre rh grh N pos w=some (some d,t)) :
    ∃ e u,scan (packet N) (execute N (z N) pos big) (trials N) none w=some (some e,u) := by
  rw [pre,pow] at ok
  obtain ⟨h,hh⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have launch := curves rh grh pos big (composite d) pow div
  have root : run rh grh execute (cutoff N) N.size N N pos =
      thenRead (node rh grh execute N (cutoff N) N.size pos)
        (SmallFactorStreamedWalk.afterInput (run rh grh execute (cutoff N) N.size h)) := by
    conv => lhs;arg 6;rw [hh]
    rw [run,dite_eq_right (by omega : N≠1)]
  simp only [root,launch,transform,thenRead,ret] at ok
  cases s : scan (packet N) (execute N (z N) pos big) (trials N) none w with
  | none => simp only [s,reduceCtorEq] at ok
  | some v =>
    obtain ⟨a,u⟩ := v
    cases a with
    | some e => exact ⟨e,u,rfl⟩
    | none =>
      simp only [s,SmallFactorStreamedWalk.afterInput,ret,SmallPart.extract,
        PrintedSmallFactorPreliminary.firstDivisor,Option.some.injEq,Prod.mk.injEq,reduceCtorEq,
        false_and] at ok

theorem pre_success (big : 1<N) (ok : pre rh grh N pos w=some (some d,t)) :
    (power N).isSome=true ∨ (trialDivisor N (z N)).isSome=true ∨ hit pos big w := by
  cases pow : power N with
  | some _ => exact Or.inl rfl
  | none =>
    right
    cases div : trialDivisor N (z N) with
    | some _ => exact Or.inl rfl
    | none =>
      right
      obtain ⟨e,u,got⟩ := first_node rh grh pos big pow div ok
      obtain ⟨i,hi,b,v,read,test⟩ := scan_hit (tuple_fixed N.size 8) got
      exact ⟨i,hi,b,v,read,by rw [test];rfl⟩

end BitTape.PreHit
#print axioms BitTape.PreHit.first_node
#print axioms BitTape.PreHit.pre_success
