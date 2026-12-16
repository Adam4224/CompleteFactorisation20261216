module

public import BitYPhase
public import BitYRate

@[expose] public section

/-! Time composition at the actual suffix. The continuation receives
no work obligation on preliminary wins or on inadmissible inputs. -/
noncomputable section
namespace BitYPhase
open BitXCode BitXHeap BitYCost BitYRate BitYVisits BitSeededFactor
open PrintedDovetailRound (Factor)
open Filter

variable {p q : T} {k N : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

def First (p : T) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) : Prop :=
  ∀ {N : ℕ} (pos : 0 < N) (k : ℕ) (w : Word),
    Executes p N k w (BitDirectJoinedPaidAttempt.pre rh grh N pos w)

def Second (q : T) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) : Prop :=
  ∀ {N : ℕ} (pos : 0 < N) (k : ℕ) (w : Word),
    Executes q N k w (BitXUncut.rough k N rh grh pos w)

/-- The cost of the second phase is included only on the continuing exit. -/
def rest (q : T) (N k : ℕ) : Phase N → ℕ
  | some (none,t) => time q N k t
  | _ => 0

theorem joined (first : First p rh grh) (second : Second q rh grh)
    (pos : 0 < N) (k : ℕ) (w : Word) :
    Within (join p q) (root p N k w).left (summary (BitXUncut.run k N rh grh w))
      (time p N k w + rest q N k (BitDirectJoinedPaidAttempt.pre rh grh N pos w) + 46) := by
  have h := first pos k w
  rw [BitXUncut.run,dite_eq_left pos]
  cases seen : BitDirectJoinedPaidAttempt.pre rh grh N pos w with
  | none =>
    rw [seen] at h
    exact (bypass (o:=none) pos h (fun _ e => by cases e)).mono (by omega)
  | some x =>
    obtain ⟨a,t⟩ := x
    rw [seen] at h
    cases a with
    | some d => exact (bypass (o:=some (some d,t)) pos h (fun _ e => by cases e)).mono (by omega)
    | none => exact continue_on pos h (second pos k t)

theorem correct (first : First p rh grh) (second : Second q rh grh) :
    Correct (join p q) rh grh := by
  intro k N w
  cases N with
  | zero =>
    rw [BitXUncut.run,dite_eq_right (by omega)]
    exact (zero p q k w).value
  | succ n => exact (joined first second (Nat.succ_pos n) k w).value

def InitialCost (p : T) (k : ℕ) : Prop :=
  ∃ A m : ℕ, ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N = false →
    ∀ w : Word, time p N k w ≤ A*(1+N.size)^m*(1+h k N)

def ContinuingCost (q : T) (k : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) : Prop :=
  ∃ A m : ℕ, ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N = false →
    BitInput.admissible N → ∀ pos : 0 < N, ∃ D : ℕ,
      ∀ (w t z : Word) (d : Factor N), D ≤ w.length →
        BitDirectJoinedPaidAttempt.pre rh grh N pos w = some (none,t) →
        BitXUncut.rough k N rh grh pos t = some (some d,z) →
        time q N k t ≤ A*(1+N.size)^m*(1+h k N)

private theorem combine (A B m n s r : ℕ) :
    A*(1+s)^m*(1+r) + B*(1+s)^n*(1+r) + 46 ≤
      (A+B+46)*(1+s)^(m+n)*(1+r) := by
  simp only [Nat.add_mul]
  apply Nat.add_le_add
  · apply Nat.add_le_add <;> apply Nat.mul_le_mul_right <;> apply Nat.mul_le_mul_left <;>
      apply Nat.pow_le_pow_right <;> omega
  · exact (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by omega))

theorem rate (first : First p rh grh) (second : Second q rh grh)
    (initial : InitialCost p k) (continued : ContinuingCost q k rh grh) :
    Rate (join p q) k rh grh := by
  obtain ⟨A,m,start⟩ := initial
  obtain ⟨B,n,finish⟩ := continued
  refine ⟨A+B+46,m+n,?_⟩
  filter_upwards [start,finish,eventually_gt_atTop (0:ℕ)] with N a b pos
  intro test
  have tail : ∃ D : ℕ, ∀ w : Word, D ≤ w.length → Wins k N rh grh w →
      rest q N k (BitDirectJoinedPaidAttempt.pre rh grh N pos w) ≤ B*(1+N.size)^n*(1+h k N) := by
    by_cases good : BitInput.admissible N
    · obtain ⟨D,bound⟩ := b test good pos
      refine ⟨D,?_⟩
      rintro w long ⟨d,z,win,_⟩
      rw [BitXUncut.run,dite_eq_left pos] at win
      cases seen : BitDirectJoinedPaidAttempt.pre rh grh N pos w with
      | none => exact Nat.zero_le _
      | some x =>
        obtain ⟨c,t⟩ := x
        cases c with
        | some => exact Nat.zero_le _
        | none =>
          rw [seen] at win
          exact bound w t z d long seen win
    · refine ⟨0,?_⟩
      rintro w _ ⟨d,t,_,credit⟩
      obtain ⟨_,win⟩ := credit.resolve_left good
      rw [win]
      exact Nat.zero_le _
  obtain ⟨D,r⟩ := tail
  refine ⟨D,fun w long win => ?_⟩
  have cost := visits_le (joined first second pos k w)
  exact cost.trans ((Nat.add_le_add (Nat.add_le_add (a test w) (r w long win)) le_rfl).trans
    (combine A B m n N.size (h k N)))

end BitYPhase

#print axioms BitYPhase.correct
#print axioms BitYPhase.rate
