module

public import BitYCertifiedClass
public import BitYPacketStep
public import BitYProbeCountRetry
public import BitYSetupBase
public import BitYDelayCost

@[expose] public section

/-! The generated retry closure. Its default continuation eagerly computes
the remaining attempts, so the bound uses the full outer count. -/
namespace BitYClassRetry
open BitXCode BitYCost BitYSeedBuild BitYSparseCode BitYDelayed
open BitXCode (index)
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000

variable {ρ x f t u p q v w : T} {i j n k : ℕ}

noncomputable def fallback := (((T.arg.app T.nil.literal).lam.app (index 3)).app (T.arg.snd.lam.app (index 1)))
noncomputable def choose :=
  (((((((((optionRecCode.app (index 1)).app ((index 1).app (index 0)).lam).app (index 2)).lam.lam.lam.app
    (index 2)).app ((index 0).app YPrograms.code.Unit.unit)).app ((index 2).app (index 0)).lam).lam.lam.lam.app
    (T.arg.fst.lam.app (index 0))).app (index 1).lam).app fallback.lam)
noncomputable def once := choose.lam.app ((index 5).app (index 0))
noncomputable def stop := ((pairCode.app T.nil.literal).app (index 0)).lam.lam
noncomputable def step := (((((((BitYChoices.natCases.app (index 2)).app ((index 1).app YPrograms.code.Unit.unit)).app
    ((index 1).app (index 0)).lam).lam.lam.lam.app (index 1)).app stop.lam).app
    once.lam.lam.lam).app (index 0))
noncomputable def loop := (((BitYDelayed.call smaller).lam.lam.app (index 0)).app (step.lam.lam.lam.app (index 1)))
noncomputable def propose := ((((YPrograms.code.KalaiBinaryClassCursor.propose.app T.nil.literal).app T.nil.literal).app
    (index 1)).app (index 0))
noncomputable def outer := ((index 0).snd.snd.snd.snd.fst.lam.app (index 0))
theorem installed : YPrograms.code.KalaiBinaryClassCursor.accepted =
    curry 4 ((loop.lam.lam.app propose).app outer) := rfl

noncomputable def stepEnv (f ρ : T) (n : ℕ) (t : T) := push t step (push (num n) step.lam (push f step.lam.lam ρ))
noncomputable def empty (f ρ : T) := T.pair stop.right.right (push .nil stop.right (push .nil stop (stepEnv f ρ 0 .nil)))
noncomputable def again (f ρ : T) (n : ℕ) (t : T) :=
  T.pair once (push t once.lam (push (num n) once.lam.lam (stepEnv f ρ (n+1) t)))

theorem at_zero (f ρ : T) :
    Within step (stepEnv f ρ 0 .nil) (empty f ρ) 500 := by
  have c := within_eval% step at (stepEnv f ρ 0 .nil) using []
  exact c.mono (by decide)


theorem at_succ (f ρ t : T) (n : ℕ) :
    Within step (stepEnv f ρ (n+1) t) (again f ρ n t) (15*(n+1).size+500) := by
  have c := within_eval% step at (stepEnv f ρ (n+1) t) using [@BitYReaders.successor]
  exact c.mono (by omega)

theorem at_empty (f ρ x : T) : Call (empty f ρ) x (.pair .nil x) 50 := by
  apply Call.body
  have c := within_eval% stop.right.right at (T.pair x (empty f ρ)) using []
  exact c.mono (by decide)

theorem apply_known {g a o : T} {K : ℕ} (h : Call g a o K) :
    ∀ {p q ρ : T} {i j : ℕ}, Within p ρ g i → Within q ρ a j →
      Within (p.app q) ρ o (i+j+K+1) := fun {_ _ _ _ _} b c => h.run b c

theorem next {r z : T} (tryIt : Call f x (.pair u w) i) (opt : u=.nil ∨ ∃ a, u=.pair a .nil)
    (table : Call t .nil r j) (tail : Call r w z k) (ρ : T) :
    ∃ y, Call (again f ρ n t) x y (i+j+k+500) := by
  have a := @apply_known _ _ _ _ tryIt
  have b := @apply_known _ _ _ _ table
  have d := @apply_known _ _ _ _ tail
  rcases opt with rfl|⟨s,rfl⟩
  · have c := within_eval% once at (T.pair x (again f ρ n t)) using [a,b,d]
    exact ⟨_,Call.body (c.mono (by omega))⟩
  · have c := within_eval% once at (T.pair x (again f ρ n t)) using [a,b,d]
    exact ⟨_,Call.body (c.mono (by omega))⟩


open BitYDelayCost (head enter number closure)

noncomputable def handler (f ρ : T) := T.pair step.lam (push f step.lam.lam ρ)
noncomputable def table (f ρ cap : T) (n : ℕ) := delay smaller (num n) (handler f ρ) cap

noncomputable def cursor (f ρ cap : T) : ℕ → T
  | 0 => empty f ρ
  | n+1 => again f ρ n (table f ρ cap n)

theorem first (f ρ : T) (n : ℕ) :
    Call (handler f ρ) (num n) (.pair step (push (num n) step.lam (push f step.lam.lam ρ))) 1 :=
  Call.body .lam

theorem read (f ρ cap : T) (n : ℕ) :
    Call (table f ρ cap n) .nil (cursor f ρ cap n) (30*n.size+600) := by
  cases n with
  | zero =>
    exact (head (BitYDelayCost.stop smaller (handler f ρ) cap)
      (first f ρ 0) (Call.body (at_zero f ρ))).mono (by omega)
  | succ n =>
    exact (head (number n (handler f ρ) cap)
      (first f ρ (n+1)) (Call.body (at_succ f ρ _ n))).mono (by omega)

def Proposal (f : T) (K : ℕ) :=
  ∀ b : List Bool, ∃ u, ∃ w : List Bool, Call f (.bits b) (.pair u (.bits w)) K ∧
    (u=.nil ∨ ∃ a, u=.pair a .nil)

def fee (K n : ℕ) := n*(K+30*n.size+1100)+50

theorem counted {K : ℕ} (h : Proposal f K) (ρ cap : T) (n : ℕ) (b : List Bool) :
    ∃ y, Call (cursor f ρ cap n) (.bits b) y (fee K n) := by
  induction n generalizing b with
  | zero => exact ⟨_,(at_empty f ρ _).mono (by simp [fee])⟩
  | succ n ih =>
    obtain ⟨u,w,a,e⟩ := h b
    obtain ⟨z,r⟩ := ih w
    obtain ⟨y,p⟩ := next (n:=n) a e (read f ρ cap n) r ρ
    refine ⟨y,p.mono ?_⟩
    have d := Nat.size_le_size (show n ≤ n+1 by omega)
    have s := Nat.mul_le_mul_left n (show K+30*n.size+1100 ≤ K+30*(n+1).size+1100 by omega)
    unfold fee
    rw [Nat.succ_mul n (K+30*(n+1).size+1100)]
    omega


theorem make (a : Within (index 0) ρ (num n) i) (b : Within (index 1) ρ f j) :
    Within loop ρ (cursor f ρ (BitYDelayCost.closure smaller (num n) ρ) n) (i+j+30*n.size+650) := by
  have s : Within (step.lam.lam.lam.app (index 1)) ρ (handler f ρ) (1+j+1+1) :=
    Within.app .lam b .lam
  cases n with
  | zero =>
    exact (enter a s (BitYDelayCost.stop smaller (handler f ρ) _)
      (first f ρ 0) (Call.body (at_zero f ρ))).mono (by omega)
  | succ n =>
    exact (enter a s (number n (handler f ρ) _)
      (first f ρ (n+1)) (Call.body (at_succ f ρ _ n))).mono (by omega)

end
end BitYClassRetry
#print axioms BitYClassRetry.installed
#print axioms BitYClassRetry.counted
