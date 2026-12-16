module

public import BitYSlotMounted

@[expose] public section

/-! Uniform induction on the actual delayed table. The state allowance
can pay for work that occurs only on a launch or a successful screen.
The predecessor is only demanded by branches that resume. -/
namespace BitYSlotControl
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 4200000

abbrev Invariant := ℕ → T → T → T → T → ℕ → Prop

def charge (R W A n P : ℕ) := n*(A+30*W+38*R.size+1000)+P+38*R.size+700

def Continue (d g a p e cap : T) (R W A n : ℕ) (I : Invariant) :=
  let r := ctx zero (positive live) d g a p e
  ∀ b c f w P, I n b c f w P →
    ∃ v, Call (table zero (positive live) r cap n) .nil v (15*W+50) ∧
      Applies v b c f w (charge R W A n P+2)

structure Steps (d g a p e cap : T) (R W A : ℕ) (I : Invariant) : Prop where
  counters : ∀ n b c f w P, I n b c f w P → ∃ m, c.right.right.left=num m
  ending : ∀ n b c f w P, I n b c f w P → ∀ z, z = rowValue ∨ z = rawValue → Finish f z w P
  advance : ∀ n b c f w P, I (n+1) b c f w P → (n+1).size≤W →
    (∃ m, c.right.right.left=num m ∧ m<R) →
    Continue d g a p e cap R W A n I →
    ∃ v, Call (.pair live (reached live d g a p e cap n b c f)) w v
      (charge R W A n P + A + 15*W + 300)

variable {d g a p e cap ρ : T} {R W A n P : ℕ} {I : Invariant}

theorem run_mono {z u r b c f w : T} {B K : ℕ}
    (h : Run z u r cap n b c f w B) (le : B≤K) : Run z u r cap n b c f w K := by
  obtain ⟨v,y,i,j,t,b,h⟩ := h
  exact ⟨v,y,i,j,t,b,h.trans le⟩

theorem iterate (row : a.right.right.left=num R) (plan : Steps d g a p e cap R W A I)
    (n : ℕ) (fit : n.size≤W) {b c f w : T} (valid : I n b c f w P) :
    Run zero (positive live) (ctx zero (positive live) d g a p e) cap n b c f w (charge R W A n P) := by
  induction n generalizing b c f w P with
  | zero =>
    obtain ⟨m,s⟩ := plan.counters _ _ _ _ _ _ valid
    exact run_mono (branch_zero row s (plan.ending _ _ _ _ _ _ valid _ (by split <;> simp))) (by simp [charge])
  | succ n ih =>
    obtain ⟨m,s⟩ := plan.counters _ _ _ _ _ _ valid
    have fit' := (Nat.size_le_size (Nat.le_succ n)).trans fit
    have resume : Continue d g a p e cap R W A n I := by
      intro b c f w P h
      exact ⟨_,(table_cost _ _ _ _ n).mono (by omega),arguments (ih fit' h)⟩
    have action := fun (lt : m<R) => plan.advance _ _ _ _ _ _ valid fit ⟨m,s,lt⟩ resume
    have full : R ≤ m → Finish f rowValue w (charge R W A n P+A+15*W+300) := by
      intro _
      obtain ⟨v,y,i,j,q,l,t⟩ := plan.ending _ _ _ _ _ _ valid rowValue (Or.inl rfl)
      exact ⟨v,y,i,j,q,l,by unfold charge; omega⟩
    exact run_mono (branch_next row s full action) (by unfold charge; rw [Nat.succ_mul n (A+30*W+38*R.size+1000)]; omega)

def SlotPlan (ρ d g a p : T) (n R : ℕ) (w : T) (A P : ℕ) :=
  let e := startEnv ρ d g a p n
  ∃ I, Steps d g a p e (capture n e) R n.size A I ∧
    I n (num 0) (initial ρ) (.pair finish.lam ρ) w P

theorem entered {w : T} (row : a.right.right.left=num R) (h : SlotPlan ρ d g a p n R w A P) :
    Needed ρ d g a p n w (charge R n.size A n P) := by
  obtain ⟨I,plan,init⟩ := h
  exact iterate row plan n le_rfl init
end
end BitYSlotControl
#print axioms BitYSlotControl.entered
