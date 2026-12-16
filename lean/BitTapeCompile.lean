module

public import BitTapePhysical

@[expose] public section

/-! A deterministic stack rule compiles to a two-phase finite controller.
On the second transition the finite control remembers just the commands
chosen on the first. The unused fair-bit suffix is preserved. -/
namespace BitTape
variable {I Γ Q : Type}

abbrev Control (I Γ Q : Type) := Q ⊕ (Q × (I → Cmd Γ))

def enter (q : Q) (m : Store I Γ) (p : ℕ) : State I Γ (Control I Γ Q) :=
  ⟨.inl q, mount m, p⟩

def compile [DecidableEq Q] (P : Rule I Γ Q) (done : Q) : Machine I Γ (Control I Γ Q) where
  stop
    | .inl q => decide (q = done)
    | .inr _ => false
  ask := fun _ _ => false
  table
    | .inl q, v, _ =>
      let z := P q v
      (.inr z, fun i => first (z.2 i))
    | .inr z, _, _ => (.inl z.1, fun i => second (z.2 i))

variable [DecidableEq Q] {P : Rule I Γ Q} {done : Q}

theorem twice {q : Q} (hne : q ≠ done) (m : Store I Γ) (p : ℕ) (w : Stream) :
    ((compile P done).next w)^[2] (enter q m p) =
      enter (step P q m).1 (step P q m).2 p := by
  rw [Function.iterate_succ_apply, Function.iterate_one]
  simp only [Machine.next,compile,enter,decide_eq_true_eq,hne,ite_false,heads_mount,
    Bool.false_eq_true,Bool.toNat_false,Nat.add_zero,step,mount]
  congr 1
  funext i
  exact local_step _ _

theorem Runs.toMachine {q r : Q} {m s : Store I Γ} {n : ℕ}
    (run : Runs P q m r s n) (st : Stopped P done) (p : ℕ) (w : Stream) :
    (compile P done).AtMost w (enter q m p) (enter r s p) (2*n) := by
  induction run with
  | refl => exact ⟨0,le_rfl,rfl⟩
  | @single q m r s eq =>
    by_cases h : q = done
    · subst q
      have self : step P done m = (done,m) := by rw [step,st]; rfl
      rw [self] at eq
      cases eq
      exact ⟨0,Nat.zero_le _,rfl⟩
    · exact ⟨2,le_rfl,by rw [twice h,eq]⟩
  | trans _ _ a b =>
    rw [Nat.mul_add]
    exact a.trans b
  | mono _ le a => exact a.mono (Nat.mul_le_mul_left _ le)

theorem Runs.halts {q : Q} {m s : Store I Γ} {n : ℕ}
    (run : Runs P q m done s n) (st : Stopped P done) (p : ℕ) (w : Stream) :
    (compile P done).Halts w (enter q m p) (enter done s p) (2*n) :=
  (run.toMachine st p w).halts (by simp [compile,enter])

omit [DecidableEq Q] in
theorem finite_control [Fintype I] [Fintype Γ] [Fintype Q] :
    Finite (Control I Γ Q) ∧ Finite (View I Γ) ∧ Finite (I → Motion Γ) := by
  classical
  exact ⟨inferInstance,inferInstance,inferInstance⟩

end BitTape
#print axioms BitTape.Runs.halts
#print axioms BitTape.finite_control
