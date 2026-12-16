module

public import BitTapeDraw

@[expose] public section

/-! Each fresh request is made on the first physical transition only.
The second transition carries out the remembered commands. -/
namespace BitTape.Draw
variable {I Γ Q : Type} [DecidableEq Q]

def compile (P : Rule I Γ Q) (done : Q) : Machine I Γ (Control I Γ Q) where
  stop
    | .inl q => decide (q = done)
    | .inr _ => false
  ask
    | .inl q, v => (P q v).1
    | .inr _, _ => false
  table
    | .inl q, v, b =>
      let t := (P q v).2 b
      (.inr t, fun i => first (t.2 i))
    | .inr z, _, _ => (.inl z.1, fun i => second (z.2 i))

variable {P : Rule I Γ Q} {done q r : Q} {m s : Store I Γ} {n : ℕ} {bs : List Bool}

theorem twice (hne : q ≠ done) (m : Store I Γ) (p : ℕ) (w : Stream) :
    let t := step P q m (w p)
    ((compile P done).next w)^[2] (enter q m p) =
      enter t.1 t.2.1 (p+t.2.2.length) := by
  rw [Function.iterate_succ_apply, Function.iterate_one]
  simp only [Machine.next,compile,enter,decide_eq_true_eq,hne,ite_false,heads_mount,
    Bool.false_eq_true,Bool.toNat_false,Nat.add_zero,step,mount]
  have e (b : Bool) : b.toNat=(if b then [w p] else []).length := by cases b <;> rfl
  rw [e]
  congr 1
  funext i
  exact local_step _ _

theorem Runs.toMachine (run : Runs P q m r s bs n) (st : Stopped P done)
    (p : ℕ) (w : Stream) (h : Covers w p bs) :
    (compile P done).AtMost w (enter q m p) (enter r s (p+bs.length)) (2*n) := by
  induction run generalizing p with
  | refl => exact ⟨0,le_rfl,rfl⟩
  | @single q m r s bs b eq =>
    by_cases e : q=done
    · subst q
      have self : step P done m b = (done,m,[]) := by rw [step,st]; rfl
      rw [self] at eq
      cases eq
      exact ⟨0,Nat.zero_le _,rfl⟩
    have hs : step P q m (w p) = (r,s,bs) := by
      have tr := congrArg (fun z => z.2.2) eq
      cases a : (P q (peek m)).1 with
      | false => simpa only [step,a,ite_false,Bool.false_eq_true] using eq
      | true =>
        simp only [step,a,ite_true] at tr
        rw [←tr] at h
        rw [h.1]
        exact eq
    exact ⟨2,le_rfl,by rw [twice e]; simp only [hs]⟩
  | trans _ _ a b =>
    rw [List.length_append,←Nat.add_assoc,Nat.mul_add]
    obtain ⟨ha,hb⟩ := covers_append.mp h
    exact (a _ ha).trans (b _ hb)
  | mono _ le a => exact (a p h).mono (Nat.mul_le_mul_left _ le)

theorem Runs.halts (run : Runs P q m done s bs n) (st : Stopped P done)
    (p : ℕ) (w : Stream) (h : Covers w p bs) :
    (compile P done).Halts w (enter q m p) (enter done s (p+bs.length)) (2*n) :=
  (run.toMachine st p w h).halts (by simp [compile,enter])

end BitTape.Draw
#print axioms BitTape.Draw.Runs.halts
