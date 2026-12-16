module

public import BitXCodeNat

@[expose] public section

/-! Uniform dependent elimination on the digit representation. The closure
captures the base and step once. Each nonzero argument evaluates the step
at its predecessor and at the one recursive result. -/
namespace BitXCode

set_option autoImplicit false
universe u

def natRecBody : T :=
  let initial := T.fst (.snd (.snd .outer))
  let step := T.fst .outer
  let previous := T.app predCode .arg
  .branch .arg initial (.app (.app step previous) (.app .self previous))

def natRecCode : T := .lam (.lam (.lam natRecBody))

theorem nat_rec {motive : ℕ → Sort u} (R : ∀ i, Rel (motive i)) (ρ : T) :
    Realizes (Arrow (R 0) (fun _ =>
      Arrow (Arrow RN (fun i => Arrow (R i) (fun _ => R (i+1)))) (fun _ =>
        Arrow RN R))) (@Nat.rec motive) natRecCode ρ := by
  apply Realizes.lam
  intro init x hx
  apply Realizes.lam
  intro step y hy
  apply Realizes.lam
  rintro n z rfl
  induction n with
  | zero =>
    refine ⟨x,?_,hx⟩
    rw [num_zero]
    exact .no .arg (Eval.left (Eval.right (Eval.right .outer)))
  | succ n ih =>
    obtain ⟨prev,eval,hprev⟩ := ih
    obtain ⟨g,applyStep,hg⟩ := hy n (num n) rfl
    obtain ⟨v,applyPrev,hv⟩ := hg (Nat.rec (motive:=motive) init step n) prev hprev
    refine ⟨v,?_,hv⟩
    have dec {c : T} : Eval (.app predCode .arg) (.pair (num (n+1)) c) (num n) := by
      simpa only [Nat.add_sub_cancel] using
        pred_eval (Eval.arg (x:=num (n+1)) (f:=c))
    exact Eval.positive .arg (Nat.succ_pos n)
      (applyPrev.run (applyStep.run (Eval.left .outer) dec) (.app .self dec eval))

end BitXCode

set_option linter.hashCommand false in
#print axioms BitXCode.nat_rec
