module

public import BitYReconstructLiftStep

@[expose] public section

/-! A bounded Hensel iteration. The next state is obtained once from
the lift receipt and passed by reference to the next iteration. -/
namespace BitYReconstruct
open BitXCode BitYCost
open BitPublicLiftClock (State liftRun iterateRun)
open LiteralPublicOrder (Word)

set_option maxRecDepth 22000
set_option maxHeartbeats 8500000

def iterateAfter : T :=
  let old := T.outer
  let A := T.fst (.snd (.snd old))
  let later := T.app (.snd old) (.mk (pred (.fst (.fst old))) (.fst .arg))
  .app (.lam billThree) (.mk later (.mk (.snd .arg) (suc A)))

def iterateLoop : T :=
  let A := T.fst .outer
  let low := T.fst (.snd .outer)
  let w := T.fst (.snd (.snd .outer))
  let c := T.snd (.snd (.snd .outer))
  .branch (.fst .arg) (.mk (.snd .arg) (suc A))
    (.app (.lam iterateAfter) (liftCode A low w c (.snd .arg)))

def iterateCode (M L W C I S : T) :=
  T.app (.mk (.literal iterateLoop) (.mk M (.mk L (.mk W C)))) (.mk I S)

def iterateEnv (A : ℕ) (low w c : Word) (t : ℕ) (s : State) :=
  push (.pair (num t) (stateTree s)) iterateLoop
    (.pair (num A) (.pair (wordTree low) (.pair (wordTree w) (wordTree c))))

def iterateWork (B : ℕ) := liftBilling B+240*B+300

theorem iterate_count_le_bill (A : ℕ) (low w c : Word) (t : ℕ) (s : State) :
    t+1≤(iterateRun A low w c t s).2 := by
  induction t generalizing s with
  | zero => exact Nat.succ_le_succ (Nat.zero_le _)
  | succ t ih =>
    have h := ih (liftRun A low w c s).1
    change t+1+1≤(liftRun A low w c s).2+(iterateRun A low w c t (liftRun A low w c s).1).2+(A+1)
    omega

theorem iterate_after_counted (A B : ℕ) (low w c : Word) (t : ℕ) (s : State)
    (fit : (iterateRun A low w c (t+1) s).2.size≤B)
    (next : Within iterateLoop (iterateEnv A low w c t (liftRun A low w c s).1)
      (runTree stateTree (iterateRun A low w c t (liftRun A low w c s).1))
      (iterateWork B*(iterateRun A low w c t (liftRun A low w c s).1).2)) :
    Within iterateAfter (push (runTree stateTree (liftRun A low w c s)) iterateAfter (iterateEnv A low w c (t+1) s))
      (runTree stateTree (iterateRun A low w c (t+1) s))
      (iterateWork B*(iterateRun A low w c t (liftRun A low w c s).1).2+200*B+200) := by
  let first := liftRun A low w c s
  let later := iterateRun A low w c t first.1
  let e := push (runTree stateTree first) iterateAfter (iterateEnv A low w c (t+1) s)
  have cap {f : ℕ} (h : f≤first.2+later.2+(A+1)) : f.size≤B := (Nat.size_le_size h).trans fit
  have count : t+1≤later.2 := iterate_count_le_bill A low w c t first.1
  have A' : Within (.fst (.snd (.snd .outer))) e (num A) 6 := Within.outer.right.right.left
  have t' : Within (.fst (.fst .outer)) e (num (t+1)) 5 := Within.outer.left.left
  have s' : Within (.fst .arg) e (stateTree first.1) 3 := Within.arg.left
  have f' : Within (.snd .arg) e (num first.2) 3 := Within.arg.right
  have prev := (pred_apply t').mono (show _≤5+15*B+6 from by
    have u := cap (f:=t+1) (by omega); omega)
  rw [show t+1-1=t by omega] at prev
  change Within _ _ _ (iterateWork B*later.2) at next
  have tail := Within.app Within.outer.right (Within.mk prev s') next
  have base := suc_small A' (cap (f:=A) (by omega))
  have bill := bill_three (stateTree later.1) e (a:=first.2) (b:=later.2) (c:=A+1)
    (cap (by omega)) (cap (by omega)) (cap (by omega)) (cap (by omega))
  exact (Within.app Within.lam (Within.mk tail (Within.mk f' base)) bill).mono
    (show _ ≤ iterateWork B*later.2+200*B+200 from by omega)

theorem iterate_loop_counted (A B : ℕ) (low w c : Word) (t : ℕ) (s : State)
    (fit : (iterateRun A low w c t s).2.size≤B) :
    Within iterateLoop (iterateEnv A low w c t s) (runTree stateTree (iterateRun A low w c t s))
      (iterateWork B*(iterateRun A low w c t s).2) := by
  induction t generalizing s with
  | zero =>
    let e := iterateEnv A low w c 0 s
    have h : A.size≤B := (Nat.size_le_size (Nat.le_succ A)).trans fit
    have a : Within (.fst .outer) e (num A) 4 := Within.outer.left
    have state : Within (.snd .arg) e (stateTree s) 3 := Within.arg.right
    have cnt : Within (.fst .arg) e .nil 3 := by
      rw [←num_zero]
      exact Within.arg.left
    have out : Within iterateLoop e (runTree stateTree (s,A+1)) (15*B+20) :=
      (Within.no cnt (Within.mk state (suc_small a h))).mono (by omega)
    have l := Nat.le_mul_of_pos_right (iterateWork B) (show 0<A+1 by omega)
    have room : 15*B+20 ≤ iterateWork B := by unfold iterateWork; omega
    exact out.mono (show _ ≤ iterateWork B*(A+1) from by omega)
  | succ t ih =>
    let e := iterateEnv A low w c (t+1) s
    let first := liftRun A low w c s
    let later := iterateRun A low w c t first.1
    have cap {f : ℕ} (h : f≤first.2+later.2+(A+1)) : f.size≤B := (Nat.size_le_size h).trans fit
    have a : Within (.fst .outer) e (num A) 4 := Within.outer.left
    have low' : Within (.fst (.snd .outer)) e (wordTree low) 5 := Within.outer.right.left
    have w' : Within (.fst (.snd (.snd .outer))) e (wordTree w) 6 := Within.outer.right.right.left
    have c' : Within (.snd (.snd (.snd .outer))) e (wordTree c) 6 := Within.outer.right.right.right
    have s' : Within (.snd .arg) e (stateTree s) 3 := Within.arg.right
    have cnt : Within (.fst .arg) e (num (t+1)) 3 := Within.arg.left
    have lifted := lift_counted a low' w' c' s' (cap (f:=first.2) (by omega))
    have after := iterate_after_counted A B low w c t s fit
      (ih first.1 (cap (f:=later.2) (by omega)))
    change Within _ _ _ (4+5+6+6+3+liftBilling B*first.2+6) at lifted
    change Within _ _ _ (iterateWork B*later.2+200*B+200) at after
    have run := Within.positive (a:=.mk (.snd .arg) (suc (.fst .outer))) cnt (Nat.zero_lt_succ t)
      (Within.app Within.lam lifted after)
    have grow := Nat.mul_le_mul_right first.2 (show liftBilling B ≤ iterateWork B by unfold iterateWork; omega)
    have room := Nat.le_mul_of_pos_right (iterateWork B) (show 0<A+1 by omega)
    have q : 200*B+240 ≤ iterateWork B := by unfold iterateWork; omega
    have paid := q.trans room
    refine run.mono ?_
    change _ ≤ iterateWork B*(first.2+later.2+(A+1))
    rw [Nat.mul_add (iterateWork B) (first.2+later.2), Nat.mul_add (iterateWork B) first.2 later.2]
    omega

theorem iterate_counted {M L W C I S ρ : T} {A B i j k l m n t : ℕ} {low w c : Word} {s : State}
    (a : Within M ρ (num A) i) (low' : Within L ρ (wordTree low) j)
    (w' : Within W ρ (wordTree w) k) (c' : Within C ρ (wordTree c) l)
    (count : Within I ρ (num t) m) (state : Within S ρ (stateTree s) n)
    (fit : (iterateRun A low w c t s).2.size≤B) :
    Within (iterateCode M L W C I S) ρ (runTree stateTree (iterateRun A low w c t s))
      (i+j+k+l+m+n+iterateWork B*(iterateRun A low w c t s).2+7) := by
  exact (Within.app (Within.mk Within.literal (Within.mk a (Within.mk low' (Within.mk w' c'))))
    (Within.mk count state) (iterate_loop_counted A B low w c t s fit)).mono (by omega)

end BitYReconstruct

#print axioms BitYReconstruct.iterate_counted
