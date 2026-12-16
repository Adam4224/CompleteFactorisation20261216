module

public import BitTapePrivateSourceTrampoline

@[expose] public section

/-! Deterministic receipts for a physical trampoline lap. -/
noncomputable section
namespace BitTape.Private.Source
open BitXCode (T num)
open BitYCost (Within Call)
open TreeIO (width state)
set_option maxHeartbeats 4200000
set_option maxRecDepth 28000

private def scheduled (x : T) := TreeIO.frame scheduleBody x .nil

theorem schedule_enter (key K : T) : Call scheduleCode (requestState key K) (.pair .nil .nil) 30 := by
  apply Call.body
  exact (Within.arg.left.no Within.literal).mono (by decide)

theorem schedule_kids (w K : T) : Call scheduleCode (childrenState w K) (.pair .nil .nil) 30 := by
  apply Call.body
  exact (Within.arg.left.yes (Within.arg.left.right.yes Within.literal)).mono (by decide)

theorem schedule_back (out K : T) : Call scheduleCode (returnState out K) (.pair .nil .nil) 30 := by
  apply Call.body
  exact (Within.arg.left.yes (Within.arg.left.right.yes Within.literal)).mono (by decide)

theorem schedule_trial (req K : T) {raw alg cand room : ℕ} (a : 0<raw) (b : 0<alg) (c : 0<cand) :
    Call scheduleCode (frameState (spec req raw alg cand room) K) (.pair req (.bit true)) 40 := by
  apply Call.body
  have u : Within .arg (scheduled (frameState (spec req raw alg cand room) K)) _ 2 := Within.arg
  have d := u.right.left
  have f := d.right
  exact (u.left.yes (u.left.right.no (f.left.positive a (f.right.left.positive b
    (f.right.right.left.positive c (d.left.mk Within.literal)))))).mono (by decide)

theorem schedule_end (req K : T) {raw alg cand room : ℕ} (done : raw=0 ∨ alg=0 ∨ cand=0) :
    Call scheduleCode (frameState (spec req raw alg cand room) K) (.pair .nil .nil) 40 := by
  apply Call.body
  have u : Within .arg (scheduled (frameState (spec req raw alg cand room) K)) _ 2 := Within.arg
  have d := u.right.left
  have r := d.right.left
  have a := d.right.right.left
  have c := d.right.right.right.left
  rcases raw with _|raw
  · rw [BitXCode.num_zero] at r
    exact (u.left.yes (u.left.right.no (r.no Within.literal))).mono (by decide)
  rcases alg with _|alg
  · rw [BitXCode.num_zero] at a
    exact (u.left.yes (u.left.right.no (r.positive (Nat.succ_pos _) (a.no Within.literal)))).mono (by decide)
  have zero : cand=0 := (done.resolve_left (Nat.succ_ne_zero _)).resolve_left (Nat.succ_ne_zero _)
  subst cand
  rw [BitXCode.num_zero] at c
  exact (u.left.yes (u.left.right.no (r.positive (Nat.succ_pos _) (a.positive (Nat.succ_pos _) (c.no Within.literal))))).mono
    (by decide)

def dispatchState (d K : T) := match d with
  | .nil => returnState failed K
  | .pair .nil _ => returnState (.pair (.tag 1) .nil) K
  | .pair (.pair a b) y => frameState (.pair (.pair a b) y) K

theorem enter_step {dispatch key o : T} {n : ℕ} (h : Call dispatch key o n) (K : T) :
    Call (enterCode dispatch) (.pair key K) (dispatchState o K) (n+30) := by
  apply Call.body
  let e := TreeIO.frame (enterBody dispatch) (.pair key K) .nil
  have z : Within .arg e (.pair key K) 2 := Within.arg
  have run := h.run Within.literal z.left
  cases o with
  | nil =>
    exact (Within.app Within.lam run (Within.arg.no (Within.mk Within.literal
      (Within.mk Within.literal Within.outer.left.right)))).mono (by omega)
  | pair a b =>
    cases a with
    | nil =>
      exact (Within.app Within.lam run (Within.arg.yes (Within.arg.left.no (Within.mk Within.literal
        (Within.mk Within.literal Within.outer.left.right))))).mono (by omega)
    | pair a c =>
      exact (Within.app Within.lam run (Within.arg.yes (Within.arg.left.yes (Within.mk Within.literal
        (Within.mk Within.arg Within.outer.left.right))))).mono (by omega)

def committing (D v s : T) := TreeIO.frame (commitBody D) (.pair v s) .nil

theorem commit_enter {D key o : T} {n : ℕ} (h : Call D key o n) (K : T) :
    Call (commitCode D) (.pair .nil (requestState key K)) (.pair (dispatchState o K) (.bit true)) (n+70) := by
  apply Call.body
  have u : Within .arg (committing D .nil (requestState key K)) _ 2 := Within.arg
  have go := (enter_step h K).run Within.literal u.right.right
  exact (u.right.left.no (go.mk Within.literal)).mono (by omega)

theorem commit_empty (D data K : T) :
    Call (commitCode D) (.pair .nil (frameState data K)) (.pair (returnState failed K) (.bit true)) 40 := by
  apply Call.body
  have u : Within .arg (committing D .nil (frameState data K)) _ 2 := Within.arg
  have out := Within.mk (Within.literal (y:=T.tag 3))
    (Within.mk (Within.literal (y:=failed)) u.right.right.right)
  exact (u.right.left.yes (u.right.left.right.no ((u.left.no out).mk Within.literal))).mono (by decide)

theorem commit_trial (D : T) {reply data K y : T} {n : ℕ} (active : reply≠.nil)
    (h : Call planCode (.pair reply (.pair data K)) y n) :
    Call (commitCode D) (.pair reply (frameState data K)) (.pair y (.bit true)) (n+45) := by
  apply Call.body
  have u : Within .arg (committing D reply (frameState data K)) _ 2 := Within.arg
  have go := h.run Within.literal (u.left.mk u.right.right)
  cases reply with
  | nil => exact (active rfl).elim
  | pair x y => exact (u.right.left.yes (u.right.left.right.no ((u.left.yes go).mk Within.literal))).mono (by omega)

theorem commit_kids (D : T) {jobs K y : T} {n : ℕ} (h : Call kidsCode (.pair jobs K) y n) :
    Call (commitCode D) (.pair .nil (childrenState jobs K)) (.pair y (.bit true)) (n+45) := by
  apply Call.body
  have u : Within .arg (committing D .nil (childrenState jobs K)) _ 2 := Within.arg
  have go := h.run Within.literal u.right.right
  exact (u.right.left.yes (u.right.left.right.yes (u.right.left.right.right.no (go.mk Within.literal)))).mono (by omega)

theorem commit_back (D : T) {out K y : T} {n : ℕ} (h : Call backCode (.pair out K) y n) :
    Call (commitCode D) (.pair .nil (returnState out K)) y (n+45) := by
  apply Call.body
  have u : Within .arg (committing D .nil (returnState out K)) _ 2 := Within.arg
  have go := h.run Within.literal u.right.right
  exact (u.right.left.yes (u.right.left.right.yes (u.right.left.right.right.yes go))).mono (by omega)

end BitTape.Private.Source
