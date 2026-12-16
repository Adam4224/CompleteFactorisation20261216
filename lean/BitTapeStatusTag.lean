module

public import BitTapeBinaryRetryCorrect
public import BitTapeDrawBlock

@[expose] public section

/-! A read-only status test costs one transition at a physical halt.
The exact cap identity also applies when the underlying run never stops. -/
namespace BitTape.Status
variable {I Q : Type}
abbrev Tagged (I Q : Type) := State I Cell (Q ⊕ Bool)

def enterTag (x : State I Cell Q) : Tagged I Q := ⟨.inl x.control,x.tapes,x.cursor⟩
def flagged (x : State I Cell Q) (i : I) := decide ((x.tapes i).head=some (.bit true))
def close (x : State I Cell Q) (i : I) : Tagged I Q := ⟨.inr (flagged x i),x.tapes,x.cursor⟩
def accept : Q ⊕ Bool → Bool
  | .inl _ => false
  | .inr b => b

variable (M : Machine I Cell Q) (i : I)
def tag : Machine I Cell (Q ⊕ Bool) where
  stop
    | .inl _ => false
    | .inr _ => true
  ask
    | .inl q, v => if M.stop q then false else M.ask q v
    | .inr _, _ => false
  table
    | .inl q, v, b =>
      if M.stop q then (.inr (decide (v i=some (.bit true))),fun _ => .stay)
      else let z := M.table q v b
           (.inl z.1,z.2)
    | .inr b, _, _ => (.inr b,fun _ => .stay)

variable (x : State I Cell Q) (w : Stream)
theorem step :
    (tag M i).next w (enterTag x) =
      if M.stop x.control then close x i else enterTag (M.next w x) := by
  cases e : M.stop x.control <;>
    simp only [Machine.next,tag,enterTag,e,Bool.false_eq_true,ite_false,ite_true]
  rfl

theorem after (n : ℕ) :
    (tag M i).after (enterTag x) (n+1) w =
      if M.stop (M.after x n w).control then close (M.after x n w) i
      else enterTag (M.after x (n+1) w) := by
  induction n with
  | zero => exact step M i x w
  | succ n ih =>
    have r : ∀ t, (tag M i).after (enterTag x) (t+1) w =
        (tag M i).next w ((tag M i).after (enterTag x) t w) :=
      fun _ => Function.iterate_succ_apply' _ _ _
    rw [r,ih]
    split
    next h =>
      rw [M.absorb x w (Nat.le_succ n) h,h,ite_eq_left rfl]
      rfl
    next => exact step M i (M.after x (n+1) w) w |>.trans (by
      rw [show M.after x (n+1+1) w=M.next w (M.after x (n+1) w) from
        Function.iterate_succ_apply' _ _ _])

def win (n : ℕ) : Set Stream := {r | M.stop (M.after x n r).control=true ∧
  ((M.after x n r).tapes i).head=some (.bit true)}

theorem win_iff (n : ℕ) :
    Retry.good (tag M i) accept (enterTag x) (n+1) w ↔ w ∈ win M i x n := by
  unfold Retry.good Watch.keep
  rw [after]
  cases e : M.stop (M.after x n w).control <;>
    simp [win,e,tag,enterTag,close,accept,flagged]

theorem win_of_halts {x y : State I Cell Q} {w : Stream} {d n : ℕ}
    (h : M.Halts w x y d) (le : d≤n) :
    w ∈ win M i x n ↔ (y.tapes i).head=some (.bit true) := by
  obtain ⟨s,t,lt,e,_⟩ := h
  change M.after x t w=y at e
  change M.stop (M.after x n w).control=true ∧ _ ↔ _
  rw [M.absorb x w (lt.trans le) (by rw [e]; exact s),e,s]
  exact and_iff_right rfl

theorem halts_tag {x y : State I Cell Q} {w : Stream} {n : ℕ}
    (h : M.Halts w x y n) : (tag M i).Halts w (enterTag x) (close y i) (n+1) := by
  obtain ⟨s,t,lt,e,_⟩ := h
  change M.after x t w=y at e
  apply Machine.AtMost.halts _ (by rfl)
  exact ⟨t+1,Nat.succ_le_succ lt, by
    change (tag M i).after _ _ _=_
    rw [after,e,s,ite_eq_left rfl]⟩

theorem untag {y : Tagged I Q} {n : ℕ}
    (h : (tag M i).Halts w (enterTag x) y (n+1)) (a : accept y.control=true) :
    ∃ z, M.Halts w x z n ∧ (z.tapes i).head=some (.bit true) ∧ y=close z i := by
  obtain ⟨s,t,lt,e,_⟩ := h
  change (tag M i).after (enterTag x) t w=y at e
  have eq := (tag M i).absorb (enterTag x) w lt (by rw [e];exact s)
  rw [e,after] at eq
  split at eq
  next hit =>
    rw [←eq] at a ⊢
    refine ⟨M.after x n w,Machine.AtMost.halts ⟨n,le_rfl,rfl⟩ hit,?_,rfl⟩
    simpa [close,accept,flagged] using a
  next => rw [←eq] at a; contradiction

end BitTape.Status
#print axioms BitTape.Status.untag
