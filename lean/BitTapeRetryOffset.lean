module

public import BitTapeWatchExact

@[expose] public section

/-! Time and state of an invocation started at a new cursor. The program
does not observe its absolute position in the fair stream. -/
namespace BitTape
variable {I Q : Type}

def State.offset {Γ : Type} (x : State I Γ Q) (p : ℕ) : State I Γ Q :=
  {x with cursor := p+x.cursor}

namespace Machine
variable {Γ : Type} (M : Machine I Γ Q) (x : State I Γ Q) (w : Stream) (p : ℕ)
theorem next_offset :
    M.next w (x.offset p) = (M.next (Fair.drop p w) x).offset p := by
  unfold next State.offset
  split
  · rfl
  · simp only [Fair.drop,Nat.add_assoc]

theorem after_offset (t : ℕ) :
    M.after (x.offset p) t w = (M.after x t (Fair.drop p w)).offset p := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold after at ih ⊢
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (M.next (Fair.drop p w)),
      ih,next_offset]
end Machine

namespace Watch
variable (M : Machine I Cell Q) (w : Stream) (x : Inner I Q)

theorem ticks_min {n t : ℕ} (h : M.stop (M.after x t w).control=true) :
    ticks M w x n ≤ t := Nat.find_min' (cap_witness M w x n) (.inl h)

theorem ticks_offset (p n : ℕ) :
    ticks M w (x.offset p) n = ticks M (Fair.drop p w) x n := by
  apply Nat.le_antisymm
  · rcases ticks_exit M (Fair.drop p w) x n with e|e
    · apply ticks_min
      rw [Machine.after_offset]
      exact e
    · rw [e];exact ticks_le _ _ _ _
  · rcases ticks_exit M w (x.offset p) n with e|e
    · rw [Machine.after_offset] at e
      exact ticks_min M _ x e
    · rw [e];exact ticks_le _ _ _ _

theorem ticks_mono : Monotone (ticks M w x) := by
  intro a b le
  rcases ticks_exit M w x b with h|h
  · exact ticks_min _ _ _ h
  · rw [h];exact (ticks_le _ _ _ _).trans le

theorem ticks_early {d : ℕ} (h : ticks M w x d < d) :
    M.stop (M.after x (ticks M w x d) w).control=true :=
  (ticks_exit _ _ _ _).resolve_right h.ne

theorem ticks_agree (v : Stream) (n : ℕ)
    (h : ∀ i < (M.after x n w).cursor, w i=v i) :
    ticks M w x n=ticks M v x n := by
  have same := M.path_agree x n w v h
  apply Nat.le_antisymm
  · rcases ticks_exit M v x n with e|e
    · apply ticks_min
      rw [same _ (ticks_le _ _ _ _)]
      exact e
    · rw [e];exact ticks_le _ _ _ _
  · rcases ticks_exit M w x n with e|e
    · rw [same _ (ticks_le _ _ _ _)] at e
      exact ticks_min _ _ _ e
    · rw [e];exact ticks_le _ _ _ _

omit w in
theorem ticks_measurable (n : ℕ) : Measurable (fun v => ticks M v x n) := by
  intro A _
  apply Fair.Determined.measurable (q:=x.cursor+n)
  intro v u h hv
  change ticks M v x n ∈ A at hv
  change ticks M u x n ∈ A
  rw [←ticks_agree M v x u n (fun i hi => h i (hi.trans_le (M.cursor_bounds x n v).2))]
  exact hv

end Watch
end BitTape
#print axioms BitTape.Watch.ticks_measurable
#print axioms BitTape.Watch.ticks_offset
