module

public import BitTapeFairPrefix

@[expose] public section

/-! Prefix determinacy of the physical execution path. No measurability
structure is needed on machine configurations. -/
noncomputable section
namespace BitTape.Machine
open MeasureTheory
open Fair (Determined drop)
open BitZFair (law)
variable {I Γ Q : Type} (M : Machine I Γ Q) (x : State I Γ Q)

def after (t : ℕ) (w : Stream) := (M.next w)^[t] x

theorem cursor_step (w : Stream) :
    x.cursor ≤ (M.next w x).cursor ∧ (M.next w x).cursor ≤ x.cursor+1 := by
  unfold next
  split
  · exact ⟨le_rfl,Nat.le_succ _⟩
  · simp
    cases M.ask x.control (heads x.tapes) <;> decide

theorem cursor_bounds (t : ℕ) (w : Stream) :
    x.cursor ≤ (M.after x t w).cursor ∧ (M.after x t w).cursor ≤ x.cursor+t := by
  induction t with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ t ih =>
    have h := M.cursor_step (M.after x t w) w
    rw [after,Function.iterate_succ_apply']
    exact ⟨ih.1.trans h.1,h.2.trans (Nat.succ_le_succ ih.2)⟩

theorem next_agree (w v : Stream)
    (h : ∀ i < (M.next w x).cursor, w i=v i) : M.next w x=M.next v x := by
  unfold next at h ⊢
  by_cases e : M.stop x.control = true
  · simp [e]
  by_cases a : M.ask x.control (heads x.tapes) = true
  · simp [e,a] at h ⊢
    rw [h _ le_rfl]
    exact ⟨rfl,rfl⟩
  · simp [e,a]

theorem path_agree (t : ℕ) (w v : Stream)
    (h : ∀ i < (M.after x t w).cursor, w i=v i) :
    ∀ u ≤ t, M.after x u w=M.after x u v := by
  induction t with
  | zero =>
    intro u hu
    obtain rfl := Nat.eq_zero_of_le_zero hu
    rfl
  | succ t ih =>
    have step (z : Stream) : M.after x (t+1) z = M.next z (M.after x t z) :=
      Function.iterate_succ_apply' _ _ _
    rw [step] at h
    have a := ih (fun i hi => h i (hi.trans_le (M.cursor_step _ _).1))
    intro u hu
    rcases Nat.eq_or_lt_of_le hu with rfl|lt
    · rw [step,step,←a t le_rfl]
      exact M.next_agree _ w v h
    · exact a u (Nat.le_of_lt_succ lt)

def hit (t q : ℕ) (A : Set (State I Γ Q)) : Set Stream :=
  {w | M.stop (M.after x t w).control = true ∧
       (∀ u<t,M.stop (M.after x u w).control = false) ∧
       (M.after x t w).cursor = q ∧ M.after x t w ∈ A}

theorem hit_determined (t q : ℕ) (A : Set (State I Γ Q)) :
    Determined q (M.hit x t q A) := by
  rintro w v h ⟨yes,no,e,a⟩
  have same := M.path_agree x t w v (by rw [e];exact h)
  refine ⟨?_,?_,?_,?_⟩
  · rwa [←same t le_rfl]
  · intro u hu
    rw [←same u hu.le]
    exact no u hu
  · rwa [←same t le_rfl]
  · rwa [←same t le_rfl]

theorem hit_measurable (t q : ℕ) (A : Set (State I Γ Q)) :
    MeasurableSet (M.hit x t q A) := (M.hit_determined x t q A).measurable

theorem hit_independent (t q : ℕ) (A : Set (State I Γ Q)) {S : Set Stream} (hs : MeasurableSet S) :
    law.real (M.hit x t q A ∩ drop q ⁻¹' S) = law.real (M.hit x t q A) * law.real S :=
  (M.hit_determined x t q A).independent hs

theorem hit_unique {w : Stream} {t q u r : ℕ} {A B : Set (State I Γ Q)}
    (a : w ∈ M.hit x t q A) (b : w ∈ M.hit x u r B) :
    t=u ∧ q=r := by
  rcases lt_trichotomy t u with lt|rfl|lt
  · exact absurd a.1 (by rw [b.2.1 t lt];decide)
  · exact ⟨rfl,a.2.2.1.symm.trans b.2.2.1⟩
  · exact absurd b.1 (by rw [a.2.1 u lt];decide)

theorem halts_iff {w : Stream} {y : State I Γ Q} {n : ℕ} :
    M.Halts w x y n ↔ ∃ t≤n, w ∈ M.hit x t y.cursor {y} := by
  constructor
  · rintro ⟨stop,t,le,eq,no⟩
    change M.after x t w=y at eq
    exact ⟨t,le,by rw [eq];exact stop,no,by rw [eq],eq⟩
  · rintro ⟨t,le,yes,no,_,eq⟩
    change M.after x t w=y at eq
    exact ⟨by rw [←eq];exact yes,t,le,eq,no⟩

end BitTape.Machine
#print axioms BitTape.Machine.hit_independent
#print axioms BitTape.Machine.halts_iff
