module

public import BitGenusThetaAvoid
public import BitGenusThetaResidual

@[expose] public section

/-! Arbitrarily many translates with disjoint incidences on any finite list. -/
noncomputable section
namespace BitGenusTheta.Theta
open BitGenusPeriodic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {G : Type} [AddCommGroup G] (T : Theta G)

theorem Typical.all_fin {T : Theta G} {X : Type} (s : Finset X) {P : X → G → Prop}
    (h : ∀ x, T.Typical (P x)) : T.Typical (fun z => ∀ x ∈ s, P x z) := by
  induction s using Finset.induction_on with
  | empty => exact T.typical_free.mono fun _ _ => by simp
  | @insert x s _ ih =>
    exact ((h x).both ih).mono fun z a => by simpa using a

theorem copies (rich : T.Rich) (s : Finset T.S) (n : ℕ) :
    ∃ t : Finset G, t.card = n ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b →
      ∀ x ∈ s, x.val + a - b ∉ T.S := by
  induction n with
  | zero => exact ⟨∅,by simp⟩
  | succ n ih =>
    obtain ⟨t,c,h⟩ := ih
    have good : T.Typical (fun z => z ≠ 0 ∧ ∀ x ∈ s, x.val-z ∉ T.S) := by
      refine (T.typical_free.both (Typical.all_fin s T.typical_miss)).mono ?_
      exact fun z a => ⟨a.1.1,fun x hx v => a.2 x hx ((T.hit_axis a.1.1 x).mp v)⟩
    obtain ⟨z,g⟩ := (Typical.all_fin t (fun b => (good.shift (-b)).both (good.negate.shift (-b)))).some rich
    have nz : z ∉ t := fun hz => (g _ hz).1.1 (neg_add_cancel _)
    refine ⟨insert z t,by rw [Finset.card_insert_of_notMem nz,c],?_⟩
    intro a ha b hb ne x hx
    rcases Finset.mem_insert.mp ha with rfl|ia <;> rcases Finset.mem_insert.mp hb with rfl|ib
    · exact (ne rfl).elim
    · rw [show x.val + a - b = x.val - -(-b+a) by abel]
      exact (g b ib).2.2 x hx
    · rw [show x.val + a - b = x.val - (-a+b) by abel]
      exact (g a ia).1.2 x hx
    exact h a ia b ib ne x hx
end BitGenusTheta.Theta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Theta.copies
