module

public import BitGenusCMDomain

@[expose] public section

/-! Homogeneous polynomial functions of a fixed degree on a parametrized cone. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K]

variable {W : G → I → K} {d e : ℕ} {f g : G → K}


def Rep (W : G → I → K) (d : ℕ) (f : G → K) : Prop :=
  ∃ P, Form d P ∧ ∀ x, f x = P (W x)

namespace Rep
theorem coord (W : G → I → K) (i) : Rep W 1 (fun x => W x i) :=
  ⟨_,Form.coord i,fun _ => rfl⟩
theorem const (W : G → I → K) (a) : Rep W 0 (fun _ => a) :=
  ⟨_,.const a,fun _ => rfl⟩
theorem zero (W : G → I → K) (n) : Rep W n (fun _ => 0) :=
  ⟨_,.zero n,fun _ => rfl⟩

theorem add (h : Rep W d f) (u : Rep W d g) : Rep W d (fun x => f x + g x) := by
  obtain ⟨p,a,v⟩ := h
  obtain ⟨q,b,t⟩ := u
  exact ⟨_,a.add b,fun x => congrArg₂ (· + ·) (v x) (t x)⟩

theorem mul (h : Rep W d f) (u : Rep W e g) : Rep W (d+e) (fun x => f x * g x) := by
  obtain ⟨p,a,v⟩ := h
  obtain ⟨q,b,t⟩ := u
  exact ⟨_,a.mul b,fun x => congrArg₂ (· * ·) (v x) (t x)⟩

theorem scalar (h : Rep W d f) (a : K) : Rep W d (fun x => a * f x) := by
  obtain ⟨p,b,v⟩ := h
  exact ⟨_,b.scalar a,fun x => congrArg (a * ·) (v x)⟩

theorem pow (h : Rep W d f) (n : ℕ) : Rep W (d*n) (fun x => f x ^ n) := by
  obtain ⟨p,b,v⟩ := h
  exact ⟨_,b.pow n,fun x => congrArg (· ^ n) (v x)⟩

theorem sum {J : Type} (s : Finset J) {F : J → G → K} (h : ∀ i, Rep W d (F i)) :
    Rep W d (fun x => ∑ i ∈ s, F i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero W d
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem compose {P : (I → K) → K} (h : Form d P)
    {A : G → I → K} (u : ∀ i, Rep W e (fun x => A x i)) :
    Rep W (e*d) (fun x => P (A x)) := by
  induction h with
  | zero => exact zero _ _
  | const => rw [Nat.mul_zero]; exact const _ _
  | add _ _ v t => exact v.add t
  | step i _ v => rw [Nat.mul_succ]; exact v.mul (u i)

theorem cancel [AddCommGroup G] (r : Domain W) (h : Rep W d f) (u : Rep W e g)
    {x : G} (ne : f x ≠ 0) (z : ∀ y, f y * g y = 0) : ∀ y, g y = 0 := by
  obtain ⟨p,a,v⟩ := h
  obtain ⟨q,b,t⟩ := u
  have e := r a b (fun y => by rw [← v,← t]; exact z y)
  exact fun y => (t y).trans (e.resolve_left (fun j => ne ((v x).trans (j x))) y)
end Rep

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Rep.cancel
