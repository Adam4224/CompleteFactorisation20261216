module

public import BitGenusCMGenericProper

@[expose] public section

/-! The rank on every finite subset of a proper hyperplane section grows at most linearly. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K] [AddCommGroup G]

namespace HomRing
open Filtered
variable {W : G → I → K} {D : Model W} {S T : Set D.Carrier} {F H : (I → K) → K}
  {d e n m : ℕ} {Z : Type} [Fintype Z]


def Bounded (W : G → I → K) : Prop :=
  ∀ n m, 0 < n → Model.Rank W n m → m ≤ 256*n^2

theorem linear_section [Infinite K] (r : D.Regular) (bd : Bounded W) (f : Form 1 F)
    {z : G} (nz : F (W z) ≠ 0) (fin : S.Finite) (sub : ∀ x ∈ S, F (D.vec x) = 0)
    (pos : 0 < n) (low : Count D S n m) : m ≤ 1024*n := by
  obtain ⟨L,l,t⟩ := Model.avoid fin.toFinset
  let U := {x | F (D.vec x) ≠ 0}
  have dens : Dense D U S := ambient r f nz (fun _ h => h)
  obtain ⟨J,i,P,v,u,g⟩ := thicken dens (.const 1) f l (fun _ e => e)
    (fun x hx => ⟨sub _ hx,one_ne_zero,t x (fin.mem_toFinset.mpr hx)⟩) low n
  have h : Count D U (1*n+n) (n*m) := by
    refine ⟨J,i,P,v,u,fun c e => g c (.zero n) (by omega) ?_⟩
    intro x hx
    rw [e x hx,mul_zero,mul_zero]
  have k := bd _ _ (by omega : 0 < 1*n+n) h.lattice
  apply Nat.le_of_mul_le_mul_left _ pos
  exact k.trans (by ring_nf;exact le_rfl)

theorem Curve.many (c : Curve D S) (u : Form d F) (x) (hx : x ∈ S)
    (ne : F (D.vec x) ≠ 0) : {y ∈ S | F (D.vec y) ≠ 0}.Infinite := by
  intro t
  apply c.1
  apply ((c.2 u x hx ne).union t).subset
  intro y hy
  by_cases v : F (D.vec y) = 0
  · exact .inl ⟨hy,v⟩
  exact .inr ⟨hy,v⟩
end HomRing
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.HomRing.linear_section
