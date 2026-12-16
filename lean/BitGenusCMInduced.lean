module

public import BitGenusCMDescent

@[expose] public section

/-! Descent of the corrected derivatives to linear operators on residue functions. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

variable {f g : Fn L O} {N : L.Normalized O} {v x : V}


structure Direction (N : L.Normalized O) where
  frame : N.Frame
  v : V
  tests : N.Tests v 1

namespace Direction
variable (U : Direction N)

theorem bounded (hn : Even n) (h : L.Level O n F) :
    L.Bounded O (N.δ n F U.v) := fun _ hx => U.tests.control U.frame hn h hx

theorem exists_operator (n : ℕ) :
    ∃ D : Fn L O →ₗ[κ O] Fn L O, Even n → ∀ F, L.Level O n F →
      D (L.image O F) = L.image O (N.δ n F U.v) := by
  by_cases hn : Even n
  · let R (f g : Fn L O) := ∃ F, L.Level O n F ∧ L.image O F = f ∧ L.image O (N.δ n F U.v) = g
    have z : R 0 0 := by
      refine ⟨_,level_zero L O n,?_,?_⟩
      · funext x; exact red_zero O
      · funext x; simp [image,δ,D_zero]
    have sub : ∀ {a b c d}, R a b → R c d → R (a-c) (b-d) := by
      rintro _ _ _ _ ⟨F,h,rfl,rfl⟩ ⟨G,g,rfl,rfl⟩
      refine ⟨_,h.minus g,image_minus h.bound g.bound,?_⟩
      rw [← image_minus (U.bounded hn h) (U.bounded hn g)]
      congr 1
      funext x
      rw [δ,D_minus h.hol g.hol,δ,δ]; ring
    have scale : ∀ (s : κ O) {a b}, R a b → R (s • a) (s • b) := by
      rintro s _ _ ⟨F,h,rfl,rfl⟩
      obtain ⟨c,hc,rfl⟩ := lift_scalar s
      refine ⟨_,h.scale hc,image_scale h.bound hc,?_⟩
      rw [← image_scale (U.bounded hn h) hc]
      congr 1
      funext x
      rw [δ,h.hol.D_const,δ]; ring
    have zero : ∀ {b}, R 0 b → b = 0 := by
      rintro _ ⟨F,h,e,rfl⟩
      exact (image_zero (U.bounded hn h)).mpr fun _ hx =>
        U.tests.strict U.frame hn h ((image_zero h.bound).mp e) hx
    obtain ⟨D,e⟩ := extend_graph R z sub scale zero
    exact ⟨D,fun _ F h => e ⟨F,h,rfl,rfl⟩⟩
  · exact ⟨0,fun e => (hn e).elim⟩

def op (n : ℕ) := (U.exists_operator n).choose

theorem apply (hn : Even n) (h : L.Level O n F) :
    U.op n (L.image O F) = L.image O (N.δ n F U.v) := (U.exists_operator n).choose_spec hn F h

theorem horizontal (hn : Even n) (h : L.Level O n F) (z : N.Horizontal n F) :
    U.op n (L.image O F) = 0 := by
  rw [U.apply hn h,image_zero (U.bounded hn h)]
  exact z U.v U.tests

theorem prod (h : L.Grade O n f) (u : L.Grade O m g) :
    U.op (n+m) (f*g) = U.op n f * g + f * U.op m g := by
  obtain ⟨hn,F,h,rfl⟩ := h
  obtain ⟨hm,G,u,rfl⟩ := u
  rw [← image_mul h.bound u.bound,U.apply (hn.add hm) (h.mul u),U.apply hn h,U.apply hm u,
    ← image_mul (U.bounded hn h) u.bound,← image_mul h.bound (U.bounded hm u)]
  funext x
  simp only [Pi.add_apply,image,δ_mul h.hol u.hol]
  exact red_add (val_mul (U.bounded hn h _ x.property) (u.bound _ x.property))
    (val_mul (h.bound _ x.property) (U.bounded hm u _ x.property))

end Direction

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Direction.prod
