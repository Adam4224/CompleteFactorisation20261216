module

public import BitGenusCMHorizontal

@[expose] public section

/-! The graded spaces of reduced sections, represented by functions on rational lifts. -/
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

abbrev Fn (L : Periods M) (O : ValuationSubring ℂ) := Q L → κ O

def image (L : Periods M) (O : ValuationSubring ℂ) (F : V → ℂ) : Fn L O :=
  fun x => red O (F x.val)


theorem lift_scalar (a : κ O) : ∃ c, O.valuation c ≤ 1 ∧ red O c = a := by
  obtain ⟨c,rfl⟩ := IsLocalRing.residue_surjective a
  exact ⟨c.val,(O.valuation_le_one_iff _).mpr c.property,reduce c⟩

theorem red_sub {a b : ℂ} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    red O (a-b) = red O a - red O b := by
  let c : O := ⟨a,(O.valuation_le_one_iff _).mp ha⟩
  let d : O := ⟨b,(O.valuation_le_one_iff _).mp hb⟩
  exact (reduce (c-d)).trans ((map_sub _ c d).trans (congrArg₂ (· - ·) (reduce c).symm (reduce d).symm))

theorem Level.minus (h : L.Level O n F) (g : L.Level O n G) :
    L.Level O n (fun x => F x - G x) := by
  refine ⟨?_,fun b z => by rw [h.law,g.law,mul_sub],fun x hx =>
    O.valuation.map_sub_le (h.bound _ hx) (g.bound _ hx)⟩
  unfold Degree
  rw [show weighted n (fun x => F x - G x) = fun x => weighted n F x - weighted n G x by
    funext x; simp only [weighted,mul_sub]]
  exact Entire.sub h.hol g.hol

theorem Level.scale (h : L.Level O n F) {a : ℂ} (ha : O.valuation a ≤ 1) :
    L.Level O n (fun x => a * F x) := by
  refine ⟨?_,fun b z => by rw [h.law]; ring,fun x hx => val_mul ha (h.bound _ hx)⟩
  unfold Degree
  rw [show weighted n (fun x => a * F x) = fun x => a * weighted n F x by
    funext x; unfold weighted; ring]
  exact ⟨continuous_const.mul (Entire.continuous h.hol),
    fun g hg => (Entire.line h.hol g hg).const_mul a⟩

theorem image_minus (h : L.Bounded O F) (g : L.Bounded O G) :
    L.image O (fun x => F x - G x) = L.image O F - L.image O G := by
  funext x
  exact red_sub (h _ x.property) (g _ x.property)

theorem image_mul (h : L.Bounded O F) (g : L.Bounded O G) :
    L.image O (fun x => F x * G x) = L.image O F * L.image O G := by
  funext x
  exact red_mul (h _ x.property) (g _ x.property)

theorem image_pow (h : L.Bounded O F) (m : ℕ) :
    L.image O (fun x => F x ^ m) = L.image O F ^ m := by
  funext x
  exact red_pow (h _ x.property) m

theorem image_scale (h : L.Bounded O F) {a : ℂ} (ha : O.valuation a ≤ 1) :
    L.image O (fun x => a * F x) = red O a • L.image O F := by
  funext x
  exact red_mul ha (h _ x.property)

theorem image_zero (h : L.Bounded O F) : L.image O F = 0 ↔ L.Vanishes O F := by
  constructor
  · exact fun e x hx => (red_eq_zero (h _ hx)).mp (congrFun e ⟨x,hx⟩)
  · exact fun a => funext fun x => (red_eq_zero (h _ x.property)).mpr (a _ x.property)

def Grade (L : Periods M) (O : ValuationSubring ℂ) (n : ℕ) (f : Fn L O) :=
  Even n ∧ ∃ F, L.Level O n F ∧ L.image O F = f

variable {f g : Fn L O}

theorem Grade.mul (h : L.Grade O n f) (u : L.Grade O m g) : L.Grade O (n+m) (f*g) := by
  obtain ⟨en,F,h,rfl⟩ := h
  obtain ⟨em,G,u,rfl⟩ := u
  exact ⟨en.add em,_,h.mul u,image_mul h.bound u.bound⟩

theorem Grade.pow (h : L.Grade O n f) (m : ℕ) : L.Grade O (n*m) (f^m) := by
  obtain ⟨en,F,h,rfl⟩ := h
  exact ⟨en.mul_right _,_,h.pow m,image_pow h.bound m⟩

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Grade.mul
