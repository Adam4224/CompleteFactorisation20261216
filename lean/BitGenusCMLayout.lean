module

public import BitGenusCMSectionSystem
public import BitGenusThetaMovedChords

@[expose] public section

/-! Moving any chosen geometric branch to infinity and ordering the
remaining five. Their monic polynomial is independent of the order. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPWeilBox BitGenusWittCM BitGenusPeriodic Periods
open Periods.Normalized BitGenusTheta BitGenusGeometricMark Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

namespace CM
variable {p : ℕ} {a b : ℤ} {R : Regular p a b} [Fact p.Prime]
variable (D : Common R) (J : Pairs p a b)
variable (ord : ¬(p:ℤ) ∣ b) (reg : ¬∃d : ℤ, d^2 = deltaTwo p a b)
open BitGenusThetaSections BitGenusCurveDescent

open Polynomial
open scoped Polynomial

structure Layout {D : Common R} {J : Pairs p a b} {ord : ¬(p:ℤ) ∣ b}
    {reg : ¬∃d : ℤ,d^2 = deltaTwo p a b}
    (P : Chart D J ord reg) (b₀ u v : Closure p) where
  r : (thetaSet D J ord reg).Branch
  top : P.line.q r.val = some b₀
  frame : Reframe P.data b₀ u v
  order : (thetaSet D J ord reg).BranchOrder r

theorem layout_exists {D : Common R} {J : Pairs p a b} {ord : ¬(p:ℤ) ∣ b}
    {reg : ¬∃d : ℤ,d^2 = deltaTwo p a b} (P : Chart D J ord reg)
    {t : Option (Closure p)} (h : t ∈ P.line.branches) {u : Closure p} (v : Closure p)
    (hu : u ≠ 0) : ∃ b₀, t = some b₀ ∧ Nonempty (Layout P b₀ u v) := by
  obtain ⟨x,hx,rfl⟩ := h
  let r : (thetaSet D J ord reg).Branch := ⟨x,hx⟩
  obtain ⟨E⟩ := (thetaSet D J ord reg).order_exists (ramification D J ord reg) r
  cases e : P.line.q x with
  | none =>
    have h := (P.line.fibers _ _).mp (P.infinity.trans e.symm)
    have eq : P.centre = x := h.elim id (fun l => l.trans hx)
    exact (P.regular (eq.trans (hx.symm.trans (congrArg (curve D J ord reg).invol eq.symm)))).elim
  | some b₀ =>
    obtain ⟨f⟩ := P.data.frame b₀
    exact ⟨b₀,rfl,⟨r,e,⟨f,hu⟩,E⟩⟩

namespace Layout
variable {D J ord reg} {P : Chart D J ord reg} {b₀ u v : Closure p} (L : Layout P b₀ u v)

abbrev q := L.frame.x

theorem eq (x y) : L.q y = L.q x ↔ P.line.q y = P.line.q x := L.frame.e.symm.injective.eq_iff

theorem fibers (x y) : L.q y = L.q x ↔ y = x ∨ y = (thetaSet D J ord reg).flip x :=
  (L.eq x y).trans (P.line.fibers x y)

theorem same (x) : L.q ((thetaSet D J ord reg).flip x) = L.q x := (L.fibers _ _).mpr (.inr rfl)

theorem pole (x) : L.q x = none ↔ x = L.r.val := by
  rw [show L.q x = none ↔ P.line.q x = some b₀ from L.frame.pole _,← L.top]
  apply (P.line.fibers L.r.val x).trans
  exact ⟨fun h => h.elim id (fun e => e.trans L.r.property),Or.inl⟩

theorem finite (i : Fin 5) : ∃ t, L.q (L.order.x i) = some t := by
  cases e : L.q (L.order.x i) with
  | some t => exact ⟨t,rfl⟩
  | none => exact (L.order.mark_ne i ((L.pole _).mp e).symm).elim

def roots (i : Fin 5) := (L.finite i).choose

theorem node (i : Fin 5) : L.q (L.order.x i) = some (L.roots i) := (L.finite i).choose_spec

theorem injective : Function.Injective L.roots := by
  intro i j h
  apply L.order.inj
  apply Subtype.ext
  have e := (L.fibers (L.order.x j) (L.order.x i)).mp (by rw [L.node,L.node,h])
  exact e.elim id (fun l => l.trans (L.order.a j).property)

theorem branch (x : Closure p) : x ∈ Set.range L.roots ↔
    param (some b₀) (u*x+v) ∈ P.line.branches := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨L.order.x i,(L.order.a i).property,L.frame.finite (L.node i)⟩
  rintro ⟨z,hz,e⟩
  have a : L.q z = some x := L.frame.e.symm_apply_eq.mpr e
  rcases L.order.all ⟨z,hz⟩ with h|⟨i,h⟩
  · have p := (L.pole z).mpr (congrArg Subtype.val h)
    rw [a] at p
    contradiction
  have eq : z = L.order.x i := congrArg Subtype.val h
  rw [eq,L.node] at a
  exact ⟨i,Option.some.inj a⟩

end Layout
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.Layout.branch
