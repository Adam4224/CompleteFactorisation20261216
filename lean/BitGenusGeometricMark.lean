module

public import BitGenusSemilinearChart
public import BitGenusPlaneParity
public import Batteries.Tactic.OpenPrivate
import all BitGenusPlaneParity

@[expose] public section

/-! Mark a geometric curve using odd trace. Passage from the projective
point set to the affine chart removes exactly one fixed point of every
positive iterate. -/
noncomputable section
namespace BitGenusGeometricMark
open CantorPointCountBase CantorRawQuinticOrbit BitGenusFrobeniusPoints
open BitGenusSemilinearChart
open private parity from BitGenusPlaneParity
open scoped Polynomial Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

structure Curve where
  Point : Type
  F : Equiv.Perm Point
  invol : Point → Point
  square : Function.Involutive invol
  comm : ∀ x, F (invol x) = invol (F x)
  finite : ∀ n : ℕ, 0 < n → Finite {x : Point // F^[n] x = x}

abbrev Points (C : Curve) (n : ℕ) := {x : C.Point // C.F^[n] x = x}

structure Mark (C : Curve) where
  point : C.Point
  fixed : C.F point = point
  branch : C.invol point = point

theorem mark_of_odd (C : Curve) (odd : Odd (Nat.card (Points C 1))) : Nonempty (Mark C) := by
  let : Finite (Points C 1) := C.finite 1 (by decide)
  let : Fintype (Points C 1) := Fintype.ofFinite _
  let inv : Points C 1 → Points C 1 := fun x =>
    ⟨C.invol x.1, (C.comm x.1).trans (congrArg C.invol (show C.F x.1 = x.1 from x.2))⟩
  have h := parity inv (fun x => Subtype.ext (C.square x.1))
  have nz : Nat.card {x : Points C 1 // inv x = x} ≠ 0 := by
    rw [Nat.ModEq] at h
    rw [Nat.odd_iff] at odd
    omega
  obtain ⟨⟨x,hx⟩⟩ := (Nat.card_ne_zero.mp nz).1
  exact ⟨⟨x.1,x.2,congrArg Subtype.val hx⟩⟩

variable {C : Curve}

abbrev Away (r : Mark C) := {x : C.Point // x ≠ r.point}

def affineF (r : Mark C) : Equiv.Perm (Away r) :=
  C.F.subtypeEquiv (by
    intro x
    exact not_congr (by rw [← r.fixed, C.F.injective.eq_iff, r.fixed]))

def affineFlip (r : Mark C) (x : Away r) : Away r :=
  ⟨C.invol x.1,fun e => x.2 (C.square.injective (e.trans r.branch.symm))⟩

theorem affine_iterate (r : Mark C) (n : ℕ) (x : Away r) :
    ((affineF r)^[n] x).val = C.F^[n] x.val := by
  have h : Function.Semiconj (fun z : Away r => z.val) (affineF r) C.F := fun _ => rfl
  exact h.iterate_right n x

abbrev AwayFixed (r : Mark C) (n : ℕ) := {x : Away r // (affineF r)^[n] x = x}

def fixedMark (r : Mark C) (n : ℕ) : Points C n :=
  ⟨r.point, Function.iterate_fixed r.fixed n⟩

def remove (r : Mark C) (n : ℕ) :
    {x : Points C n // x ≠ fixedMark r n} ≃ AwayFixed r n where
  toFun x := ⟨⟨x.1.1,fun e => x.2 (Subtype.ext e)⟩,
    Subtype.ext ((affine_iterate r n _).trans x.1.2)⟩
  invFun x := ⟨⟨x.1.1,(affine_iterate r n _).symm.trans (congrArg Subtype.val x.2)⟩,
    fun e => x.1.2 (congrArg Subtype.val e)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem remove_card (r : Mark C) {n : ℕ} (pos : 0 < n) :
    Nat.card (Points C n) = Nat.card (AwayFixed r n) + 1 := by
  let : Finite (Points C n) := C.finite n pos
  let : Fintype (Points C n) := Fintype.ofFinite _
  rw [← Nat.card_congr (remove r n), ← Nat.card_congr (Equiv.optionSubtypeNe (fixedMark r n))]
  simp [Nat.card_eq_fintype_card]

variable {K : Type} [Field K]

def inCoordinates {r : Mark C} {f : K[X]} (e : Away r ≃ AffinePoint f) :
    Equiv.Perm (AffinePoint f) := (e.symm.trans (affineF r)).trans e

/-- Geometric coordinates at a branch point. Regularity is on the affine
complement. No field of definition, orbit or point counts are supplied. -/
structure Coordinates (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r : Mark C) where
  f : K[X]
  degree : f.natDegree = 5
  sf : Squarefree f
  e : Away r ≃ AffinePoint f
  sheet : ∀ x, e (affineFlip r x) = flip (e x)
  x_regular : Regular (frobenius K p) (fun P => (inCoordinates e P).1.1)
  y_regular : Regular (frobenius K p) (fun P => (inCoordinates e P).1.2)
  inverse_x : Regular (RingHom.id K) (fun P => ((inCoordinates e).symm P).1.1 ^ p)

variable {p : ℕ} [Fact p.Prime] [CharP K p] {r : Mark C}

theorem compatible (A : Coordinates p K r) : Compatible p (inCoordinates A.e) := by
  refine ⟨?_, A.x_regular, A.y_regular, A.inverse_x⟩
  intro P
  obtain ⟨x,rfl⟩ := A.e.surjective P
  have act (y : Away r) : inCoordinates A.e (A.e y) = A.e (affineF r y) := by
    simp [inCoordinates]
  rw [← A.sheet, act, act, ← A.sheet]
  exact congrArg A.e (Subtype.ext (C.comm x.1))

theorem count_eq (A : Coordinates p K r) {d : Move K}
    (action_eq : ∀ P : AffinePoint A.f, (inCoordinates A.e P).val = step p d P.val)
    {n : ℕ} (pos : 0 < n) :
    Nat.card (Points C n) = count p d A.f n := by
  let E (x : Away r) := (A.e x).val
  have inj : Function.Injective E := fun _ _ h => A.e.injective (Subtype.ext h)
  have sem : Function.Semiconj E (affineF r) (step p d) := by
    intro x
    simpa only [E, inCoordinates, Equiv.trans_apply, Equiv.symm_apply_apply] using action_eq (A.e x)
  have agrees (x : Away r) : (affineF r)^[n] x = x ↔ (step p d)^[n] (E x) = E x := by
    rw [← sem.iterate_right n x, inj.eq_iff]
  let J : AwayFixed r n → Fixed p d A.f n := fun x =>
    ⟨E x.1,(A.e x.1).2,(agrees x.1).mp x.2⟩
  have bij : Function.Bijective J := by
    constructor
    · intro x y h
      exact Subtype.ext (inj (congrArg (fun y : Fixed p d A.f n => y.val) h))
    · rintro ⟨P,hP,fix⟩
      obtain ⟨x,hx⟩ := A.e.surjective ⟨P,hP⟩
      have eq : E x = P := congrArg Subtype.val hx
      exact ⟨⟨x,(agrees x).mpr (by rw [eq]; exact fix)⟩,Subtype.ext eq⟩
  rw [remove_card r pos, Nat.card_congr (Equiv.ofBijective J bij)]
  rfl

end BitGenusGeometricMark
set_option linter.hashCommand false in
#print axioms BitGenusGeometricMark.mark_of_odd
set_option linter.hashCommand false in
#print axioms BitGenusGeometricMark.count_eq
