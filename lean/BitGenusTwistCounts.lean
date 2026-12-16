module

public import BitGenusAbelCount
public import BitGenusCurveDescent
public import BitGenusQuadraticPoints

@[expose] public section

/-! Recover both curve counts from the Abel map and the rational groups of
the Jacobian and its quadratic twist. No cohomological trace formula for
the curve is needed on this route. -/
noncomputable section
namespace BitGenusTwistCounts
open BitGenusDoubleCover BitGenusAbelCount BitGenusGeometricMark BitGenusCurveDescent
open LPPActualPicard LPPNativeDeligne LPPWeilBox CantorPointCountField
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 900000

variable {p : ℕ} [Fact p.Prime] {a b : ℤ}

def line (p : ℕ) [Fact p.Prime] : Option (Closure p) → Option (Closure p) :=
  Option.map (fun x => x ^ p)

theorem line_points [NeZero p] : Nonempty (Option (Base p) ≃ Fix (line p)) := by
  have fixed := BitGenusAffineLang.fixed_iff (embed p) (Nat.card_zmod p)
  have ok (x : Option (Base p)) : line p (x.map (embed p)) = x.map (embed p) := by
    cases x with
    | none => rfl
    | some x => exact congrArg some ((fixed _).mpr ⟨x,rfl⟩)
  let j := fun x : Option (Base p) => (⟨x.map (embed p),ok x⟩ : Fix (line p))
  refine ⟨Equiv.ofBijective j ⟨?_,?_⟩⟩
  · intro x y h
    have eq : x.map (embed p) = y.map (embed p) := congrArg Subtype.val h
    cases x <;> cases y <;> simp_all only [Option.map_none,Option.map_some,
      Option.some.injEq, reduceCtorEq, (embed p).injective.eq_iff]
  · rintro ⟨(_|x),h⟩
    · exact ⟨none,rfl⟩
    · obtain ⟨y,rfl⟩ := (fixed x).mp (Option.some.inj h)
      exact ⟨some y,rfl⟩

def twist (C : Curve) (x : C.Point) := C.invol (C.F x)

theorem twist_square (C : Curve) : twist C ∘ twist C = C.F ∘ C.F := by
  funext x
  exact (congrArg C.invol (C.comm (C.F x))).trans (C.square _)

theorem twist_comm (C : Curve) : ∀ x, twist C (C.invol x) = C.invol (twist C x) :=
  fun x => congrArg C.invol (C.comm x)

def anti (C : Curve) : Anti C.F C.invol ≃ Fix (twist C) where
  toFun x := ⟨x.val,(congrArg C.invol x.2).trans (C.square x.val)⟩
  invFun x := ⟨x.val,C.square.injective (x.2.trans (C.square x.val).symm)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def antiTwist (C : Curve) : Anti (twist C) C.invol ≃ Fix C.F where
  toFun x := ⟨x.val,C.square.injective x.2⟩
  invFun x := ⟨x.val,congrArg C.invol x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Standard geometric data of a genus-two curve and its Jacobian.
Only one point comparison over the quadratic extension is required. -/
structure Jacobian (C : Curve) (I : Pairs p a b) where
  cover : C.Point → Option (Closure p)
  onto : Function.Surjective cover
  fibers : ∀ x z, cover z = cover x ↔ z = x ∨ z = C.invol x
  base : ∀ x, cover (C.F x) = line p (cover x)
  A : Type
  abel : Abel C.invol A
  frob : A → A
  minus : A → A
  frob_zero : frob abel.origin = abel.origin
  minus_zero : minus abel.origin = abel.origin
  acts : ∀ z, abel.d (pairF C.F z) = frob (abel.d z)
  twists : ∀ z, abel.d (pairF (twist C) z) = minus (abel.d z)
  quadratic : BitGenusQuadraticPoints.Presentation I frob minus

omit [Fact p.Prime] in
theorem solve {x t y : ℤ} (sum : x+t = 2*((p:ℤ)+1))
    (one : x^2 + y + 2 = 2 * orderValue p a b + (x+t))
    (other : t^2 + y + 2 = 2 * orderValue p (-a) b + (t+x)) :
    x = (p:ℤ)+1-a ∧ y = (p:ℤ)^2+1-(a^2-2*(b+2*(p:ℤ))) := by
  unfold orderValue at one other
  have first : x = (p:ℤ)+1-a := by
    apply mul_left_cancel₀ (by positivity : (4:ℤ)*((p:ℤ)+1) ≠ 0)
    linear_combination one - other - (x-t-2*((p:ℤ)+1))*sum
  refine ⟨first,?_⟩
  linear_combination one + sum - (x+((p:ℤ)+1-a))*first

theorem counts [NeZero p] {C : Curve} {I : Pairs p a b} (R : Regular p a b)
    (J : Jacobian C I) :
    (Nat.card (Points C 1) : ℤ) = (p:ℤ)+1-a ∧
    (Nat.card (Points C 2) : ℤ) = (p:ℤ)^2+1-(a^2-2*(b+2*(p:ℤ))) := by
  let : Finite (Fix C.F) := C.finite 1 (by decide)
  let : Finite (Fix (C.F ∘ C.F)) := C.finite 2 (by decide)
  let : Finite (Fix (twist C ∘ twist C)) := by rw [twist_square]; infer_instance
  let : Finite (Fix (twist C)) := Finite.of_injective
    (fun x => (⟨x.val,(congrArg (twist C) x.2).trans x.2⟩ : Fix (twist C ∘ twist C)))
    (fun _ _ e => Subtype.ext (congrArg (fun z : Fix (twist C ∘ twist C) => z.val) e))
  let : Finite (Anti C.F C.invol) := Finite.of_equiv _ (anti C).symm
  let : Finite (Anti (twist C) C.invol) := Finite.of_equiv _ (antiTwist C).symm
  obtain ⟨E⟩ := line_points (p := p)
  let : Finite (Fix (line p)) := Finite.of_equiv _ E
  have sum := double C.square C.comm J.cover J.base J.onto J.fibers
  have size : Nat.card (Option (Base p)) = p + 1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_option,ZMod.card]
  rw [Nat.card_congr (anti C),← Nat.card_congr E,size] at sum
  obtain ⟨⟨rational⟩,⟨twisted⟩⟩ := BitGenusQuadraticPoints.both R J.quadratic
  have plus := (congrArg (fun n : ℕ => (n:ℤ)) (Nat.card_congr rational)).trans
    (BitGenusLatticeQuotient.orders R I).1
  have minus := (congrArg (fun n : ℕ => (n:ℤ)) (Nat.card_congr twisted)).trans
    (BitGenusLatticeQuotient.orders R I).2
  have neg : InBox p (-a) b := ⟨neg_le_neg R.box.2.1,(by have := R.box.1; omega),R.box.2.2.1.neg,R.box.2.2.2⟩
  let : Finite (Fix J.frob) := (Nat.card_ne_zero.mp (by
    intro eq
    rw [eq,Nat.cast_zero] at plus
    exact (BitGenusLatticeQuotient.positive R.large R.box).ne plus)).2
  let : Finite (Fix J.minus) := (Nat.card_ne_zero.mp (by
    intro eq
    rw [eq,Nat.cast_zero] at minus
    exact (BitGenusLatticeQuotient.positive R.large neg).ne minus)).2
  have one := count J.abel C.square C.comm J.acts J.frob_zero
  have other := count J.abel C.square (twist_comm C) J.twists J.minus_zero
  rw [Nat.card_congr (anti C)] at one
  rw [Nat.card_congr (antiTwist C),twist_square] at other
  apply solve (t := Nat.card (Fix (twist C)))
  · exact_mod_cast sum
  · rw [← plus]
    exact_mod_cast one
  · rw [← minus]
    exact_mod_cast other

end BitGenusTwistCounts
set_option linter.hashCommand false in
#print axioms BitGenusTwistCounts.counts
