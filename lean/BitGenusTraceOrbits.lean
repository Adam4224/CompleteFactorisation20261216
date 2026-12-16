module

public import BitGenusThetaCounts
public import BitGenusTraceExtension

@[expose] public section

/-! The two tagged Frobenius counts give the size of the orbit space
over every finite extension, without assuming a projection. -/
noncomputable section
namespace BitGenusTraceDynamics
open LPPActualPicard LPPWeilBox BitGenusPeriodic BitGenusTheta BitGenusGeometricMark
open BitGenusDoubleCover
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} {I : Pairs p a b}

theorem orbit_count (R : Regular p a b) (ord : ¬(p:ℤ)∣b) (B : Rational I)
    {n : ℕ} (hn : 0 < n) :
    let C := B.curve R ord
    Nat.card (Points C n) + Nat.card (Anti (C.F^[n]) C.invol) = 2 * (p^n + 1) := by
  let D := B.divisor
  let h := B.stable
  obtain ⟨r,s,S⟩ := stage_pow R I hn
  have A := tower_abel D h (finite_fixed I R ord) hn (group_order R I ord S)
    (anti_order R I S ord) S.2.1
  have one : X D h n = expected ((p:ℝ)^n) r s := actual R ord B S
  have two : X D h (n+n) = expected (((p:ℝ)^n)^2) (next ((p:ℝ)^n) r) (next ((p:ℝ)^n) s) :=
    actual R ord B (step R I S)
  have eq : X D h n + T D h n = 2 * ((p:ℝ)^n + 1) := by
    have e := A.plus
    rw [one,two] at e
    rw [one]
    unfold expected order next at *
    linear_combination -e
  let u : D.S → D.S := (D.perm h)^[n]
  let e : Anti u D.flip ≃ Fix (D.flip ∘ u) :=
    { toFun := fun x => ⟨x.val,(congrArg D.flip x.2).trans (D.flip_flip x.val)⟩
      invFun := fun x => ⟨x.val,D.flip_flip.injective (x.2.trans (D.flip_flip x.val).symm)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change Nat.card (Fix u) + Nat.card (Anti u D.flip) = _
  rw [Nat.card_congr e]
  unfold X T at eq
  exact_mod_cast eq

theorem every_periodic (R : Regular p a b) (ord : ¬(p:ℤ)∣b) (B : Rational I)
    (x : (B.curve R ord).Point) : ∃ n : ℕ, 0 < n ∧ (B.curve R ord).F^[n] x = x := by
  change ↥B.divisor.S at x
  obtain ⟨n,hn,hx⟩ := x.val.property
  refine ⟨n,hn,?_⟩
  change (B.divisor.perm B.stable)^[n] x = x
  apply Subtype.ext
  rw [B.divisor.perm_iterate]
  apply Subtype.ext
  rw [iterate_val]
  exact hx

end BitGenusTraceDynamics
set_option linter.hashCommand false in
#print axioms BitGenusTraceDynamics.orbit_count
