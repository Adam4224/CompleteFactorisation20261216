module

public import GuardedEllipticTrial

@[expose] public section

/-! Astra 6.2. Exact fibres of the original elliptic triple over short
Weierstrass coefficients. Each nonsingular model occurs once per affine
point. The point at infinity is accounted for separately. -/

noncomputable section

namespace FastEllipticModelFibres
open GuardedEllipticTrial GuardedEllipticArithmetic WeierstrassCurve.Affine
open scoped Classical BigOperators

variable {K : Type*} [Field K] [Finite K]

abbrev AffineLocus (W : WeierstrassCurve K) :=
  {xy : K × K // W.toAffine.Equation xy.1 xy.2}

abbrev Coefficients (K : Type*) [Field K] [Finite K] (P : ℕ → Prop) :=
  {ab : K × K // (model ab.1 ab.2).Δ ≠ 0 ∧
    P (Nat.card (model ab.1 ab.2).toAffine.Point)}

abbrev Raw (K : Type*) [Field K] [Finite K] (P : ℕ → Prop) :=
  {t : Draw K // t.curve.Δ ≠ 0 ∧ P (Nat.card t.curve.toAffine.Point)}

theorem modelEquation (a b x y : K) :
    (model a b).toAffine.Equation x y ↔ y^2 = x^3 + a*x + b := by
  rw [equation_iff]
  simp only [model, WeierstrassCurve.toAffine, zero_mul, add_zero, zero_add]

theorem uniqueConstant {a b x y : K} (eq : (model a b).toAffine.Equation x y) :
    (⟨a,x,y⟩ : Draw K).B = b := by
  have e := (modelEquation a b x y).mp eq
  dsimp [Draw.B]
  rw [e]
  ring

def rawEquiv (P : ℕ → Prop) :
    Raw K P ≃ (Σ ab : Coefficients K P, AffineLocus (model ab.1.1 ab.1.2)) where
  toFun t := ⟨⟨(t.1.A,t.1.B),t.2⟩,⟨(t.1.x,t.1.y),onCurve t.1⟩⟩
  invFun v := by
    obtain ⟨⟨⟨a,b⟩,good⟩,⟨⟨x,y⟩,eq⟩⟩ := v
    refine ⟨⟨a,x,y⟩,?_⟩
    change (model a (⟨a,x,y⟩ : Draw K).B).Δ ≠ 0 ∧
      P (Nat.card (model a (⟨a,x,y⟩ : Draw K).B).toAffine.Point)
    rw [uniqueConstant eq]
    exact good
  left_inv t := by cases t with | mk t ht => cases t; rfl
  right_inv v := by
    obtain ⟨⟨⟨a,b⟩,good⟩,⟨⟨x,y⟩,eq⟩⟩ := v
    have hb : (⟨a,x,y⟩ : Draw K).B = b := uniqueConstant eq
    subst b
    rfl

def pointEquiv (W : WeierstrassCurve K) (smooth : W.Δ ≠ 0) :
    W.toAffine.Point ≃ Unit ⊕ AffineLocus W where
  toFun
    | .zero => .inl ()
    | .some (x := x) (y := y) nonsing => .inr ⟨(x,y),nonsing.1⟩
  invFun
    | .inl _ => .zero
    | .inr ⟨(x,y),eq⟩ => .some x y ((W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero smooth).mp eq)
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with ⟨⟨⟩⟩ | ⟨⟨x,y⟩,eq⟩ <;> rfl

theorem cardAffine (W : WeierstrassCurve K) (smooth : W.Δ ≠ 0) :
    Nat.card (AffineLocus W) = Nat.card W.toAffine.Point - 1 := by
  letI := Fintype.ofFinite K
  letI := Fintype.ofFinite W.toAffine.Point
  have eq := Nat.card_congr (pointEquiv W smooth)
  simp only [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_unit] at eq ⊢
  omega

instance finiteCoefficients (P : ℕ → Prop) : Finite (Coefficients K P) :=
  Finite.of_injective Subtype.val Subtype.val_injective

instance finiteRaw (P : ℕ → Prop) : Finite (Raw K P) := by
  letI : Finite (Draw K) := Finite.of_injective (fun t : Draw K => (t.A,t.x,t.y))
    (by intro a b eq; cases a; cases b; cases eq; rfl)
  exact Finite.of_injective Subtype.val Subtype.val_injective

noncomputable scoped instance coeffFintype (P : ℕ → Prop) : Fintype (Coefficients K P) :=
  Fintype.ofFinite _

theorem cardRaw (P : ℕ → Prop) :
    Nat.card (Raw K P) =
      ∑ ab : Coefficients K P, (Nat.card (model ab.1.1 ab.1.2).toAffine.Point - 1) := by
  letI := Fintype.ofFinite K
  letI : Fintype (Raw K P) := Fintype.ofFinite _
  have eq := Nat.card_congr (rawEquiv (K := K) P)
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma] at eq
  rw [Nat.card_eq_fintype_card,eq]
  apply Finset.sum_congr rfl
  intro ab _
  rw [← Nat.card_eq_fintype_card, cardAffine _ ab.2.1]

#print axioms modelEquation
#print axioms rawEquiv
#print axioms cardAffine
#print axioms cardRaw

end FastEllipticModelFibres
