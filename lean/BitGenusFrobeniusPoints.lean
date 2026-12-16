module

public import BitGenusAffineLang

@[expose] public section

/-! A trivializing affine coordinate change identifies points over each
finite extension with fixed points of the corresponding iterate of the
semilinear Frobenius. All counts use the actual field embeddings. -/
noncomputable section
namespace BitGenusFrobeniusPoints
open Polynomial CantorRawQuinticOrbit CantorPointCountBase CantorPointCountField
open CantorPointCountFibres BitGenusAffineLang
open scoped Polynomial Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {K k : Type*} [Field K] [Field k]

def act (m : Move K) (P : K × K) : K × K :=
  ((m.2.1 : K) * P.1 + m.2.2, (m.1 : K)⁻¹ * P.2)

theorem act_compose (m n : Move K) (P : K × K) :
    act (compose m n) P = act m (act n P) := by
  simp only [act, compose, Units.val_mul, mul_inv]
  apply Prod.ext <;> dsimp only <;> ring

theorem act_identity (P : K × K) : act identity P = P := by simp [act,identity]

def action (m : Move K) : (K × K) ≃ (K × K) where
  toFun := act m
  invFun := act (reverse m)
  left_inv P := by rw [← act_compose, composeLeft, act_identity]
  right_inv P := by rw [← act_compose, composeRight, act_identity]

theorem on_curve (m : Move K) (f : K[X]) (P : K × K) :
    (act m P).2 ^ 2 = f.eval (act m P).1 ↔ P.2 ^ 2 = (transform m f).eval P.1 := by
  rw [evalTransform]
  dsimp only [act]
  have nz := pow_ne_zero 2 (Units.ne_zero m.1)
  rw [mul_pow, inv_pow, ← mul_right_inj' nz, ← mul_assoc, mul_inv_cancel₀ nz, one_mul]

def power (p : ℕ) (P : K × K) : K × K := (P.1 ^ p, P.2 ^ p)

/-- Semilinear action on the affine chart. The single point at infinity
is fixed and is counted separately. -/
def step (p : ℕ) (m : Move K) (P : K × K) : K × K := act m (power p P)

abbrev Fixed (p : ℕ) (d : Move K) (f : K[X]) (n : ℕ) :=
  {P : K × K // P.2 ^ 2 = f.eval P.1 ∧ (step p d)^[n] P = P}

def count (p : ℕ) (d : Move K) (f : K[X]) (n : ℕ) : ℕ :=
  Nat.card (Fixed p d f n) + 1

theorem power_iterate (p n : ℕ) (P : K × K) :
    (power p)^[n] P = power (p^n) P := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [power, pow_succ, pow_mul]

variable {p : ℕ} [Fact p.Prime] [CharP K p]

theorem power_act (m : Move K) (P : K × K) :
    power p (act m P) = act (moveMap (frobenius K p) m) (power p P) := by
  change (frobenius K p ((m.2.1 : K) * P.1 + m.2.2),
    frobenius K p ((m.1 : K)⁻¹ * P.2)) = _
  rw [map_add, map_mul, map_mul, map_inv₀]
  rfl

theorem semiconj {t d : Move K} (eq : compose d (moveMap (frobenius K p) t) = t) :
    Function.Semiconj (act t) (power p) (step p d) := by
  intro P
  rw [step, power_act, ← act_compose, eq]

/-- Descent on points over the closure. -/
def fixedEquiv {f : K[X]} {t d : Move K}
    (eq : compose d (moveMap (frobenius K p) t) = t) (n : ℕ) :
    {P : K × K // P.2 ^ 2 = (transform t f).eval P.1 ∧ power (p^n) P = P} ≃ Fixed p d f n :=
  (action t).subtypeEquiv (by
    intro P
    change _ ↔ (act t P).2 ^ 2 = f.eval (act t P).1 ∧ (step p d)^[n] (act t P) = act t P
    rw [on_curve, ← (semiconj eq).iterate_right n P, power_iterate]
    exact and_congr_right fun _ => (action t).injective.eq_iff.symm)

/-- The fixed coordinates are precisely the two coordinates of an affine
point over the finite field of that cardinality. -/
theorem base_change [Finite k] (i : k →+* K) (g : k[X]) {q : ℕ} (size : Nat.card k = q) :
    Nonempty (AffinePoint g ≃
      {P : K × K // P.2 ^ 2 = (g.map i).eval P.1 ∧ power q P = P}) := by
  let pts := {P : K × K // P.2 ^ 2 = (g.map i).eval P.1 ∧ power q P = P}
  have fixed (x : k) : (i x)^q = i x := (fixed_iff i size _).mpr ⟨x,rfl⟩
  let enc : AffinePoint g → pts := fun P =>
    ⟨(i P.1.1,i P.1.2), by
      refine ⟨?_,Prod.ext (fixed _) (fixed _)⟩
      dsimp only
      rw [← map_pow, P.2, eval_map, eval₂_at_apply]⟩
  refine ⟨Equiv.ofBijective enc ⟨?_,?_⟩⟩
  · intro P Q e
    apply Subtype.ext
    exact Prod.ext (i.injective (congrArg (fun R : pts => R.val.1) e))
      (i.injective (congrArg (fun R : pts => R.val.2) e))
  · rintro ⟨⟨x,y⟩,curve,fix⟩
    obtain ⟨u,rfl⟩ := (fixed_iff i size x).mp (congrArg Prod.fst fix)
    obtain ⟨v,rfl⟩ := (fixed_iff i size y).mp (congrArg Prod.snd fix)
    have h : v^2 = g.eval u := by
      apply i.injective
      rw [map_pow, ← eval₂_at_apply, ← eval_map]
      exact curve
    exact ⟨⟨(u,v),h⟩, Subtype.ext rfl⟩

theorem fixed_count [Finite k] (i : k →+* K) {f : K[X]} {t d : Move K} {g : k[X]} {n : ℕ}
    (size : Nat.card k = p^n) (model : g.map i = transform t f)
    (eq : compose d (moveMap (frobenius K p) t) = t) :
    Nat.card (AffinePoint g) + 1 = count p d f n := by
  obtain ⟨e⟩ := base_change i g size
  rw [model] at e
  exact congrArg (· + 1) (Nat.card_congr (e.trans (fixedEquiv eq n)))

theorem both_counts [NeZero p] (j : Ext p →+* K) {f : K[X]} {t d : Move K}
    {g : (Base p)[X]} (model : g.map (j.comp (lift p)) = transform t f)
    (eq : compose d (moveMap (frobenius K p) t) = t) :
    projectiveCountOne g = count p d f 1 ∧ projectiveCountTwo g = count p d f 2 := by
  refine ⟨fixed_count _ (by rw [pow_one]; exact Nat.card_zmod p) model eq, ?_⟩
  exact fixed_count j (g := g.map (lift p)) (GaloisField.card p 2 (by decide))
    (by rw [map_map, model]) eq

end BitGenusFrobeniusPoints
set_option linter.hashCommand false in
#print axioms BitGenusFrobeniusPoints.both_counts
