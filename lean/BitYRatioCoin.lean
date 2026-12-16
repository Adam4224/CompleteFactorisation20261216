module

public import BitYRatioSeries

@[expose] public section

/-! The acceptance numerator is computed by one polynomially priced
program for all scales, including scale zero. The numerical exponent
uses the bit width of the precision parameter. -/
namespace BitYRatio
open BitXCode BitYFeasible BitYMetadata
open DyadicCoefficientDraw
set_option maxRecDepth 23000
set_option maxHeartbeats 4400000
variable {S : Type} {e : S → T} {w j σ : S → ℕ} {v : S → ℤ}

theorem reciprocal (q : Num e w σ) : R e w (fun s => (σ s:ℚ)⁻¹) := by
  have a := q.branch (.const 0) (.const 0) (.const 1)
  have b := q.branch (.const 0) (.const 1) q
  refine ⟨_,_,BitYMetadata.cast a,b,fun s => ?_,fun s => ?_⟩
  · split <;> omega
  · dsimp only
    by_cases z : σ s = 0
    · simp [z]
    · simp [z,one_div]

theorem power_size (i : ℕ) : 2^i.size ≤ 2*(i+1) := by
  cases h : i.size with
  | zero => simp; omega
  | succ k =>
    have lower : 2^k ≤ i := Nat.le_of_not_gt (fun lt => by have := Nat.size_le.mpr lt; omega)
    rw [pow_succ]
    omega

theorem budgets (n : Num e w j) (low : Small w j) :
    (Num e w (fun s => bits (j s)) ∧ Small w (fun s => bits (j s))) ∧
    (Num e w (fun s => terms (j s)) ∧ Small w (fun s => terms (j s))) ∧
    (Num e w (fun s => stages (j s)) ∧ Small w (fun s => stages (j s))) := by
  have b := (Num.const 16).mul (n.power 12)
  have sb := (Small.const 16).mul (low.pow 12)
  have h := ((Num.const 20).mul n.size).add (.const 5)
  have sh := ((Small.const 20).mul n.width).add (.const 5)
  refine ⟨⟨b,sb⟩,⟨(b.add h).add (.const 10),(sb.add sh).add (.const 10)⟩,
    ⟨(Num.const 2).pow h sh,?_⟩⟩
  have z : Small w (fun s => 2^(j s).size) :=
    ((Small.const 2).mul (low.add (.const 1))).mono (fun _ => power_size _)
  refine ((z.pow 20).mul (.const (2^5))).mono ?_
  intro s
  simp only [stages,halvings,pow_add,show 20*(j s).size = (j s).size*20 by omega,pow_mul]
  exact le_rfl

theorem numerator (scale : Num e w σ) (n : Num e w j) (low : Small w j) (z : Signed e w v) :
    Num e w (fun s => coins (σ s) (j s) (v s)) := by
  obtain ⟨⟨b,sb⟩,⟨t,st⟩,⟨m,sm⟩⟩ := budgets n low
  have div : R e w (fun s => (v s:ℚ)/(σ s:ℚ)) :=
    ((R.int z).mul (reciprocal scale)).eq (fun _ => (div_eq_mul_inv _ _).symm)
  have arg := ((pi t st).mul (div.pow (.const 2) (.const 2))).div m
    (by intro s; unfold stages; positivity)
  exact (((R.const 2).pow b sb).mul ((lower arg t st).pow m sm)).floor

end BitYRatio
#print axioms BitYRatio.numerator
