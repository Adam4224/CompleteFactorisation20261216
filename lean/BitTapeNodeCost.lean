module

public import BitTapeNodeRun
public import BitTapePanelMean

@[expose] public section

/-! The node takes polynomial overhead in the input length per
sample in expectation, including samples that launch the simulator. -/
noncomputable section
namespace BitTape.Node
open BitYFeasible (Small)
open NativeLiteralPrimeTest (test)
open scoped ENNReal
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000

def budget (P : Engine) (N : ℕ) := 6*(2*Panel.base P N*(1+2*N.size)+1+1)+(6+2*allowance N)
theorem budget_small (P : Engine) : Small Nat.size (budget P) := by
  have x : Small Nat.size Nat.size := .scale
  have y := x.add (.const 2)
  have a := ((Small.const 2).mul (y.pow (Panel.degree P))).mul ((Small.const 1).add ((Small.const 2).mul x))
  exact ((Small.const 6).mul ((a.add (.const 1)).add (.const 1))).add
    ((Small.const 6).add ((Small.const 2).mul (y.pow small_fee.choose)))

theorem ratio {b c : ℕ} {q : ℝ} (pos : 0<q) (le : q≤1) {e : ℝ≥0∞}
    (h : e≤ENNReal.ofReal (((b:ℝ)+1)/q)) :
    6*e+↑c ≤ ENNReal.ofReal (((6*(b+1)+c:ℕ):ℝ)/q) := by
  calc
    _ ≤ 6*ENNReal.ofReal (((b:ℝ)+1)/q)+↑c := by gcongr
    _ = ENNReal.ofReal (6*(((b:ℝ)+1)/q)+c) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by norm_num)]
      norm_num
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      push_cast
      rw [←mul_div_assoc,div_add' _ _ _ pos.ne']
      exact div_le_div_of_nonneg_right
        (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) le)) pos.le

theorem retry (P : Engine) {N : ℕ} (pos : 0<N) (q : 0<Panel.probability P N) :
    attempts P N ≤ ENNReal.ofReal (((Panel.meanPrice P N:ℝ)+1)/Panel.probability P N) := by
  refine ((Panel.bound P pos).ready.affine.expected_le q le_rfl).trans ?_
  apply ENNReal.ofReal_le_ofReal
  simp only [Nat.cast_one,one_mul]
  have a := ENNReal.toReal_mono (by finiteness) (Panel.average P pos)
  rw [ENNReal.toReal_natCast] at a
  exact div_le_div_of_nonneg_right (add_le_add a le_rfl) q.le

theorem cost (P : Engine) (pr : ∀ N, test N=true ↔ Nat.Prime N) :
    ∃ d : ℕ, ∀ N : ℕ, 1<N → DFS.RunsNode (block P) N
      (ENNReal.ofReal (((N.size:ℝ)+2)^d / Panel.probability P N)) := by
  obtain ⟨d,h⟩ := budget_small P
  refine ⟨d,?_⟩
  intro N large
  have pos : 0<N := by omega
  have q := Panel.positive P large (pr N)
  have a := retry P pos q
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top a
  apply (splitter P pos (pr N) fin).mono
  refine (ratio q (Panel.prob_le P N) a).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ q.le
  have b : 6*(Panel.meanPrice P N+1)+(6+2*allowance N) ≤ (N.size+2)^d := by
    apply le_trans _ (h N)
    unfold budget Panel.meanPrice
    have := Panel.count_le pos
    gcongr
  exact_mod_cast b

end BitTape.Node
#print axioms BitTape.Node.cost
