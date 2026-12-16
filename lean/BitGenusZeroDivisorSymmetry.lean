module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

/-! Astra 6.2. Reflection on actual zeros counted with analytic multiplicity. -/
noncomputable section
namespace BitGenusZeroDivisorSymmetry

open Filter
open scoped Topology ComplexConjugate

abbrev Roots (G : ℂ → ℂ) := {z : ℂ // G z = 0}

def Indices (G : ℂ → ℂ) (analytic : ∀ z, AnalyticAt ℂ G z) :=
  Σ z : Roots G, Fin (analyticOrderNatAt G z.val)

def root {G : ℂ → ℂ} {analytic : ∀ z, AnalyticAt ℂ G z} (i : Indices G analytic) : ℂ :=
  i.1.val

private theorem order_finite {G : ℂ → ℂ} (analytic : ∀ z, AnalyticAt ℂ G z)
    (nonzero : ∃ z, G z ≠ 0) (z : ℂ) : analyticOrderAt G z ≠ ⊤ := by
  intro top
  have localZero := analyticOrderAt_eq_top.mp top
  have whole : AnalyticOnNhd ℂ G Set.univ := fun x _ => analytic x
  have all := whole.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z) localZero
  obtain ⟨x,hx⟩ := nonzero
  exact hx (all (Set.mem_univ x))

private theorem reflected_order_nat {G : ℂ → ℂ} (analytic : ∀ z, AnalyticAt ℂ G z)
    (fe : ∀ z, G (1-z) = G z) {z : ℂ} {n : ℕ} (ord : analyticOrderAt G z = ↑n) :
    analyticOrderAt G (1-z) = ↑n := by
  obtain ⟨g, hga, hg0, loc⟩ := (analytic z).analyticOrderAt_eq_natCast.mp ord
  let reflect : ℂ → ℂ := fun w => 1-w
  have rr : reflect (1-z) = z := sub_sub_cancel 1 z
  have ra : AnalyticAt ℂ reflect (1-z) :=
    analyticAt_const.sub analyticAt_id
  have ga : AnalyticAt ℂ (g ∘ reflect) (1-z) := (rr.symm ▸ hga).comp ra
  let c : ℂ := (-1:ℂ)^n
  apply (analytic (1-z)).analyticOrderAt_eq_natCast.mpr
  refine ⟨fun w => c*g (reflect w), analyticAt_const.mul ga, ?_, ?_⟩
  · change c*g (reflect (1-z)) ≠ 0
    rw [rr]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hg0
  · have ht : Tendsto reflect (𝓝 (1-z)) (𝓝 z) := by
      simpa only [rr] using ra.continuousAt.tendsto
    filter_upwards [ht.eventually loc] with w hw
    change G (reflect w) = (reflect w-z)^n • g (reflect w) at hw
    rw [← fe w, ← show reflect w = 1-w from rfl, hw]
    have neg : reflect w-z = -1*(w-(1-z)) := by dsimp [reflect]; ring
    simp only [neg, mul_pow, smul_eq_mul]
    dsimp [c]
    ring

theorem reflected_order {G : ℂ → ℂ} (analytic : ∀ z, AnalyticAt ℂ G z)
    (nonzero : ∃ z, G z ≠ 0) (fe : ∀ z, G (1-z) = G z) (z : ℂ) :
    analyticOrderAt G (1-z) = analyticOrderAt G z := by
  have hn : (↑(analyticOrderNatAt G z) : ENat) = analyticOrderAt G z :=
    Nat.cast_analyticOrderNatAt (order_finite analytic nonzero z)
  exact (reflected_order_nat analytic fe hn.symm).trans hn

def reflectionRoots {G : ℂ → ℂ} (fe : ∀ z, G (1-z) = G z) : Roots G ≃ Roots G where
  toFun z := ⟨1-z.val, (fe z.val).trans z.property⟩
  invFun z := ⟨1-z.val, (fe z.val).trans z.property⟩
  left_inv z := Subtype.ext (sub_sub_cancel 1 z.val)
  right_inv z := Subtype.ext (sub_sub_cancel 1 z.val)

/-- The functional equation preserves the entire multiplicity index. -/
def reflection {G : ℂ → ℂ} (analytic : ∀ z, AnalyticAt ℂ G z)
    (nonzero : ∃ z, G z ≠ 0) (fe : ∀ z, G (1-z) = G z) :
    Indices G analytic ≃ Indices G analytic :=
  Equiv.sigmaCongr (reflectionRoots fe) fun z =>
    finCongr (congrArg ENat.toNat (reflected_order analytic nonzero fe z.val).symm)

theorem reflection_root {G : ℂ → ℂ} (analytic : ∀ z, AnalyticAt ℂ G z)
    (nonzero : ∃ z, G z ≠ 0) (fe : ∀ z, G (1-z) = G z)
    (i : Indices G analytic) :
    root (reflection analytic nonzero fe i) = 1-root i := rfl

private theorem multiplicity_pos {G : ℂ → ℂ} (analytic : ∀ z, AnalyticAt ℂ G z)
    (nonzero : ∃ z, G z ≠ 0) (z : Roots G) : 0 < analyticOrderNatAt G z.val := by
  apply Nat.pos_of_ne_zero
  intro zero
  obtain ⟨g, _, hg0, loc⟩ :=
    ((analytic z.val).analyticOrderNatAt_eq_iff (order_finite analytic nonzero z.val)).mp zero
  exact hg0 (by simpa [z.property] using loc.self_of_nhds.symm)

theorem conjugate_root {G : ℂ → ℂ} (conjugates : ∀ z, G (conj z) = conj (G z))
    (z : Roots G) : G (conj z.val) = 0 := by
  rw [conjugates,z.property,map_zero]

/-- Conjugation gives an actual root in the indexed family, independently
of the copy chosen for the original root. -/
theorem exists_conjugate_index {G : ℂ → ℂ} (analytic : ∀ z, AnalyticAt ℂ G z)
    (nonzero : ∃ z, G z ≠ 0) (conjugates : ∀ z, G (conj z) = conj (G z))
    (i : Indices G analytic) : ∃ j : Indices G analytic, root j = conj (root i) := by
  let w : Roots G := ⟨conj (root i),conjugate_root conjugates i.1⟩
  exact ⟨⟨w,⟨0,multiplicity_pos analytic nonzero w⟩⟩,rfl⟩

end BitGenusZeroDivisorSymmetry

set_option linter.hashCommand false in
#print axioms BitGenusZeroDivisorSymmetry.reflection_root
set_option linter.hashCommand false in
#print axioms BitGenusZeroDivisorSymmetry.exists_conjugate_index
