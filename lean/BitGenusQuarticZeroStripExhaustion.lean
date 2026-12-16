module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! Astra 6.2. Regroup an absolutely convergent series over objects with
finite support, by allowing larger finite sets of labels. -/
noncomputable section
namespace BitGenusQuarticZeroStripExhaustion

open Filter
open scoped Topology BigOperators

theorem tendsto_supported {ι β G : Type*} [NormedAddCommGroup G] [CompleteSpace G]
    (support : β → Finset ι) (f : β → G) (hf : Summable (fun b => ‖f b‖)) :
    Tendsto (fun s : Finset ι => ∑' b : {b : β // support b ⊆ s}, f b.val)
      atTop (𝓝 (∑' b, f b)) := by
  classical
  let term (s : Finset ι) (b : β) := if support b ⊆ s then f b else 0
  have pointwise (b : β) : Tendsto (fun s => term s b) atTop (𝓝 (f b)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (support b)] with s hs
    exact (if_pos hs).symm
  have uniform : ∀ᶠ s in atTop, ∀ b, ‖term s b‖ ≤ ‖f b‖ := by
    apply Filter.Eventually.of_forall
    intro s b
    by_cases h : support b ⊆ s
    · simp [term,h]
    · simp [term,h]
  have limit := tendsto_tsum_of_dominated_convergence hf pointwise uniform
  apply limit.congr'
  apply Filter.Eventually.of_forall
  intro s
  change (∑' b : β, term s b) = ∑' b : ({b : β | support b ⊆ s} : Set β), f b.val
  rw [tsum_subtype]
  apply tsum_congr
  intro b
  by_cases h : support b ⊆ s <;> simp [term,h]

theorem sum_geometric_box {ι : Type*} [Fintype ι] (q : ι→ℂ) (hq : ∀ i, ‖q i‖<1)
    (summable : Summable (fun e : ι→ℕ => ∏ i, q i ^ e i)) :
    (∑' e : ι→ℕ, ∏ i, q i ^ e i) = ∏ i, (1-q i)⁻¹ := by
  classical
  let boxes (s : Finset ℕ) := Fintype.piFinset (fun _ : ι => s)
  have cofinal : Tendsto boxes atTop atTop := by
    apply tendsto_atTop.2
    intro t
    let coordinates := t.biUnion (fun e => Finset.univ.image e)
    filter_upwards [eventually_ge_atTop coordinates] with s hs
    intro e he
    refine Fintype.mem_piFinset.mpr fun i => hs ?_
    exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have sum := summable.hasSum.comp cofinal
  have local_limit (i : ι) : Tendsto (fun s : Finset ℕ => ∑ n ∈ s, q i ^ n)
      atTop (𝓝 ((1-q i)⁻¹)) := hasSum_geometric_of_norm_lt_one (hq i)
  have prod := tendsto_finsetProd (Finset.univ : Finset ι) (fun i _ => local_limit i)
  have same : (fun s : Finset ℕ => ∑ e ∈ boxes s, ∏ i, q i ^ e i) =
      (fun s : Finset ℕ => ∏ i, ∑ n ∈ s, q i ^ n) := by
    funext s
    exact Finset.sum_prod_piFinset s (fun i n => q i ^ n)
  rw [←same] at prod
  exact tendsto_nhds_unique sum prod

end BitGenusQuarticZeroStripExhaustion

set_option linter.hashCommand false in
#print axioms BitGenusQuarticZeroStripExhaustion.tendsto_supported
set_option linter.hashCommand false in
#print axioms BitGenusQuarticZeroStripExhaustion.sum_geometric_box
