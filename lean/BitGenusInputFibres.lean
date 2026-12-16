module

public import LPPPrimaryPolynomial
public import PublishedFibrePointCounts

@[expose] public section

/-! Astra 6.2. The genus-two input on the full raw coefficient population,
and its reduction using the native conductor polynomial theorem. -/
noncomputable section

namespace BitGenusInputFibres
open CantorPointCountField CantorPointCountFibres CantorRawQuinticFibre
open GuardedCantorRecognition
open scoped Polynomial Classical

def centralOrders (p : ℕ) : Finset ℕ :=
  (Finset.range (2*p^2+1)).filter fun t =>
    (p:ℝ)^2-(p:ℝ)*Real.sqrt p/2 ≤ (t:ℝ) ∧
      (t:ℝ) ≤ (p:ℝ)^2+(p:ℝ)*Real.sqrt p/2

theorem memCentralOrders {p t : ℕ} (large : 8100<p) :
    t ∈ centralOrders p ↔
      (p:ℝ)^2-(p:ℝ)*Real.sqrt p/2 ≤ (t:ℝ) ∧
        (t:ℝ) ≤ (p:ℝ)^2+(p:ℝ)*Real.sqrt p/2 := by
  rw [centralOrders,Finset.mem_filter,Finset.mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have p1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1≤p by omega)
  have p0 : (0:ℝ) ≤ p := by positivity
  have root_le : Real.sqrt (p:ℝ) ≤ p := by
    have sq : (p:ℝ) ≤ (p:ℝ)^2 := by nlinarith only [mul_nonneg p0 (sub_nonneg.mpr p1)]
    simpa only [Real.sqrt_sq p0] using Real.sqrt_le_sqrt sq
  have bound : (t:ℝ) ≤ 2*(p:ℝ)^2 := by
    nlinarith only [h.2,mul_le_mul_of_nonneg_left root_le p0,sq_nonneg (p:ℝ)]
  have tn : t≤2*p^2 := by exact_mod_cast bound
  omega

def badOrders (p : ℕ) [Fact p.Prime] [NeZero p] [Fact (1<p)] : Finset ℕ :=
  (centralOrders p).filter fun t => ((orderFibre p t).card:ℝ) < GuardedCantorRecognition.multiplicity p

theorem published_iff_badOrders : PublishedFibres ↔
    ∀ (p : ℕ) [NeZero p] [Fact p.Prime] [Fact (1<p)], 8100<p → (badOrders p).card≤p := by
  constructor
  · intro published p _ _ _ large
    obtain ⟨curves,errors,cap,good,fibres⟩ := published p large
    refine (Finset.card_le_card (s := badOrders p) (t := errors) ?_).trans cap
    intro t ht
    obtain ⟨ht,small⟩ := Finset.mem_filter.mp ht
    obtain ⟨low,high⟩ := (memCentralOrders large).mp ht
    by_contra absent
    have subset : (curves.filter (fun f => GuardedCantorPopulation.orderOf f=t)) ⊆
        orderFibre p t := by
      intro f hf
      obtain ⟨mem,order⟩ := Finset.mem_filter.mp hf
      exact memOrderFibre.mpr ⟨(good f mem).1,(good f mem).2,order⟩
    have count : ((curves.filter (fun f => GuardedCantorPopulation.orderOf f=t)).card:ℝ) ≤
        ((orderFibre p t).card:ℝ) := by exact_mod_cast Finset.card_le_card subset
    exact (not_lt_of_ge ((fibres t low high absent).trans count)) small
  · intro count p _ _ _ large
    refine ⟨allModels p,badOrders p,count p large,fun _ hf => memAllModels.mp hf,?_⟩
    intro t low high absent
    apply le_of_not_gt
    intro small
    exact absent (Finset.mem_filter.mpr ⟨(memCentralOrders large).mpr ⟨low,high⟩,small⟩)

theorem pointCount_iff_badOrders : LPPPointCountFibres ↔
    ∀ (p : ℕ) [NeZero p] [Fact p.Prime] [Fact (1<p)], 8100<p → (badOrders p).card≤p :=
  ⟨fun h => published_iff_badOrders.mp (publishedFibres h),
    fun h => PublishedFibrePointCounts.convert (published_iff_badOrders.mpr h)⟩

theorem pointCount_of_primary
    (stark : LPPStarkGeometry.Proposition42)
    (rosser : LPPPrimeProduct59.RosserSchoenfeld)
    (picard : LPPActualClassNumber.PicardFormulaInput)
    (geometry : LPPGeometryTransfer.PlaneInput) : LPPPointCountFibres :=
  PublishedFibrePointCounts.convert (LPPPrimaryPolynomial.published stark rosser picard geometry)

end BitGenusInputFibres

set_option linter.hashCommand false in
#print axioms BitGenusInputFibres.pointCount_iff_badOrders
set_option linter.hashCommand false in
#print axioms BitGenusInputFibres.pointCount_of_primary
