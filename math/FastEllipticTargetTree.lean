module

public import FastEllipticTreeGate
public import FastEllipticTargetDispatch
import all FastEllipticTreeGate

@[expose] public section

/-! Astra 6.2. The high gate on its existing base and residual tapes,
with its unchanged workload and a single elliptic order estimate. -/
noncomputable section
namespace FastEllipticTargetTree
open FastEllipticTreeGate FastEllipticDispatch FastEllipticTargetOnly
open SmallFactorTreePrice SmallFactorAdaptive
open GuardedCantorRecognition FifthPrintedGateWiring
open Finset Filter
open private baseUnit fastUnit countBound pairBudget from FastEllipticTreeGate
open scoped Classical BigOperators Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000
theorem combinedDyadic (rh : RiemannHypothesis) (fibres : PublishedFibres)
    {c : ℝ} (c0 : 0<c) (models : TargetTriples c) :
    ∃ baseMin yMin : ℕ, ∀ (cap B base y L a : ℕ) (pos : 0<a) (le : a≤cap),
      baseMin≤base → yMin≤y → base≤y → 0<B →
      (∀ p : ℕ,p.Prime → base<p → p∣a → p≤y → ¬NumericalPrimeBands.bad p) →
      ∀ (primeTest : ℕ→Bool), (∀ r,primeTest r=decide r.Prime) →
      2^(128*L)*count (fun t : GateTape cap B base y L =>
        ¬SmallPart.safe y (combined primeTest cap B base y L a pos le t))≤
        (4*a.size)*Fintype.card (GateTape cap B base y L) := by
  obtain ⟨base0,basePrice⟩ := eventually_atTop.mp (SmallFactorDispatcher.returnedDyadic rh fibres)
  obtain ⟨base1,y0,fastPrice⟩ := FastEllipticTargetDispatch.localDyadic c0 models
  refine ⟨max base0 base1,y0,?_⟩
  intro cap B base y L a pos le baseGe yGe byCut B0 good primeTest correct
  let s := 2^(128*L)
  let bad (g : BaseCoins cap base L) := ¬SmallPart.safe base (baseTree cap base L a pos le g)
  let miss (g : BaseCoins cap base L) (f : FastCoins cap B y L) :=
    ¬SmallPart.safe y (combined primeTest cap B base y L a pos le (g,f))
  have baseGe0 : base0≤base := (le_max_left _ _).trans baseGe
  have baseGe1 : base1≤base := (le_max_right _ _).trans baseGe
  have baseB : s*count bad≤(2*a.size)*Fintype.card (BaseCoins cap base L) := by
    have h := treePrice (K:=fun v => SmallFactorBranch.Blocks v base L)
      (B:=cap) (y:=base) (s:=s) (fun v vp => SmallFactorDispatcher.next v base L vp)
      (fun _ => True) (fun _ _ => trivial) (baseUnit base L) (fun v vp _ => basePrice base baseGe0 v L vp)
      cap a pos le le trivial
    exact h.trans (Nat.mul_le_mul_right _ (chargeBits pos))
  have each (g : BaseCoins cap base L) : s*count (miss g)≤
      (2*a.size+(if bad g then s else 0))*Fintype.card (FastCoins cap B y L) := by
    by_cases b : bad g
    · rw [if_pos b]
      exact (Nat.mul_le_mul_left _ (countBound _)).trans
        (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    · rw [if_neg b,Nat.add_zero]
      let first := baseTree cap base L a pos le g
      let r := (SmallPart.extract base first).2
      have orig : SmallPart.safe base first := by simpa only [bad,not_not,first] using b
      have rp : 0<r := FastEllipticMergedReport.residualPositive base first
      have small : r≤a := Nat.le_of_dvd pos (FastEllipticMergedReport.residualDvd base first)
      have rl : r≤cap := small.trans le
      have eligibleR : eligible base y r := residualEligible first orig good
      have priced := treePrice (K:=Block B y L) (B:=cap) (y:=y) (s:=s)
        (fun v vp => next primeTest B y L v vp) (eligible base y)
        (fun h dvd => inherits h dvd) (fastUnit primeTest B y L)
        (fun v vp ok => fastPrice base B y L v vp baseGe1 yGe B0 ok primeTest correct)
        cap r rp rl rl eligibleR
      have event : miss g = (fails (fun v vp => next primeTest B y L v vp) (y:=y) (h:=cap) rp rl) := by
        funext f
        apply propext
        dsimp only [miss, combined, fails]
        rw [FastEllipticMergedReport.completeness byCut]
        rfl
      rw [event]
      refine priced.trans (Nat.mul_le_mul_right _ ((chargeBits rp).trans ?_))
      exact Nat.mul_le_mul_left _ (Nat.size_le_size small)
  have h := pairBudget bad miss s (2*a.size) (2*a.size) baseB (fun g => by
    by_cases bg : bad g
    · simpa only [if_pos bg] using each g
    · simpa only [if_neg bg] using each g)
  have eq : 2*a.size+2*a.size=4*a.size := by omega
  rw [eq] at h
  exact h

theorem gateSixteenth (rh : RiemannHypothesis) (fibres : PublishedFibres)
    {c : ℝ} (c0 : 0<c) (models : TargetTriples c) :
    ∃ baseMin yMin : ℕ, ∀ (N cap B base y a : ℕ) (pos : 0<a) (le : a≤cap),
      baseMin≤base → yMin≤y → base≤y → 0<B → a.size≤3*B →
      (∀ p : ℕ,p.Prime → base<p → p∣a → p≤y → ¬NumericalPrimeBands.bad p) →
      ∀ (primeTest : ℕ→Bool), (∀ r,primeTest r=decide r.Prime) →
      16*(incompleteTrees N y (report primeTest cap B base y B a pos le)).card≤
        Fintype.card (GateTape cap B base y B) := by
  obtain ⟨baseMin,yMin,price⟩ := combinedDyadic rh fibres c0 models
  refine ⟨baseMin,yMin,?_⟩
  intro N cap B base y a pos le baseGe yGe byCut B0 fit good primeTest correct
  let miss := fun t : GateTape cap B base y B =>
    ¬SmallPart.safe y (combined primeTest cap B base y B a pos le t)
  have sub : incompleteTrees N y (report primeTest cap B base y B a pos le) ⊆ univ.filter miss := by
    intro t ht
    have no := (mem_filter.mp ht).2.2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro ok
    exact no ⟨_,rfl,ok⟩
  have pay : 2^(128*B)*count miss≤4*a.size*Fintype.card (GateTape cap B base y B) :=
    price cap B base y B a pos le baseGe yGe byCut B0 good primeTest correct
  have sizePos : 0<a.size := Nat.size_pos.mpr pos
  have cardEq : (univ.filter miss).card=count miss := by
    unfold count
    congr 1
    ext i
    simp only [mem_filter]
  have last := sixteenFromDyadic (bitConfidence B0 fit) sizePos pay
  rw [←cardEq] at last
  exact (Nat.mul_le_mul_left 16 (Finset.card_le_card sub)).trans last

end FastEllipticTargetTree
#print axioms FastEllipticTargetTree.combinedDyadic
#print axioms FastEllipticTargetTree.gateSixteenth
