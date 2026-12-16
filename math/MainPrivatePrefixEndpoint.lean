module

public import MainPrivatePrefixMass
public import MainPrivateEpochSuccess

@[expose] public section

/-! Astra 6.2. The five actual counter events use precisely the
prefixes of the counted tagged prime windows. -/
noncomputable section
namespace MainPrivatePrefixEndpoint
open Finset KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow
open MainPrivateScreenRepresented MainPrivateScreenScan MainPrivateCounterReserve
open MainPrivatePrefixCount MainPrivatePrefixMass MainPrivateEpochSuccess MainPrivateStoppedClassLaw
open scoped Classical BigOperators
set_option maxRecDepth 15000
set_option maxHeartbeats 2500000

def before (j : Fin 5) : Finset (Fin 5) := univ.filter (fun i => i.val<j.val)

theorem before_card (j : Fin 5) : (before j).card=j.val := by
  fin_cases j <;> decide

theorem prefix_iff (N a : ℕ) (j : Fin 5) :
    prefixReady N a printedOrder j ↔ ∀ i∈before j,truePass N a i := by
  fin_cases j <;> simp [prefixReady,printedOrder,before,Fin.forall_fin_succ]
  all_goals tauto

theorem pass_iff (N a : ℕ) :
    allPass N a printedOrder ↔ ∀ i : Fin 5,truePass N a i := by
  have all : ∀ i : Fin 5,i∈printedOrder := by decide
  exact ⟨fun h i => h i (all i),fun h i _ => h i⟩

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

private theorem prefix_event (I T : Classes u v) (j : Fin 5) :
    prefixClass j (I*T^2) ↔ classEquiv.symm (I*T^2)∈quotaForms (u*v) (before j) := by
  unfold prefixClass quotaForms
  rw [canonical_norm,prefix_iff]
  simp only [mem_filter,mem_univ,true_and]

private theorem launch_event (I T : Classes u v) :
    launchClass (I*T^2) ↔ classEquiv.symm (I*T^2)∈quotaForms (u*v) univ := by
  unfold launchClass quotaForms
  rw [canonical_norm,pass_iff]
  simp only [mem_filter,mem_univ,true_and,true_implies]

theorem window_mass {k : ℕ} (hK : cap (u*v)≤2^k) (I : Classes u v) (j : Fin 5)
    (forms : ((quotaForms (u*v) (before j)).card:ℝ)≤capCost (u*v)*(∏ i∈before j,price (u*v) i))
    (classLower : (cap (u*v):ℝ)/(56*((KalaiOuterAcceptance.scale (u*v):ℝ)+1)^3)
        ≤ (Fintype.card (Reduced (u*v)):ℝ))
    (capPos : 0<cap (u*v)) :
    singleMass hK (fun T : Classes u v => prefixClass j (I*T^2)) ≤
      prefixCost (u*v) (before j) := by
  have e := funext (fun T => propext (prefix_event I T j))
  rw [e]
  exact prefix_bound hK _ forms classLower capPos I

theorem launch_mass {k : ℕ} (hK : cap (u*v)≤2^k) (I : Classes u v)
    (forms : ((quotaForms (u*v) univ).card:ℝ)≤capCost (u*v)*(∏ i : Fin 5,price (u*v) i))
    (classLower : (cap (u*v):ℝ)/(56*((KalaiOuterAcceptance.scale (u*v):ℝ)+1)^3)
        ≤ (Fintype.card (Reduced (u*v)):ℝ))
    (capPos : 0<cap (u*v)) :
    singleMass hK (fun T : Classes u v => launchClass (I*T^2)) ≤ prefixCost (u*v) univ := by
  have e := funext (fun T => propext (launch_event I T))
  rw [e]
  exact prefix_bound hK _ forms classLower capPos I

end MainPrivatePrefixEndpoint
