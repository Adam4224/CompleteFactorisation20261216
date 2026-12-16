module

public import BitYProbeCountWalkPlan
public import BitYProbeCountFactor

@[expose] public section

namespace BitYProbeCount
open BitXCode BitYFeasible BitYPre BitYCost BitCantorDenseCoefficients
open BitCantorDenseDegree (degree)
open BitProbeDenseTree (State push leaf)
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {S : Type} {e : S → T} {w p : S → ℕ} {g : ∀ s, Dense (ZMod (p s))}
    {t : ∀ s, State (p s)}

theorem empty_test {x : ∀ s, List (Dense (ZMod (p s)))}
    (h : Fast e w (fun s => pendingTree (x s))) :
    Fast e w (fun s => .bit (x s).isEmpty) := by
  obtain ⟨q,_,hq,l⟩ := h
  refine ⟨.branch q (.literal (.bit true)) (.literal .nil),_,hq.add (.const 2),?_⟩
  intro s c
  have r := l s c
  dsimp only at r ⊢
  cases hx : x s with
  | nil =>
    rw [hx] at r
    exact Within.no r .literal
  | cons a b =>
    rw [hx] at r
    exact Within.yes r .literal

theorem first_coeff (m : Modulus e w p) (a : DW e w p g) :
    Coeff e w p (fun s => coeff (g s) 0) := by
  refine ⟨(fstFast a.fast).output_eq fun s => ?_⟩
  cases g s with
  | nil =>
    change T.nil = residue (p s) 0
    rw [residue_pos (m.pos s),ZMod.val_zero,num_zero]
  | cons x y => rfl

theorem coeff_neg {a : ∀ s, ZMod (p s)} (m : Modulus e w p) (x : Coeff e w p a) :
    Coeff e w p (fun s => -(a s)) := by
  obtain ⟨q,_,hq,t⟩ := m.num.fast
  obtain ⟨r,_,hr,u⟩ := x.fast
  have fee := (Small.const 700).mul ((m.num.width.add (.const 1)).pow 2)
  exact ⟨.app (.app zmodNegCode q) r,_,((hq.add hr).add fee).add (.const 19),
    fun s c => mod_neg_counted (m.pos s) (t s c) (u s c)⟩

theorem push_run (hp : ∀ s, Fact (p s).Prime) (m : Modulus e w p) (a : DW e w p g)
    (state : Fast e w (fun s => stateTree (t s))) :
    Fast e w (fun s => stateTree (@push (p s) (hp s) (g s) (t s))) := by
  unfold stateTree at state
  have d := a.deg m
  have high := (a.fast.pair state.left).pair state.right
  have root := (coeff_neg m (first_coeff m a)).fast
  have low := state.left.pair (root.pair state.right)
  have h := chooseBit (leBit (.const 2) d) high (chooseBit (eqBit d (.const 1)) low state)
  refine h.output_eq fun s => ?_
  let _ := hp s
  simp only [decide_eq_true_eq,push,leaf]
  by_cases hi : 2 ≤ degree (g s)
  · simp only [hi,ite_true]
    rfl
  · by_cases eq : degree (g s)=1 <;> simp only [hi,eq,ite_true,ite_false] <;> rfl

end BitYProbeCount
#print axioms BitYProbeCount.push_run
