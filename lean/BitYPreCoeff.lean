module

public import BitYPreFeasible

@[expose] public section

/-! Polynomial residue operations as compositional fixed-tree programs. -/
namespace BitYPre

open BitXCode BitYCost BitYFeasible GuardedCantorArithmetic
open BitYArithmetic (divCost divCost_le gcdCost gcdStepCost)

variable {S U : Type} {e : S → T} {w n : S → ℕ}
variable {a b : ∀ s, ZMod (n s)} {x y : S → ℕ}

theorem Modulus.pos (m : Modulus e w n) (s : S) : 0<n s := lt_trans Nat.zero_lt_one (m.large s)

theorem _root_.BitYFeasible.Fast.let_pair {x y : S → T} (h : Fast e w x)
    (k : Fast (fun s => .pair (e s) (x s)) w y) : Fast e w y :=
  Fast.bind (w := w) (e := fun s => .pair (e s) (x s)) id (Fast.input.pair h) k

theorem _root_.BitYFeasible.Fast.ok_tree {A : S → Type} {a : ∀ s, A s} (enc : ∀ s, A s → T)
    (h : Fast e w (fun s => enc s (a s))) : Fast e w (fun s => resultTree (enc s) (.ok (a s))) :=
  (Fast.const (.tag 0)).pair (h.pair (Fast.const .nil))

theorem _root_.BitYFeasible.Fast.factor_tree {A : S → Type} {a : S → ℕ} (enc : ∀ s, A s → T)
    (h : Fast e w (fun s => num (a s))) : Fast e w (fun s => resultTree (enc s) (.factor (a s))) :=
  (Fast.const (.tag 1)).pair (h.pair (Fast.const .nil))

theorem Coeff.pull (h : Coeff e w n a) (r : U → S) :
    Coeff (e ∘ r) (w ∘ r) (n ∘ r) (fun s => a (r s)) := ⟨h.fast.pull r⟩

theorem Coeff.val (ctx : Modulus e w n) (c : Coeff e w n a) : Num e w (fun s => (a s).val) :=
  ⟨ctx.num.width.mono (fun s => residue_width (ctx.pos s) _),
    c.fast.output_eq (fun s => residue_pos (ctx.pos s) _)⟩

theorem Coeff.zero (ctx : Modulus e w n) : Coeff e w n (fun _ => 0) := by
  refine ⟨(Fast.const .nil).output_eq (fun s => ?_)⟩
  rw [residue_pos (ctx.pos s),ZMod.val_zero,num_zero]

theorem Coeff.ofNat (ctx : Modulus e w n) (c : Num e w x) : Coeff e w n (fun s => (x s : ZMod (n s))) := by
  obtain ⟨N,_,hn,en⟩ := ctx.num.fast
  obtain ⟨A,_,ha,ea⟩ := c.fast
  have fee := (c.width.mul (((Small.const 159).mul ctx.num.width).add (.const 192))).add (.const 50)
  refine ⟨.app (.app zmodNatCastCode N) A,_,(hn.add ha).add fee,?_⟩
  intro s ρ
  have le := divCost_le (le_refl (x s).size) (le_refl (n s).size)
  exact (residue_cast_counted (ctx.pos s) (en s ρ) (ea s ρ)).mono (by omega)

theorem Coeff.one (ctx : Modulus e w n) : Coeff e w n (fun _ => 1) := by
  simpa only [Nat.cast_one] using Coeff.ofNat ctx (Num.const 1)

theorem Coeff.eq (ctx : Modulus e w n) (c : Coeff e w n a) (d : Coeff e w n b) :
    Fast e w (fun s => .bit (decide (a s=b s))) := by
  obtain ⟨N,_,hn,en⟩ := ctx.num.fast
  obtain ⟨A,_,ha,ea⟩ := c.fast
  obtain ⟨B,_,hb,eb⟩ := d.fast
  have fee := ((Small.const 700).mul ((ctx.num.width.add (.const 1)).pow 2)).add (.const 18)
  refine ⟨.app (.app (.app zmodEqCode N) A) B,_,((hn.add ha).add hb).add fee,?_⟩
  intro s ρ
  exact mod_eq_counted (ctx.pos s) (en s ρ) (ea s ρ) (eb s ρ)

theorem _root_.BitYFeasible.Num.eq_test (a : Num e w x) (b : Num e w y) :
    Fast e w (fun s => .bit (decide (x s=y s))) := by
  obtain ⟨A,_,ha,ea⟩ := a.fast
  obtain ⟨B,_,hb,eb⟩ := b.fast
  have fee := ((Small.const 76).mul a.width).add (.const 100)
  refine ⟨.app (.app eqCode A) B,_,(ha.add hb).add fee,?_⟩
  intro s ρ
  have le := min_le_left (x s).size (y s).size
  exact (eq_apply (ea s ρ) (eb s ρ)).mono (by omega)

theorem _root_.BitYFeasible.Num.le_test (a : Num e w x) (b : Num e w y) :
    Fast e w (fun s => .bit (decide (x s≤y s))) := by
  obtain ⟨A,_,ha,ea⟩ := a.fast
  obtain ⟨B,_,hb,eb⟩ := b.fast
  have fee := ((Small.const 38).mul a.width).add (.const 37)
  refine ⟨.app (.app leCode A) B,_,(ha.add hb).add fee,?_⟩
  intro s ρ
  have le := min_le_left (x s).size (y s).size
  exact (le_apply (ea s ρ) (eb s ρ)).mono (by omega)

theorem _root_.BitYFeasible.Num.gcd (a : Num e w x) (b : Num e w y) : Num e w (fun s => Nat.gcd (x s) (y s)) := by
  have width := a.width.max b.width
  refine ⟨width.mono (fun s => ?_),?_⟩
  · by_cases z : x s=0
    · rw [z,Nat.gcd_zero_left]
      exact le_max_right _ _
    · exact (Nat.size_le_size (Nat.gcd_le_left (y s) (Nat.pos_of_ne_zero z))).trans (le_max_left _ _)
  obtain ⟨A,_,ha,ea⟩ := a.fast
  obtain ⟨B,_,hb,eb⟩ := b.fast
  have step := (width.mul (((Small.const 159).mul width).add (.const 192))).add (.const 48)
  have fee := (((a.width.add b.width).add (.const 1)).mul step).add (.const 20)
  refine ⟨.app (.app gcdCode A) B,_,(ha.add hb).add fee,?_⟩
  intro s ρ
  obtain ⟨i,hi,l⟩ := ea s ρ
  obtain ⟨j,hj,r⟩ := eb s ρ
  have run : Within (.app (.app gcdCode A) B) (.pair (e s) ρ) (num (Nat.gcd (x s) (y s)))
      (i+j+gcdCost (x s) (y s)) := BitYArithmetic.gcd_counted l r
  exact run.mono (by unfold gcdCost gcdStepCost; omega)

theorem residueInvSmall (h : Small w (fun s => (n s).size)) :
    Small w (fun s => residueInvCost (n s).size) := by
  unfold residueInvCost BitYArithmetic.xgcdCost BitYArithmetic.xgcdPrice BitYArithmetic.rowPrice
    BitYArithmetic.intMulCost BitYArithmetic.intDivCost
  have steps := (h.add h).add (.const 1)
  have coeff := (Small.const 1).add (steps.mul (h.add (.const 1)))
  have r := ((h.mul (((Small.const 64).mul coeff).add (.const 60))).add ((Small.const 30).mul (h.add coeff))).add (.const 96)
  have row := r.add ((Small.const 136).mul (coeff.add (h.add coeff)))
  have div := h.mul (((Small.const 159).mul h).add (.const 192))
  have one := (((Small.const 3).mul div).add ((Small.const 2).mul row)).add (.const 500)
  have signed := ((coeff.mul (((Small.const 159).mul h).add (.const 192))).add
    ((Small.const 136).mul (coeff.add h))).add (.const 186)
  exact (((steps.mul one).add (.const 35)).add signed).add (.const 8)

theorem Coeff.inv (ctx : Modulus e w n) (c : Coeff e w n a) : Coeff e w n (fun s => (a s)⁻¹) := by
  obtain ⟨N,_,hn,en⟩ := ctx.num.fast
  obtain ⟨A,_,ha,ea⟩ := c.fast
  have fee := (residueInvSmall ctx.num.width).add (.const 23)
  refine ⟨.app (.app zmodInvCode N) A,_,(hn.add ha).add fee,?_⟩
  intro s ρ
  exact mod_inv_counted (ctx.pos s) (en s ρ) (ea s ρ)

end BitYPre
