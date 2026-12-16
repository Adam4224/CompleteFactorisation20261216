module

public import BitYFeasible

@[expose] public section

/-! Polynomial closure for actual binary operations. In a power the
exponent must itself have a polynomial bound. -/
namespace BitYFeasible
open BitXCode BitXHeap.Tree BitYCost
variable {S : Type} {w f g u v : S → ℕ} {e : S → T}
set_option maxHeartbeats 2600000

theorem Small.max (a : Small w f) (b : Small w g) : Small w (fun s => Max.max (f s) (g s)) :=
  (a.add b).mono fun _ => by omega

namespace Num

theorem add (a : Num e w f) (b : Num e w g) : Num e w (fun s => f s + g s) := by
  refine ⟨((a.width.max b.width).add (.const 1)).mono fun _ => BitYArithmetic.size_add _ _,?_⟩
  obtain ⟨p,_,hp,h⟩ := a.fast
  obtain ⟨q,_,hq,l⟩ := b.fast
  have price : Small w (fun s => 15*(f s).size + 64*(g s).size + 24) := (((Small.const 15).mul a.width).add ((Small.const 64).mul b.width)).add (.const 24)
  refine ⟨.app (.app addCode p) q,_,(hp.add hq).add price,?_⟩
  intro s c
  obtain ⟨_,le,ha⟩ := h s c
  obtain ⟨_,lt,hb⟩ := l s c
  exact Within.mono (BitYArithmetic.add_counted ha hb) (by omega)

theorem sub (a : Num e w f) (b : Num e w g) : Num e w (fun s => f s - g s) := by
  refine ⟨a.width.mono fun _ => Nat.size_le_size (Nat.sub_le _ _),?_⟩
  obtain ⟨p,_,hp,h⟩ := a.fast
  obtain ⟨q,_,hq,l⟩ := b.fast
  have price : Small w (fun s => 15*(f s).size + 106*(g s).size + 68) := (((Small.const 15).mul a.width).add ((Small.const 106).mul b.width)).add (.const 68)
  refine ⟨.app (.app subCode p) q,_,(hp.add hq).add price,?_⟩
  intro s c
  obtain ⟨_,le,ha⟩ := h s c
  obtain ⟨_,lt,hb⟩ := l s c
  exact Within.mono (BitYArithmetic.sub_counted ha hb) (by omega)

theorem mul (a : Num e w f) (b : Num e w g) : Num e w (fun s => f s * g s) := by
  refine ⟨(a.width.add b.width).mono fun _ => BitYArithmetic.size_mul _ _,?_⟩
  obtain ⟨p,_,hp,h⟩ := a.fast
  obtain ⟨q,_,hq,l⟩ := b.fast
  have price : Small w (fun s => (f s).size*(64*(g s).size+60)+22) := (a.width.mul (((Small.const 64).mul b.width).add (.const 60))).add (.const 22)
  refine ⟨.app (.app mulCode p) q,_,(hp.add hq).add price,?_⟩
  intro s c
  obtain ⟨_,le,ha⟩ := h s c
  obtain ⟨_,lt,hb⟩ := l s c
  exact Within.mono (BitYArithmetic.mul_counted ha hb) (by omega)

theorem div (a : Num e w f) (b : Num e w g) : Num e w (fun s => f s / g s) := by
  refine ⟨a.width.mono fun _ => Nat.size_le_size (Nat.div_le_self _ _),?_⟩
  obtain ⟨p,_,hp,h⟩ := a.fast
  obtain ⟨q,_,hq,l⟩ := b.fast
  have price : Small w (fun s => BitYArithmetic.divCost (f s) (g s)+31) := by
    unfold BitYArithmetic.divCost
    exact (a.width.mul (((Small.const 159).mul (a.width.mono fun _ => min_le_left _ _)).add
      (.const 192))).add (.const 31)
  refine ⟨.app (.app divCode p) q,_,(hp.add hq).add price,?_⟩
  intro s c
  obtain ⟨_,le,ha⟩ := h s c
  obtain ⟨_,lt,hb⟩ := l s c
  exact Within.mono (BitYArithmetic.div_counted ha hb) (by omega)


theorem pow (a : Num e w f) (b : Num e w g) (small : Small w g) :
    Num e w (fun s => f s ^ g s) := by
  have width : Small w (fun s => (f s ^ g s).size) :=
    ((small.mul a.width).add (.const 1)).mono fun _ => BitYArithmetic.size_pow _ _
  refine ⟨width,?_⟩
  obtain ⟨p,_,hp,h⟩ := a.fast
  obtain ⟨q,_,hq,l⟩ := b.fast
  have price : Small w (fun s => BitYArithmetic.powCost (f s) (g s)) := by
    have r := (Small.const 1).max width
    have step := ((Small.const 2).mul (r.mul (((Small.const 64).mul r).add (.const 60)))).add (.const 77)
    exact (b.width.mul step).add (.const 18)
  refine ⟨.app (.app powCode p) q,_,(hp.add hq).add price,?_⟩
  intro s c
  obtain ⟨_,le,ha⟩ := h s c
  obtain ⟨_,lt,hb⟩ := l s c
  exact Within.mono (BitYArithmetic.pow_counted ha hb) (by omega)

theorem power (a : Num e w f) (n : ℕ) : Num e w (fun s => f s ^ n) :=
  a.pow (.const n) (.const n)

theorem branch (a : Num e w f) (b : Num e w g) (yes : Num e w u) (no : Num e w v) :
    Num e w (fun s => if f s ≤ g s then u s else v s) := by
  refine ⟨(yes.width.max no.width).mono (fun s => by split <;> omega),?_⟩
  obtain ⟨p,_,hp,h⟩ := a.fast
  obtain ⟨q,_,hq,l⟩ := b.fast
  obtain ⟨y,_,hy,ey⟩ := yes.fast
  obtain ⟨z,_,hz,ez⟩ := no.fast
  have fee := ((hp.add hq).add ((Small.const 38).mul a.width)).add (.const 37)
  refine ⟨.branch (.app (.app leCode p) q) z y,_,(fee.add (hy.max hz)).add (.const 1),?_⟩
  intro s c
  obtain ⟨_,le,ha⟩ := h s c
  obtain ⟨_,lt,hb⟩ := l s c
  obtain ⟨_,bound,ev⟩ := BitYArithmetic.le_counted ha hb
  dsimp only
  split
  next pos =>
    rw [decide_eq_true pos] at ev
    exact (Within.yes (exact_cost ev) (ey s c)).mono (by omega)
  next neg =>
    rw [decide_eq_false neg] at ev
    exact (Within.no (exact_cost ev) (ez s c)).mono (by omega)

end Num
end BitYFeasible

#print axioms BitYFeasible.Num.pow
#print axioms BitYFeasible.Num.branch
