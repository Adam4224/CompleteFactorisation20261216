module

public import BitYProbeCountRecur
public import BitYProbeCountPrime
public import BitYPreDenseOps

@[expose] public section

namespace BitYProbeCount
open BitYFeasible BitYPre BitXCode BitYCost
open BitCantorDenseCoefficients (Dense)
variable {S : Type} {e : S → T} {w n k : S → ℕ}

theorem leBit (x : Num e w n) (y : Num e w k) :
    Fast e w (fun s => .bit (decide (n s≤k s))) := by
  obtain ⟨p,_,hp,h⟩ := x.fast
  obtain ⟨q,_,hq,j⟩ := y.fast
  refine ⟨.app (.app leCode p) q,_,((hp.add hq).add ((Small.const 38).mul x.width)).add (.const 37),?_⟩
  intro s c
  obtain ⟨_,a,b⟩ := h s c
  obtain ⟨_,f,d⟩ := j s c
  exact Within.mono (BitYArithmetic.le_counted b d) (by omega)

def lengthLoop : T := .branch .arg (.literal .nil) (.app succCode (.app .self (.snd .arg)))

theorem length_count {α : Type} (f : α → T) (a : List α) (c : T) :
    Within lengthLoop (.pair (a.foldr (fun x z => .pair (f x) z) T.nil) (.pair lengthLoop c))
      (num a.length) (a.length*(15*a.length.size+18)+4) := by
  induction a with
  | nil =>
    simp only [List.length_nil,List.foldr_nil,num_zero]
    exact (Within.no Within.arg Within.literal).mono (by decide)
  | cons x a ih =>
    rw [List.length_cons,List.foldr_cons,Nat.succ_mul a.length]
    obtain ⟨_,l,r⟩ := Within.app Within.self (Within.arg.right (x:=f x)) ih
    have h := BitYArithmetic.succ_counted r
    have sz := Nat.size_le_size (show a.length ≤ a.length+1 by omega)
    have := Nat.mul_le_mul_left a.length (show 15*a.length.size+18 ≤ 15*(a.length+1).size+18 by omega)
    exact (Within.yes Within.arg h).mono (by omega)

structure DW (e : S → T) (w n : S → ℕ) (a : ∀ s, Dense (ZMod (n s))) : Prop where
  len : Small w (fun s => (a s).length)
  fast : Fast e w (fun s => denseTree (a s))

variable {a : ∀ s, Dense (ZMod (n s))}

theorem DW.length (h : DW e w n a) : Num e w (fun s => (a s).length) := by
  apply Num.of_small h.len
  obtain ⟨p,_,hp,j⟩ := h.fast
  refine ⟨.app (.lam lengthLoop) p,_,
    (((Small.const 1).add hp).add ((h.len.mul (((Small.const 15).mul h.len.bits).add
      (.const 18))).add (.const 4))).add (.const 1),?_⟩
  exact fun s c => .app .lam (j s c) (length_count (residue (n s)) (a s) _)

end BitYProbeCount
#print axioms BitYProbeCount.DW.length
