module

public import BitYProbeCountLength
public import BitYFeasibleLoop

@[expose] public section

/-! A reverse pass receives the index in forward order and a materialized
answer for the remaining suffix. No closure chain is constructed. -/
namespace BitYProbeCount
open BitXCode BitYFeasible BitYCost
variable {S : Type} {e : S → T} {w n : S → ℕ}

def suffixIn (e : S → T) (n : S → ℕ) (r : S → ℕ → T) (u : Index n) :=
  stepInput (e u.1) u.2.val (r u.1 (u.2.val+1))

theorem suffixFold (r : S → ℕ → T) (count : Num e w n) (len : Small w n)
    (endStep : Fast e w (fun s => r s (n s)))
    (step : Fast (suffixIn e n r) (fun u => w u.1) (fun u => r u.1 u.2.val)) :
    Fast e w (fun s => r s 0) := by
  let x := fun s i => r s (n s-i)
  have initial : Fast e w (fun s => x s 0) := endStep
  have next : Fast (inputs e n x) (fun u => w u.1) (fun u => x u.1 (u.2.val+1)) := by
    let v := fun u : Index n => (⟨u.1,n u.1-(u.2.val+1),by have := u.2.isLt; omega⟩ : Index n)
    have base' := base e w n x
    have i := BitYFeasible.index e x len
    have k := (count.bind (fun u : Index n => u.1) base').sub (i.add (.const 1))
    have t := state e w n x
    have tail : Fast (inputs e n x) (fun u => w u.1)
        (fun u => r (v u).1 ((v u).2.val+1)) := by
      convert t using 1
      funext u
      dsimp [x,v]
      rw [show n u.1-(u.2.val+1)+1=n u.1-u.2.val by have := u.2.isLt; omega]
    exact Fast.bind v (base'.pair (k.fast.pair tail)) step
  simpa only [x,Nat.sub_self] using Fast.iterate (x:=x) count len initial next

def rowIn (e : S → T) (n : S → ℕ) (u : Index n) := T.pair (e u.1) (num u.2.val)
def packList (a : List T) := a.foldr T.pair T.nil
def tab {m : ℕ} (f : Fin m → T) := packList (List.ofFn f)

theorem tabulate (v : ∀ s, Fin (n s) → T) (count : Num e w n) (len : Small w n)
    (get : Fast (rowIn e n) (fun u => w u.1) (fun u => v u.1 u.2)) :
    Fast e w (fun s => tab (v s)) := by
  let r := fun s i => packList ((List.ofFn (v s)).drop i)
  apply suffixFold r count len
  · have eq : (fun s => r s (n s)) = (fun _ : S => T.nil) := by
      funext s
      dsimp only [r]
      rw [List.drop_eq_nil_of_le (show (List.ofFn (v s)).length ≤ n s by simp)]
      rfl
    rw [eq]
    exact Fast.const .nil
  · have src : Fast (suffixIn e n r) (fun u => w u.1)
        (fun u => .pair (e u.1) (.pair (num u.2.val) (r u.1 (u.2.val+1)))) := .input
    have head := Fast.bind id (src.left.pair src.right.left) get
    have eq : (fun u : Index n => r u.1 u.2.val) =
        (fun u : Index n => T.pair (v u.1 u.2) (r u.1 (u.2.val+1))) := by
      funext u
      dsimp only [r]
      rw [List.drop_eq_getElem_cons (show u.2.val < (List.ofFn (v u.1)).length by simp),
        List.getElem_ofFn]
      rfl
    rw [eq]
    exact head.pair src.right.right

end BitYProbeCount
#print axioms BitYProbeCount.tabulate
