module

public import BitYFeasibleLoop

@[expose] public section

namespace BitYFeasible
open BitXCode
variable {S : Type} {w f b : S → ℕ} {e : S → T} {x : S → ℕ → ℕ}

abbrev frame (e : S → T) (f : S → ℕ) (x : S → ℕ → ℕ) :=
  inputs e f (fun s i => num (x s i))

theorem Num.recursion (len : Num e w f) (count : Small w f) (width : Small w b)
    (lim : ∀ s i, i ≤ f s → (x s i).size ≤ b s)
    (init : Num e w (fun s => x s 0))
    (step :
      Fast (frame e f x) (fun u => w u.1) (fun u => e u.1) →
      Num (frame e f x) (fun u => w u.1) (fun u => u.2.val) →
      Num (frame e f x) (fun u => w u.1) (fun u => x u.1 u.2.val) →
      Num (frame e f x) (fun u => w u.1) (fun u => x u.1 (u.2.val+1))) :
    Num e w (fun s => x s (f s)) := by
  have prev : Num (frame e f x) (fun u => w u.1) (fun u => x u.1 u.2.val) :=
    ⟨(width.pull (fun u : Index f => u.1)).mono fun u => lim _ _ u.2.isLt.le,state _ _ _ _⟩
  have next := step (base _ _ _ _) (index _ _ count) prev
  exact ⟨width.mono fun s => lim s _ le_rfl,
    Fast.iterate (x:=fun s i => num (x s i)) len count init.fast next.fast⟩

theorem Num.eq (h : Num e w f) (eq : ∀ s, f s = b s) : Num e w b :=
  funext eq ▸ h

end BitYFeasible

#print axioms BitYFeasible.Num.recursion
