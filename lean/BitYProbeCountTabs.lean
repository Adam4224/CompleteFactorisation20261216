module

public import BitYProbeCountOptions

@[expose] public section

namespace BitYProbeCount
open BitXCode BitYFeasible BitYCost
set_option maxHeartbeats 2000000
set_option maxRecDepth 13000
variable {S : Type} {e : S → T} {w m n : S → ℕ}

theorem fstFast {x : S → T} (h : Fast e w x) : Fast e w (fun s => (x s).left) := by
  obtain ⟨p,_,hp,t⟩ := h
  exact ⟨.fst p,_,hp.add (.const 1),fun s c => (t s c).fst⟩

theorem sndFast {x : S → T} (h : Fast e w x) : Fast e w (fun s => (x s).right) := by
  obtain ⟨p,_,hp,t⟩ := h
  exact ⟨.snd p,_,hp.add (.const 1),fun s c => (t s c).snd⟩

theorem dropFast {x : S → T} (h : Fast e w x) (l : Num e w n) (sn : Small w n) :
    Fast e w (fun s => T.right^[n s] (x s)) := by
  let y := fun s (i : ℕ) => T.right^[i] (x s)
  apply Fast.iterate (x:=y) l sn h
  simp only [y,Function.iterate_succ_apply']
  exact sndFast (state e w n y)

theorem tab_get {d : ℕ} (v : Fin d → T) (i : Fin d) :
    (T.right^[i.val] (tab v)).left = v i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      rw [tab,List.ofFn_succ]
      rfl
    | succ i =>
      rw [tab,List.ofFn_succ,Fin.val_succ,Function.iterate_succ_apply]
      exact ih (fun j => v j.succ) i

theorem tabGet {v : ∀ s, Fin (n s) → T} (h : Fast e w (fun s => tab (v s)))
    (i : ∀ s, Fin (n s)) (l : Num e w (fun s => (i s).val)) (sn : Small w n) :
    Fast e w (fun s => v s (i s)) := by
  have got := fstFast (dropFast h l (sn.mono (fun s => (i s).isLt.le)))
  simpa only [tab_get] using got

theorem tagFast {α : S → Type} {f : ∀ s, α s → T} {o : ∀ s, Option (α s)}
    (x : Fast e w (fun s => maybe (f s) (o s))) :
    Fast e w (fun s => .bit (o s).isSome) := by
  obtain ⟨p,_,hp,t⟩ := x
  refine ⟨.branch p (.literal .nil) (.literal (.bit true)),_,hp.add (.const 2),?_⟩
  intro s c
  have v := t s c
  dsimp only at v ⊢
  cases eq : o s with
  | none =>
    rw [eq] at v
    exact Within.no v .literal
  | some a =>
    rw [eq] at v
    exact Within.yes v .literal

theorem fastAgree {x y : S → T} (h : Fast e w x) (eq : ∀ s, x s=y s) : Fast e w y :=
  funext eq ▸ h

end BitYProbeCount
#print axioms BitYProbeCount.tabGet
