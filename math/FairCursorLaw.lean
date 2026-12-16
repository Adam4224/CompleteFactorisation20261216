module

public import LiteralRectangleFront

@[expose] public section

/-! Astra 6.2. Relate a stopped fair reader to a native program which
returns a value and its unread input. A subsequent native program may
depend on any reached value, even when their type is infinite. -/
namespace FairCursorLaw
open FairStoppedSuffix FairStoppedSuffix.Reader

abbrev Cursor (α : Type*) := List Bool → α × List Bool

def pureValue (v : α) : Cursor α := fun xs=>(v,xs)

def chain (p : Cursor α) (k : α→Cursor β) : Cursor β :=
  fun xs=>let z:=p xs; k z.1 z.2

def fits (r : Reader α) (p : Cursor α) :=
  ∃ B : ℕ,∀ w : List Bool,B≤w.length → r.read w=some (p w)

theorem pure_fits (v : α) : fits (.done v) (pureValue v) :=
  ⟨0,fun _ _=>rfl⟩

def leafMax (r : Reader α) (k : α→ℕ) : ℕ :=
  match r with
  | .done a=>k a
  | .draw l u=>max (leafMax l k) (leafMax u k)

theorem leaf_bound (r : Reader α) (k : α→ℕ) {w rest : List Bool} {v : α}
    (h : r.read w = some (v,rest)) : k v≤leafMax r k := by
  induction r generalizing w with
  | done x => simp only [Reader.read,Option.some.injEq,Prod.mk.injEq] at h;rw [←h.1];rfl
  | draw l u il iu =>
    cases w with
    | nil => contradiction
    | cons b w =>
      cases b
      · exact (il h).trans (le_max_left _ _)
      · exact (iu h).trans (le_max_right _ _)

theorem bind_fits (r : Reader α) (p : Cursor α) (h : fits r p)
    (k : α→Reader β) (q : α→Cursor β) (more : ∀x,fits (k x) (q x)) :
    fits (r.bind k) (chain p q) := by
  classical
  choose K bound using more
  obtain ⟨B,first⟩:=h
  refine ⟨B+r.depth+leafMax r K,fun w room=>?_⟩
  have early:=first w (by omega)
  obtain ⟨x,rest,hx⟩ : ∃x rest,p w=(x,rest) := ⟨_,_,Prod.mk.eta.symm⟩
  rw [hx] at early
  have cost:=LiteralIntervalRetry.consumed r w rest x early
  have reached:=leaf_bound r K early
  rw [execute_bind,early]
  simpa only [chain,hx] using bound x rest (by omega)

def mapped (r : Reader α) (g : α→β) := r.bind fun x=>.done (g x)

theorem map_fits {r : Reader α} {p : Cursor α} (h : fits r p) (g : α→β) :
    fits (mapped r g) (fun xs=>(g (p xs).1,(p xs).2)) := by
  obtain ⟨B,first⟩:=h
  refine ⟨B,fun w room=>?_⟩
  rw [mapped,execute_bind,first w room];rfl

theorem map_mean (r : Reader α) (g : α→β) (pay : β→ℝ) :
    (mapped r g).mean pay=r.mean (fun x=>pay (g x)) := mean_bind _ _ _

theorem uniform_mono (n : ℕ) (f g : List Bool→ℝ) (h : ∀w : List Bool,w.length=n→f w≤g w) :
    uniform n f≤uniform n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    have l:=ih (fun w=>f (false::w)) (fun w=>g (false::w)) (fun w hw=>h _ (by simp [hw]))
    have r:=ih (fun w=>f (true::w)) (fun w=>g (true::w)) (fun w hw=>h _ (by simp [hw]))
    exact div_le_div_of_nonneg_right (add_le_add l r) (by norm_num)

theorem original {r : Reader α} {p : Cursor α} (same : fits r p) (pay : α→ℝ) :
    ∃B : ℕ, ∀m,B≤m→uniform m (fun w=>pay (p w).1)=r.mean pay := by
  obtain ⟨B,first⟩:=same
  refine ⟨max B r.depth,fun m hm=>?_⟩
  have law:=uniform_suffix r m 0 ((le_max_right _ _).trans hm) (fun a _=>pay a)
  simp only [Nat.add_zero,uniform] at law
  rw [←law]
  apply le_antisymm <;> apply uniform_mono <;> intro w hw <;>
    simp only [first w (hw ▸ ((le_max_left _ _).trans hm)),le_refl]

theorem compare {r : Reader α} {p : Cursor α} {s : Reader β} {q : Cursor β}
    (left : fits r p) (right : fits s q) (f : α→ℝ) (g : β→ℝ)
    (h : ∀w,f (p w).1≤g (q w).1) : r.mean f≤s.mean g := by
  obtain ⟨A,u⟩:=original left f
  obtain ⟨B,v⟩:=original right g
  rw [←u (max A B) (le_max_left _ _),←v (max A B) (le_max_right _ _)]
  exact uniform_mono _ _ _ fun w _=>h w

end FairCursorLaw
set_option linter.hashCommand false in
#print axioms FairCursorLaw.bind_fits
set_option linter.hashCommand false in
#print axioms FairCursorLaw.original
