module

public import BitXData

@[expose] public section

/-! Logical relations for well-founded calls. A callback is a closure,
not the evaluated result of a smaller call. Only applying it to an argument
and the erased proof triggers recursion. Neither the relation nor the
well-foundedness argument is queried by the evaluator. -/
namespace BitXCode
set_option autoImplicit false
universe u v
variable {α : Sort u}

/-- Look through the callback's argument and proof frames to find the
recursive closure, then call it at the new argument. -/
def delayedCall : T := .lam (.lam (.app (.snd (.snd (.snd .outer))) (index 1)))

private theorem delayed_realizes {R : Rel α} {r : α → α → Prop} {x : α}
    {C : (y : α) → r y x → Sort v} {Q : ∀ y a, Rel (C y a)}
    {f : ∀ y a, C y a} {body cap : T} (v : T)
    (ih : ∀ (y : α) (a : r y x) (u : T), R y u →
      Realizes (Q y a) (f y a) body (.pair u (.pair body cap))) :
    Realizes (Arrow R (fun y => Arrow (Erased (r y x)) (Q y))) f delayedCall
      (.pair v (.pair body cap)) := by
  apply Realizes.lam
  intro y u h
  apply Realizes.lam
  intro a _ _
  obtain ⟨z,ev,hz⟩ := ih y a u h
  exact ⟨z,.app (Eval.right (Eval.right (Eval.right .outer))) (lookup_frame 1 u rfl) ev,hz⟩

def accLoop : T := .app (.app (.app (index 3) .arg) (.literal .nil)) delayedCall

def accCode : T := .lam (.lam (.lam (.app (.lam accLoop) (index 1))))

def AccStep (r : α → α → Prop) (R : Rel α) {M : (a : α) → Acc r a → Sort v}
    (Q : ∀ x h, Rel (M x h)) :
    Rel (∀ x (h : ∀ y, r y x → Acc r y), (∀ y a, M y (h y a)) → M x (.intro x h)) :=
  Arrow R (fun x => Arrow (Erased (∀ y, r y x → Acc r y)) (fun h =>
    Arrow (Arrow R (fun y => Arrow (Erased (r y x)) (fun a => Q y (h y a))))
      (fun _ => Q x (.intro x h))))

private theorem acc_eval {r : α → α → Prop} {R : Rel α}
    {M : (a : α) → Acc r a → Sort v} {Q : ∀ x h, Rel (M x h)}
    {F : ∀ x (h : ∀ y, r y x → Acc r y), (∀ y a, M y (h y a)) → M x (.intro x h)}
    {fn cap : T} (hf : AccStep r R Q F fn)
    (get : ∀ u, Eval (index 3) (.pair u (.pair accLoop cap)) fn)
    (x : α) (a : Acc r x) (v : T) (hv : R x v) :
    Realizes (Q x a) (@Acc.rec α r M F x a) accLoop (.pair v (.pair accLoop cap)) := by
  induction a generalizing v with
  | intro x h ih =>
    obtain ⟨g,eg,hg⟩ := hf x v hv
    obtain ⟨k,ek,hk⟩ := hg h .nil rfl
    have callback :=  delayed_realizes (r := r) (x := x)
      (C := fun y p => M y (h y p)) (Q := fun y p => Q y (h y p))
      (f := fun y p => @Acc.rec α r M F y (h y p)) v ih
    obtain ⟨cb,e,hcb⟩ := callback
    obtain ⟨z,ez,hz⟩ := hk _ cb hcb
    exact ⟨z,ez.run (ek.run (eg.run (get v) .arg) .literal) e,hz⟩

theorem acc_rec (r : α → α → Prop) (R : Rel α) {M : (a : α) → Acc r a → Sort v}
    (Q : ∀ x h, Rel (M x h)) (ρ : T) :
    Realizes (Arrow (AccStep r R Q) (fun _ => Arrow R (fun x =>
      Arrow (Erased (Acc r x)) (Q x)))) (@Acc.rec α r M) accCode ρ := by
  apply Realizes.lam
  intro F fn hf
  apply Realizes.lam
  intro x v hv
  apply Realizes.lam
  intro a t ht
  let k := T.app (.lam accLoop) (index 1)
  let cap := T.pair t (.pair k (.pair v (.pair (.lam k) (.pair fn (.pair (.lam (.lam k)) ρ)))))
  obtain ⟨z,ez,hz⟩ := acc_eval (cap := cap) hf (fun _ => lookup_frame 3 fn rfl) x a v hv
  exact ⟨z,.app .lam (lookup_frame 1 v rfl) ez,hz⟩

def FixStep (r : α → α → Prop) (R : Rel α) {C : α → Sort v} (Q : ∀ x, Rel (C x)) :
    Rel (∀ x, (∀ y, r y x → C y) → C x) :=
  Arrow R (fun x => Arrow (Arrow R (fun y => Arrow (Erased (r y x)) (fun _ => Q y)))
    (fun _ => Q x))

def fixLoop (i : ℕ) : T := .app (.app (index i) .arg) delayedCall

private theorem fix_eval {r : α → α → Prop} {R : Rel α}
    {C : α → Sort v} {Q : ∀ x, Rel (C x)}
    {F : ∀ x, (∀ y, r y x → C y) → C x} {fn cap : T} {i : ℕ}
    (hf : FixStep r R Q F fn)
    (get : ∀ u, Eval (index i) (.pair u (.pair (fixLoop i) cap)) fn)
    (x : α) (a : Acc r x) (v : T) (hv : R x v) :
    Realizes (Q x) (WellFounded.fixF F x a) (fixLoop i) (.pair v (.pair (fixLoop i) cap)) := by
  induction a generalizing v with
  | intro x h ih =>
    obtain ⟨g,eg,hg⟩ := hf x v hv
    have callback :=  delayed_realizes (r := r) (x := x)
      (C := fun y _ => C y) (Q := fun y _ => Q y)
      (f := fun y p => WellFounded.fixF F y (h y p)) v ih
    obtain ⟨cb,e,hcb⟩ := callback
    obtain ⟨z,ez,hz⟩ := hg _ cb hcb
    exact ⟨z,ez.run (eg.run (get v) .arg) e,hz⟩

theorem wf_fix (r : α → α → Prop) (R : Rel α) {C : α → Sort v}
    (Q : ∀ x, Rel (C x)) (ρ : T) :
    Realizes (Arrow (Erased (WellFounded r)) (fun _ =>
      Arrow (FixStep r R Q) (fun _ => Arrow R Q)))
      (@WellFounded.fix α C r) (.lam (.lam (.lam (fixLoop 1)))) ρ := by
  apply Realizes.lam
  intro wf _ _
  apply Realizes.lam
  intro F fn hf
  apply Realizes.lam
  intro x v hv
  exact fix_eval (i := 1) hf (fun _ => lookup_frame 1 fn rfl) x (wf.apply x) v hv

theorem wf_fixF (r : α → α → Prop) (R : Rel α) {C : α → Sort v}
    (Q : ∀ x, Rel (C x)) (ρ : T) :
    Realizes (Arrow (FixStep r R Q) (fun _ => Arrow R (fun x =>
      Arrow (Erased (Acc r x)) (fun _ => Q x))))
      (@WellFounded.fixF α r C) (.lam (.lam (.lam (.app (.lam (fixLoop 3)) (index 1))))) ρ := by
  apply Realizes.lam
  intro F fn hf
  apply Realizes.lam
  intro x v hv
  apply Realizes.lam
  intro a t _
  let k := T.app (.lam (fixLoop 3)) (index 1)
  let cap := T.pair t (.pair k (.pair v (.pair (.lam k) (.pair fn (.pair (.lam (.lam k)) ρ)))))
  obtain ⟨z,ez,hz⟩ := fix_eval (i := 3) (cap := cap) hf (fun _ => lookup_frame 3 fn rfl) x a v hv
  exact ⟨z,.app .lam (lookup_frame 1 v rfl) ez,hz⟩

end BitXCode

set_option linter.hashCommand false in
#print axioms BitXCode.acc_rec
set_option linter.hashCommand false in
#print axioms BitXCode.wf_fix
