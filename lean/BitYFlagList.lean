module

public import BitYFlagData

@[expose] public section

/-! Non-strict input records may have arbitrary unused fields. Traverse
a list once and return the canonical sequence of the mapped values. -/
namespace BitYFlag
open BitXCode BitYCost
open BitYFeasible (Small Fast Num)
open NativeMixedLedger (Family FieldSlot slotID)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
noncomputable section

open BitYProbeCount (packList fstFast sndFast request)
open BitYSparseCode (push)
variable {S U α : Type} {e x y : S → T} {w n : S → ℕ}


def mapBody (p : T) : T :=
  .branch (.snd .arg) (.literal .nil)
    (.mk (.app (.lam p) (.mk (.fst .arg) (.fst (.snd .arg))))
      (.app .self (.mk (.fst .arg) (.snd (.snd .arg)))))

theorem map_run {R : Rel α} {p u t : T} (f : α→T) (xs : List α) (h : RL R xs t)
    (K : ℕ) (each : ∀ a∈xs,∀ v, R a v → ∀ c, Within p (.pair (.pair u v) c) (f a) K)
    (ρ : T) : Within (mapBody p) (push (.pair u t) (mapBody p) ρ)
      (packList (xs.map f)) (xs.length*(K+32)+6) := by
  induction xs generalizing t with
  | nil =>
    change t=.nil at h
    subst t
    exact (Within.no Within.arg.right Within.literal).mono (by simp)
  | cons a xs ih =>
    obtain ⟨v,t,rfl,ha,ht⟩ := h
    let env := push (.pair u (.pair v t)) (mapBody p) ρ
    have arg : Within .arg env (.pair u (.pair v t)) 2 := .arg
    have head := Within.app Within.lam (arg.left.mk arg.right.left)
      (each a List.mem_cons_self v ha (.pair p env))
    have tail := Within.app Within.self (arg.left.mk arg.right.right)
      (ih ht (fun b hb=>each b (List.mem_cons_of_mem _ hb)))
    exact (arg.right.yes (head.mk tail)).mono (by rw [List.length_cons,Nat.succ_mul]; omega)

structure Link (R : Rel α) (xs : S→List α) where
  src : S
  a : α
  mem : a∈xs src
  tree : T
  rep : R a tree

variable {R : Rel α} {xs : S→List α}

def Link.input (e : S→T) (r : Link R xs) := T.pair (e r.src) r.tree
def Link.width (w : S→ℕ) (r : Link R xs) := w r.src

theorem Link.parent : Fast (Link.input (R:=R) (xs:=xs) e) (Link.width w)
    (fun r=>e r.src) :=
  Fast.left (y:=Link.tree) Fast.input

theorem Link.value : Fast (Link.input (R:=R) (xs:=xs) e) (Link.width w) Link.tree :=
  Fast.right (x:=fun r=>e r.src) Fast.input

theorem Link.lift (h : Fast e w x) :
    Fast (Link.input (R:=R) (xs:=xs) e) (Link.width w) (fun r=>x r.src) :=
  Fast.bind Link.src Link.parent h

theorem Link.number (h : Num e w n) :
    Num (Link.input (R:=R) (xs:=xs) e) (Link.width w) (fun r=>n r.src) :=
  h.bind Link.src Link.parent

structure Sequence (R : Rel α) (e : S→T) (w : S→ℕ) (xs : S→List α) : Prop where
  len : Small w (fun s=>(xs s).length)
  get : ∃ x, Fast e w x ∧ ∀ s,RL R (xs s) (x s)

theorem Sequence.pull (h : Sequence R e w xs) (u : U→S) {v : U→T}
    (hv : Fast v (w ∘ u) (e ∘ u)) : Sequence R v (w ∘ u) (fun s=>xs (u s)) := by
  obtain ⟨x,a,b⟩ := h.get
  exact ⟨h.len.pull u,x ∘ u,Fast.bind u hv a,fun t=>b (u t)⟩

theorem Sequence.map (h : Sequence R e w xs) (f : S→α→T)
    (each : Fast (Link.input (R:=R) (xs:=xs) e) (Link.width w) (fun r=>f r.src r.a)) :
    Fast e w (fun s=>packList ((xs s).map (f s))) := by
  obtain ⟨x,⟨q,c,hc,hq⟩,repr⟩ := h.get
  obtain ⟨p,_,⟨d,b⟩,hp⟩ := each
  have k := ((Small.scale (w:=w)).add (.const 2)).pow d
  refine ⟨.app (.lam (mapBody p)) (.mk .arg q),_,(((Small.const 1).add
    (((Small.const 2).add hc).add (.const 1))).add
    ((h.len.mul (k.add (.const 32))).add (.const 6))).add (.const 1),?_⟩
  intro s ρ
  exact Within.app .lam (Within.arg.mk (hq s ρ))
    (map_run _ _ (repr s) _ (fun a ha v hv z=>
      (hp ⟨s,a,ha,v,hv⟩ z).mono (b _)) _)

theorem enlarge (h : Fast e w x) (hw : Small n w) : Fast e n x := by
  obtain ⟨p,g,⟨d,l⟩,run⟩ := h
  exact ⟨p,g,((hw.add (.const 2)).pow d).mono l,run⟩

theorem vec_pack (f : α→T) (xs : List α) :
    BitYSparseMount.vec f xs=packList (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (T.pair (f a)) ih

end
end BitYFlag
set_option linter.hashCommand false in
#print axioms BitYFlag.Sequence.map
